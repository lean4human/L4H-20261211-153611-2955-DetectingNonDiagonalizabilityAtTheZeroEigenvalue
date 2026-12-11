# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Detecting non-diagonalizability at the zero eigenvalue in Razafimahatratra’s Cayley digraphs

## Original statement

    For every odd prime power $q$, suppose that $\Gamma_q$ is non-diagonalizable and that its complex adjacency matrix $A_q$ has eigenvalue $0$. Must $A_q$ have a Jordan block of size at least two at eigenvalue $0$? Equivalently, must there exist complex column vectors $u,v\in\mathbb C^{G_q\times G_q}$ with $v\ne 0$, $A_qu=v$, and $A_qv=0$?

## Source or original work

    Andriaherimanana Sarobidy Razafimahatratra, An infinite family of non-diagonalizable vertex-primitive arc-transitive digraphs, first arXiv version, December 2026. Section Four, Question Four dot Two, the detection clause in the second sentence.

## Definitions and assumptions

    Let $\mathbb F_q$ be the field of order $q$ and let $G_q=\operatorname{PSL}_2(\mathbb F_q)=\operatorname{SL}_2(\mathbb F_q)/Z(\operatorname{SL}_2(\mathbb F_q))$. Let $h$ be the class of $\begin{pmatrix}1&1\\0&1\end{pmatrix}$. The connection set $C_q\subseteq G_q\times G_q$ consists of the pairs $(x,x^{-1})$, $(x,x^2)$, and $(x^{-2},x^{-1})$ for every $x$ conjugate to $h$ in $G_q$. Repeated pairs count once.
    
    The digraph $\Gamma_q$ has vertex set $G_q\times G_q$ and an arc from $g$ to $k$ exactly when $kg^{-1}\in C_q$. The complex adjacency matrix $A_q$ has entry $1$ at row $g$, column $k$ for an arc from $g$ to $k$, and entry $0$ otherwise. Diagonalizability means that an invertible complex matrix $P$ and a complex diagonal matrix $D$ satisfy $A_qP=PD$.
