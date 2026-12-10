# Affine balance value metaconcepts and the Colless index

Let $f(b)=mb+a$ with $m,a\in\mathbb{R}$, let $\Phi^{\mathcal{B}}_f$ be the [balance value metaconcept](balance-value-metaconcept.md), and for a tree shape $T\in\mathcal{BT}^\ast_n$ let $C(T)$ be the [Colless index](../tree-balance-indices/colless-index.md) of $T$ with its leaves given any $n$ distinct labels. This value does not depend on the labeling, because each summand uses only descendant-leaf counts, and [relabeling preserves the Colless index](../tree-balance-indices/colless-index-relabel-2.md). For every $T\in\mathcal{BT}^\ast_n$,

$$\Phi^{\mathcal{B}}_f(T)=m\,C(T)+(n-1)\,a .$$

Hence, if $m>0$, then for all $T_1,T_2\in\mathcal{BT}^\ast_n$ one has $\Phi^{\mathcal{B}}_f(T_1)<\Phi^{\mathcal{B}}_f(T_2)$ if and only if $C(T_1)<C(T_2)$, and the trees minimizing $\Phi^{\mathcal{B}}_f$ on $\mathcal{BT}^\ast_n$ are exactly those minimizing $C$. In particular, for $m>0$ and every $n\ge1$, both the maximally balanced tree $T^{mb}_n$, in which every inner vertex has balance value at most $1$, and the greedy-from-the-bottom tree $T^{gfb}_n$, obtained from $n$ one-vertex trees by repeatedly joining two trees with the fewest leaves, minimize $\Phi^{\mathcal{B}}_f$ on $\mathcal{BT}^\ast_n$.

## Depends on

- [Balance value metaconcept](balance-value-metaconcept.md)
- [Colless index](../tree-balance-indices/colless-index.md)
- [Relabeling preserves the Colless index](../tree-balance-indices/colless-index-relabel-2.md)

## Proof depends on

- [Subtree-size profile of the GFB tree](../greedy-from-the-bottom-trees/subtree-size-profile-of-the-gfb-tree.md), for the lemma that $T^{gfb}_n$ is Fill's complete tree.
- [Minimum Colless index](../tree-balance-indices/minimum-colless-index.md), for the recurrences of $c_n$ and the attainment $C(T^{mb}_n)=c_n$.

## Expansion

A binary tree with $n$ leaves has $n-1$ inner vertices, so summing $mb_T(v)+a$ gives the identity. The trees minimizing the Colless index are characterized on [Characterization of minimal Colless trees](../tree-balance-indices/characterization-of-minimal-colless-trees.md); for $m>0$ the minimum value of $\Phi^{\mathcal{B}}_f$ is therefore $mc_n+(n-1)a$ with $c_n$ the [Minimum Colless index](../tree-balance-indices/minimum-colless-index.md) (the source's Proposition 3.13, part 2).

*The two named minimizers.* The linked minimum Colless page gives $C(T^{mb}_n)=c_n$. For the greedy-from-the-bottom tree, the source cites Coronado, Fischer, Herbst, Rosselló and Wicke (2020, Proposition 6) as its Proposition 2.4; the following derivation is not the source's proof. By the linked GFB lemma, $T^{gfb}_k$ has the shape of the ordered tree $G_k$: the fully balanced tree with $2^{\lfloor\log_2 k\rfloor}$ leaves, ordered from left to right, whose first $k-2^{\lfloor\log_2 k\rfloor}$ leaves are replaced by cherries. Then $G_{k+1}$ is $G_k$ with its leftmost shallowest leaf $x$ replaced by a cherry. Filling the bottom level from left to right shows that $G_{2k}$ is $G_k$ with every leaf replaced by a cherry, and that $G_{2k+1}$ is the same tree except that $x$ is replaced by the tree with three leaves, a leaf and a cherry. Write $D_k=C(G_k)$. In $G_{2k}$ every inner vertex of $G_k$ has its signed difference of child leaf counts doubled, and the new cherries contribute $0$, so $D_{2k}=2D_k$. In $G_{2k+1}$, an inner vertex of $G_k$ with signed differences $d$ in $G_k$ and $d'$ in $G_{k+1}$ has signed difference $d+d'$. Since $d$ and $d'$ are integers with $|d-d'|\le1$, they do not have opposite signs, so $|d+d'|=|d|+|d'|$. The inner vertices of $G_{k+1}$ are those of $G_k$ and the cherry at $x$, which contributes $0$. In $G_{2k+1}$ the other new cherries contribute $0$ and the tree with three leaves contributes $1$. Hence $D_{2k+1}=D_k+D_{k+1}+1$. With $D_1=0$ these are the recurrences of $c_n$ on the linked minimum Colless page, so $C(T^{gfb}_n)=D_n=c_n$ by induction on $n$. Neither tree need be the only minimizer: for $n=6$ they are two distinct minimizers.

## Sources

- Mareike Fischer, Tom Niklas Hamann, Kristina Wicke, "Metaconcepts of rooted tree balance", *Bulletin of Mathematical Biology* 87(9) (2025), 134, <https://doi.org/10.1007/s11538-025-01509-y> (preprint arXiv:2506.08614), Remark 3.5 (p. 24) and Corollary 3.7 (p. 25), using Proposition 2.4 (p. 9) for the greedy-from-the-bottom tree; the greedy-from-the-bottom tree is defined in Section 2.1 (p. 5).
