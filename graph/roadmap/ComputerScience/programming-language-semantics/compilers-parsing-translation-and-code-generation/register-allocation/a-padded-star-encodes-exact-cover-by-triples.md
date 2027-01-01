# A padded star encodes exact cover by triples

Let $n$ be a positive integer, $P$ a set with $|P|=3n$, and $\mathcal V$ a nonempty set of three-element subsets of $P$. Write $m=|\mathcal V|$. Form the star with center $c$ and one leaf $p_x$ for each $x\in P$. For each $A\in\mathcal V$, include one subtree with vertex set $\{c\}\cup\{p_x:x\in A\}$. For each $x\in P$, put $d(x)=|\{A\in\mathcal V:x\in A\}|$ and include $m-d(x)$ further indexed subtrees, each with vertex set $\{p_x\}$. All copies are separate indices.

Let $H$ be the [intersection graph](subtree-intersection-graph.md) of the resulting family, $V(H)$ its vertex set, and $\omega$ the clique number. Then $\omega(H)=m$, and there is a set $S\subseteq V(H)$ with $|S|\le n$ and $\omega(H[V(H)\setminus S])\le m-1$ if and only if there is a subcollection of $\mathcal V$ containing each element of $P$ in exactly one selected triple.

**Proof.** Each point is in exactly $m$ subtrees before deletion: the center is in all $m$ triple subtrees, and each leaf is padded to load $m$. The clique-number formula shows that reaching $m-1$ is equivalent to removing a subtree through every point. To cover all $3n$ leaves with at most $n$ removals, every removed subtree must cover three leaves, there must be exactly $n$ removals, and their leaf sets must be disjoint. These are precisely the subtrees of an exact cover. Conversely, an exact cover gives $n$ triple subtrees whose removal lowers the load at every leaf and also at the center, because $n\ge 1$.

## Depends on

- [Subtree intersection graph](subtree-intersection-graph.md)

## Proof depends on

- [Clique number equals maximum subtree load](clique-number-equals-maximum-subtree-load.md)

## Sources

- F. Bouchez, A. Darte, and F. Rastello, “On the Complexity of Spill Everywhere under SSA Form,” *Proceedings of LCTES 2007*, 2007, pp. 103–112; [open author version](https://arxiv.org/html/0710.3642v1), §3, Theorem 3.10 (From 3-exact cover), Proof 3.11, the star construction, singleton padding, and both directions of the reduction.
