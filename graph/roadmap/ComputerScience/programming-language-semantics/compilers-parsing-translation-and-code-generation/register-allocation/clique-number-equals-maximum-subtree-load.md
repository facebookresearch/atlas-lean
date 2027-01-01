# Clique number equals maximum subtree load

Let $T$ be a finite nonempty undirected tree, $I$ a finite index set, and $(T_i)_{i\in I}$ an indexed family of nonempty subtrees, identified with their vertex sets. Let $H$ be the [subtree intersection graph](subtree-intersection-graph.md) of this family. For each vertex $p$ of $T$, let $L(p)=\{i\in I:p\in T_i\}$. If $\omega(H)$ is the maximum size of a clique in $H$, then

$$
\omega(H)=\max_{p\in V(T)} |L(p)|,
$$

where $V(T)$ is the vertex set of $T$. Both sides are $0$ if $I$ is empty.

**Proof.** Each $L(p)$ is a clique. For the reverse inequality, root $T$ at any vertex, and measure depth by distance in edges from that root. In every subtree $T_i$, there is a unique closest vertex $a_i$ to the root, lying on the path from the root to every vertex of $T_i$: if two such paths diverged before reaching a closest vertex, their last common vertex would be closer and would lie on the path within the subtree. Given a nonempty clique of indices, choose an index $i$ in it with $a_i$ of greatest depth. For every other index $j$ in the clique, take a vertex $p\in T_i\cap T_j$. Both $a_i$ and $a_j$ lie on the path from the root to $p$. The depth choice places $a_i$ on the path from $a_j$ to $p$, which is contained in $T_j$. Thus all indices of the clique lie in $L(a_i)$.

## Depends on

- [Subtree intersection graph](subtree-intersection-graph.md)

## Sources

- F. Bouchez, A. Darte, and F. Rastello, “On the Complexity of Spill Everywhere under SSA Form,” *Proceedings of LCTES 2007*, 2007, pp. 103–112; [open author version](https://arxiv.org/html/0710.3642v1), §3, Proof 3.7 (the pointwise condition for fitting the tree) and Proof 3.11 (identifying the clique number with the balanced point load).
