# Polynomial-time equality of display sets for a normal and a tree-child network

A (binary) rooted phylogenetic network $\mathcal{N}$ on a leaf set $X$ is a rooted acyclic digraph with no parallel arcs in which the unique root has out-degree $2$, the vertices of out-degree $0$ have in-degree $1$ and form the leaf set $X$, and every other vertex is a tree vertex (in-degree $1$, out-degree $2$) or a reticulation (in-degree $2$, out-degree $1$); if $|X|=1$, the single vertex labelled by $X$ also counts. It is **tree-child** if every non-leaf vertex has a child that is a tree vertex or a leaf, and **normal** if it is tree-child and has no shortcut (no arc $(u,v)$ for which another directed path from $u$ to $v$ exists). A shortcut $(u,v)$ is *trivial* if the parent of $v$ other than $u$ is a child of $u$; deleting a trivial shortcut of a tree-child network leaves a tree-child network with the same display set (Lemma 2.6), so the algorithm first deletes all trivial shortcuts of $\mathcal{N}'$. For a vertex $u$, let $C_u$ be the set of leaves reachable from $u$ (its *cluster*) and $V_u$ the set of leaves $x$ such that every path from the root to $x$ passes through $u$ (its *visibility set*). The *display set* $T(\mathcal{N})$ is the set of rooted binary phylogenetic $X$-trees displayed by $\mathcal{N}$, i.e. obtained by deleting one incoming arc at each reticulation and suppressing degree-two vertices.

Deciding whether two arbitrary networks have the same display set is $\Pi_2^P$-complete.

**Theorem.** Let $\mathcal{N}$ be a normal network and $\mathcal{N}'$ a tree-child network on $X$. Deciding whether $T(\mathcal{N})=T(\mathcal{N}')$ can be done in time quadratic in $|X|$.

The algorithm rests on local structure that equal display sets force:

- If $\mathcal{N}'$ has no trivial shortcuts and $\{a,b\}$ is a cherry of $\mathcal{N}$ (siblings with a common tree-vertex parent), then $T(\mathcal{N})=T(\mathcal{N}')$ only if $\{a,b\}$ is a cherry of $\mathcal{N}'$.
- Let $\{a,b\}$ be a reticulated cherry of $\mathcal{N}$ (the parent $p_b$ of $b$ is a reticulation and $(p_a,p_b)$ is an arc, where $p_a$ is the parent of $a$), and let $q$ be the parent of $p_b$ other than $p_a$. If the parent of $b$ in $\mathcal{N}'$ is a reticulation, then $T(\mathcal{N})=T(\mathcal{N}')$ only if $\{a,b\}$ is a reticulated cherry of $\mathcal{N}'$ whose reticulation $p'_b$ has another parent $q'_2$ with $V_{q'_2}=V_q$ and $C_{q'_2}=C_q$ (Proposition 3.3). If $\mathcal{N}'$ has no trivial shortcuts and the parent $p'_b$ of $b$ in $\mathcal{N}'$ is a tree vertex, then $T(\mathcal{N})=T(\mathcal{N}')$ only if, up to isomorphism, $p_a$ and $q$ have a common parent in $\mathcal{N}$ (Fig. 5) and $\mathcal{N}'$ has the following configuration local to $a$ and $b$ (Fig. 6(a) or Fig. 6(b)). The child $v'_1 \ne b$ of $p'_b$ is a reticulation; the parent $q'$ of $p'_b$ is a tree vertex whose other child is $v'_2 \ne v'_1$; the parent $u'_1$ of $v'_1$ other than $p'_b$ is the parent of $q'$, so that $(u'_1,q')$ is an arc and $(u'_1,v'_1)$ is a shortcut of $\mathcal{N}'$ (by the path $u'_1,q',p'_b,v'_1$); $\{V_{v'_1},V_{v'_2}\}=\{\{a\},V_q\}$ and $\{C_{v'_1},C_{v'_2}\}=\{\{a\},C_q-b\}$; and either $v'_2$ is a tree vertex or a leaf (Fig. 6(a)), or $v'_2$ is a reticulation whose parent $u'_2$ other than $q'$ is the parent of $u'_1$, so that $(u'_2,u'_1)$ is an arc and $(u'_2,v'_2)$ is a shortcut of $\mathcal{N}'$ (Fig. 6(b)) (Proposition 3.4 and steps (3.4.2)-(3.4.4) of its proof).

Repeatedly identifying such a pair, checking the forced configuration and reducing both networks (collapsing a cherry, or deleting the reticulation arc of a reticulated cherry) either exhibits a mismatch or reduces both networks to networks on the same two leaves; since there is exactly one phylogenetic tree on two leaves, the display sets are then equal (Theorem 5.1).

## Depends on

- [Tree-child networks](../../../classes-of-phylogenetic-networks/tree-child-networks.md)

## Expansion

1. Normal networks display a set of trees from which the network is uniquely recoverable, which is why one side must be normal.
2. Every tree-child network has a cherry or a reticulated cherry; the structural propositions translate a cherry or reticulated cherry of $\mathcal{N}$ into a necessary local configuration in $\mathcal{N}'$.
3. Each reduction preserves the equivalence "$T(\mathcal{N})=T(\mathcal{N}')$" and removes one leaf or one reticulation, and each check costs $O(|X|)$, giving $O(|X|^2)$ overall.

## Sources

- J. Doecker, S. Linz, C. Semple, *Display sets of normal and tree-child networks*, arXiv:1901.06725 (Section 1 definition of phylogenetic network, Theorem 1.1, Propositions 3.1, 3.3 and 3.4, Theorem 5.1). <https://doi.org/10.48550/arXiv.1901.06725> Published version: The Electronic Journal of Combinatorics, 28, Paper 1.8, 2021, <https://doi.org/10.37236/9128>.
