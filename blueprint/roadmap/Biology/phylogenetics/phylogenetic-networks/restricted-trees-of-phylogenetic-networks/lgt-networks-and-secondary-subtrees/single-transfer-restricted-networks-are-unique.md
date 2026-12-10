# Single-transfer restricted networks are unique

This page asks whether a restricted LGT network with exactly one lateral transfer can be recovered from the two phylogenetic trees it yields. Those trees are its reduced principal subtree and the reduced secondary subtree of its single secondary arc.

**LGT networks.** An LGT network on a label set $S$ is a rooted phylogenetic network $N = (V,E)$ on $S$ (a rooted directed acyclic graph whose leaves are bijectively labelled by $S$, with no elementary node, that is, no node of out-degree 1) with a partition $E = E_p \sqcup E_s$ such that $T_0(N) = (V, E_p)$ is a rooted tree with leaves labelled by $S$, the *principal subtree*. Arcs in $E_p$ are *principal* and arcs in $E_s$ *secondary*; each reticulation (node of in-degree at least 2) has exactly one principal incoming arc. A child reached by a principal arc is a *principal child*, and a path made of principal arcs is a *principal path*. A node is *principally elementary* if it has exactly one principal child. For a secondary arc $e = (u,h)$, the *secondary subtree* $T_e(N)$ is obtained from $T_0(N)$ by deleting the principal arc into $h$ and adding $e$. Write $\tilde T$ for the reduced tree: recursively delete unlabelled leaves (with their incoming arcs), then suppress elementary nodes; $\tilde T_0(N)$ and $\tilde T_e(N)$ are the *reduced principal* and *reduced secondary subtrees*.

**Restricted LGT networks.** $N$ is *restricted* if (a) no principal child of a principally elementary node is principally elementary; (b) the target of a secondary arc is never principally elementary; (c) for every secondary arc $(u,h)$ there is no principal path $u \leadsto h$; and (d) for every secondary arc $(u,h)$ with $z = \mathrm{LCA}_{T_0(N)}(u,h)$, the lowest common ancestor of $u$ and $h$ in $T_0(N)$, the principal path $z \leadsto h$ has some intermediate node that is not principally elementary.

**Equality.** Two LGT networks are *equal* when they are isomorphic. That means some bijection between their nodes maps principal arcs exactly to principal arcs, secondary arcs exactly to secondary arcs, and each leaf labelled $s \in S$ to the leaf labelled $s$.

**Theorem.** On a label set $S$, if two restricted LGT networks with one secondary arc each have the same reduced principal subtree and the same reduced secondary subtree, they are equal. In other words, if $N, N'$ have single secondary arcs $e, e'$ with $\tilde T_0(N) = \tilde T_0(N')$ and $\tilde T_e(N) = \tilde T_{e'}(N')$, then $N = N'$.

## Depends on

None.

## Proof depends on

- [rSPR characterization of single-transfer pairs](rspr-characterization-of-single-transfer-pairs.md)

## Expansion

Conditions (a) and (b) are needed for uniqueness: without them two transfers from adjacent elementary nodes can be swapped without changing any secondary subtree.

## Sources

- G. Cardona, J. C. Pons, F. Rosselló, "A reconstruction problem for a class of phylogenetic networks with lateral gene transfers", Algorithms for Molecular Biology 10 (2015) 28, Corollary 1, <https://doi.org/10.1186/s13015-015-0059-z>, PMCID PMC4683721.
