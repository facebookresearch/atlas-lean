# Subtrees determine a restricted LGT network

This page asks whether a restricted LGT network with any number of lateral transfers can be reconstructed from its reduced principal subtree and its reduced secondary subtrees. It also asks how such a network is assembled from the networks that carry one transfer each.

**LGT networks.** An LGT network on a label set $S$ is a rooted phylogenetic network $N = (V,E)$ on $S$ (a rooted directed acyclic graph whose leaves are bijectively labelled by $S$, with no elementary node, that is, no node of out-degree 1) with a partition $E = E_p \sqcup E_s$ such that $T_0(N) = (V, E_p)$ is a rooted tree with leaves labelled by $S$, the *principal subtree*. Arcs in $E_p$ are *principal* and arcs in $E_s$ *secondary*; each reticulation (node of in-degree at least 2) has exactly one principal incoming arc. A child reached by a principal arc is a *principal child*, and a path made of principal arcs is a *principal path*. A node is *principally elementary* if it has exactly one principal child. For a secondary arc $e = (u,h)$, the *secondary subtree* $T_e(N)$ is obtained from $T_0(N)$ by deleting the principal arc into $h$ and adding $e$. Write $\tilde T$ for the reduced tree: recursively delete unlabelled leaves (with their incoming arcs), then suppress elementary nodes; $\tilde T_0(N)$ and $\tilde T_e(N)$ are the *reduced principal* and *reduced secondary subtrees*.

**Restricted LGT networks.** $N$ is *restricted* if (a) no principal child of a principally elementary node is principally elementary; (b) the target of a secondary arc is never principally elementary; (c) for every secondary arc $(u,h)$ there is no principal path $u \leadsto h$; and (d) for every secondary arc $(u,h)$ with $z = \mathrm{LCA}_{T_0(N)}(u,h)$, the lowest common ancestor of $u$ and $h$ in $T_0(N)$, the principal path $z \leadsto h$ has some intermediate node that is not principally elementary.

**Isomorphism and single-transfer networks.** Two LGT networks are isomorphic when some bijection between their nodes maps principal arcs exactly to principal arcs, secondary arcs exactly to secondary arcs, and each leaf labelled $s \in S$ to the leaf labelled $s$. A *phylogenetic tree* on $S$ is a rooted tree without elementary nodes whose leaves are bijectively labelled by $S$. For phylogenetic trees $T, T'$ on $S$, the *single-transfer network* $N(T,T')$ is the restricted LGT network with one secondary arc $e$ such that $\tilde T_0(N(T,T')) = T$ and $\tilde T_e(N(T,T')) = T'$. This network is unique up to isomorphism by [Single-transfer restricted networks are unique](single-transfer-restricted-networks-are-unique.md).

**Theorem.** If $T, T'_1, \dots, T'_k$ are pairwise different phylogenetic trees on $S$ and some restricted LGT network has reduced principal subtree $T$ and reduced secondary subtrees $T'_1,\dots,T'_k$, then this network is unique up to isomorphism and is constructed by combining the single-transfer networks $N(T, T'_i)$.

## Depends on

- [Single-transfer restricted networks are unique](single-transfer-restricted-networks-are-unique.md)

## Proof depends on

- [Restricted networks contain single transfers](restricted-networks-contain-single-transfers.md)
- [Distinct secondary arcs give distinct subtrees](distinct-secondary-arcs-give-distinct-subtrees.md)
- [rSPR characterization of single-transfer pairs](rspr-characterization-of-single-transfer-pairs.md)

## Expansion

Conditions (a) and (b) are needed for uniqueness: without them two transfers from adjacent elementary nodes can be swapped without changing any secondary subtree.

## Sources

- G. Cardona, J. C. Pons, F. Rosselló, "A reconstruction problem for a class of phylogenetic networks with lateral gene transfers", Algorithms for Molecular Biology 10 (2015) 28, Proposition 8, <https://doi.org/10.1186/s13015-015-0059-z>, PMCID PMC4683721.
