# Restricted networks contain single transfers

This page relates a restricted LGT network with several lateral transfers to the restricted networks that carry just one of its transfers. Each of those networks is determined by the reduced principal subtree together with one reduced secondary subtree.

**LGT networks.** An LGT network on a label set $S$ is a rooted phylogenetic network $N = (V,E)$ on $S$ (a rooted directed acyclic graph whose leaves are bijectively labelled by $S$, with no elementary node, that is, no node of out-degree 1) with a partition $E = E_p \sqcup E_s$ such that $T_0(N) = (V, E_p)$ is a rooted tree with leaves labelled by $S$, the *principal subtree*. Arcs in $E_p$ are *principal* and arcs in $E_s$ *secondary*; each reticulation (node of in-degree at least 2) has exactly one principal incoming arc. A child reached by a principal arc is a *principal child*, and a path made of principal arcs is a *principal path*. A node is *principally elementary* if it has exactly one principal child. For a secondary arc $e = (u,h)$, the *secondary subtree* $T_e(N)$ is obtained from $T_0(N)$ by deleting the principal arc into $h$ and adding $e$. Write $\tilde T$ for the reduced tree: recursively delete unlabelled leaves (with their incoming arcs), then suppress elementary nodes; $\tilde T_0(N)$ and $\tilde T_e(N)$ are the *reduced principal* and *reduced secondary subtrees*.

**Restricted LGT networks.** $N$ is *restricted* if (a) no principal child of a principally elementary node is principally elementary; (b) the target of a secondary arc is never principally elementary; (c) for every secondary arc $(u,h)$ there is no principal path $u \leadsto h$; and (d) for every secondary arc $(u,h)$ with $z = \mathrm{LCA}_{T_0(N)}(u,h)$, the lowest common ancestor of $u$ and $h$ in $T_0(N)$, the principal path $z \leadsto h$ has some intermediate node that is not principally elementary.

**Single-transfer networks.** A *phylogenetic tree* on $S$ is a rooted tree without elementary nodes whose leaves are bijectively labelled by $S$. For phylogenetic trees $T, T'$ on $S$, the *single-transfer network* $N(T,T')$ is the restricted LGT network with one secondary arc $e$ such that $\tilde T_0(N(T,T')) = T$ and $\tilde T_e(N(T,T')) = T'$. By [Single-transfer restricted networks are unique](single-transfer-restricted-networks-are-unique.md), this network is unique up to isomorphism. A network $N$ *contains* $N(T,T')$ when removing from $N$ all secondary arcs except one arc $e$ with $\tilde T_e(N) = T'$, and then suppressing elementary nodes, gives $N(T,T')$.

**Theorem.** Let $N$ be a restricted LGT network with reduced principal subtree $T$ and reduced secondary subtrees $T'_1,\dots,T'_k$, where $T, T'_1,\dots,T'_k$ are pairwise different. Then $N$ relates as follows to the single-transfer networks $N(T, T'_i)$, each of which it contains: for every $i = 1,\dots,k$, $N(T,T'_i)$ exists and $N$ contains it.

## Depends on

- [Single-transfer restricted networks are unique](single-transfer-restricted-networks-are-unique.md)

## Proof depends on

- [rSPR characterization of single-transfer pairs](rspr-characterization-of-single-transfer-pairs.md)

## Sources

- G. Cardona, J. C. Pons, F. Rosselló, "A reconstruction problem for a class of phylogenetic networks with lateral gene transfers", Algorithms for Molecular Biology 10 (2015) 28, Proposition 7, <https://doi.org/10.1186/s13015-015-0059-z>, PMCID PMC4683721.
