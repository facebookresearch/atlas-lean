# Triple characterization of one-transfer pairs

This page asks which pairs of phylogenetic trees on the same labels arise as the reduced principal subtree and one reduced secondary subtree of a restricted LGT network. It asks how to recognize such pairs from the rooted triples that the two trees induce on three labels.

**LGT networks.** An LGT network on a label set $S$ is a rooted phylogenetic network $N = (V,E)$ on $S$ (a rooted directed acyclic graph whose leaves are bijectively labelled by $S$, with no elementary node, that is, no node of out-degree 1) with a partition $E = E_p \sqcup E_s$ such that $T_0(N) = (V, E_p)$ is a rooted tree with leaves labelled by $S$, the *principal subtree*. Arcs in $E_p$ are *principal* and arcs in $E_s$ *secondary*; each reticulation (node of in-degree at least 2) has exactly one principal incoming arc. A child reached by a principal arc is a *principal child*, and a path made of principal arcs is a *principal path*. A node is *principally elementary* if it has exactly one principal child. For a secondary arc $e = (u,h)$, the *secondary subtree* $T_e(N)$ is obtained from $T_0(N)$ by deleting the principal arc into $h$ and adding $e$. Write $\tilde T$ for the reduced tree: recursively delete unlabelled leaves (with their incoming arcs), then suppress elementary nodes; $\tilde T_0(N)$ and $\tilde T_e(N)$ are the *reduced principal* and *reduced secondary subtrees*.

**Restricted LGT networks.** $N$ is *restricted* if (a) no principal child of a principally elementary node is principally elementary; (b) the target of a secondary arc is never principally elementary; (c) for every secondary arc $(u,h)$ there is no principal path $u \leadsto h$; and (d) for every secondary arc $(u,h)$ with $z = \mathrm{LCA}_{T_0(N)}(u,h)$, the lowest common ancestor of $u$ and $h$ in $T_0(N)$, the principal path $z \leadsto h$ has some intermediate node that is not principally elementary.

**Trees and triples.** A *phylogenetic tree* on $S$ is a rooted tree without elementary nodes whose leaves are bijectively labelled by $S$. For three different labels $x, y, z$, write $T_{x,y,z}$ for the triple that $T$ induces on $\{x,y,z\}$: the rooted triple $((x,y),z)$ when some node is an ancestor of $x$ and $y$ but not of $z$, and the unresolved triple $(x,y,z)$ when no node is an ancestor of exactly two of the three labels. Two phylogenetic trees $T, T'$ on $S$ satisfy the *principal-secondary condition on triples* if there exist $k, l, m \ge 1$ and non-empty, pairwise disjoint subsets $A_1, \dots, A_k, B, C_1, \dots, C_{l-1}, C_{l,1}, \dots, C_{l,m}$ of $S$, with $C_l = \bigcup_{i=1}^m C_{l,i}$, such that for all $x, y, z \in S$:

1. if $x \in \bigcup_{i=1}^k A_i$, $y \in B$ and $z \in \bigcup_{i=1}^l C_i$, then $T_{x,y,z} = ((x,y),z)$ and $T'_{x,y,z} = ((y,z),x)$;
2. if $x \in B$, $y \in A_j$ and $z \in A_i$ for some $1 \le i < j \le k$, then $T_{x,y,z} = ((x,y),z)$ and $T'_{x,y,z} = ((y,z),x)$;
3. if $x \in C_i$, $y \in C_j$ and $z \in B$ for some $1 \le i < j \le l$, then $T_{x,y,z} = ((x,y),z)$ and $T'_{x,y,z} = ((y,z),x)$;
4. if $x \in C_{l,i}$, $y \in C_{l,j}$ and $z \in B$ for some $1 \le i < j \le m$, then $T_{x,y,z} = ((x,y),z)$ and $T'_{x,y,z} = (x,y,z)$;
5. if $x, y, z$ satisfy none of the previous conditions, then $T_{x,y,z} = T'_{x,y,z}$.

**Theorem.** Equivalent conditions on triples characterize these pairs: for phylogenetic trees $T, T'$ on the same labels, there is a restricted LGT network $N$ with a secondary arc $e$ such that $T = \tilde T_0(N)$ and $T' = \tilde T_e(N)$ if and only if $T$ and $T'$ satisfy the principal-secondary condition on triples.

## Depends on

- [Rooted triplet](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/triplet.md)

## Proof depends on

- [rSPR characterization of single-transfer pairs](rspr-characterization-of-single-transfer-pairs.md)
- [Reduced trees are equal iff their triples agree](reduced-trees-are-equal-iff-their-triples-agree.md)

## Sources

- G. Cardona, J. C. Pons, F. Rosselló, "A reconstruction problem for a class of phylogenetic networks with lateral gene transfers", Algorithms for Molecular Biology 10 (2015) 28, Proposition 5, <https://doi.org/10.1186/s13015-015-0059-z>, PMCID PMC4683721.
