# Triple characterization of one-transfer pairs

This page asks which pairs of phylogenetic trees on the same labels arise as the reduced principal subtree and one reduced secondary subtree of a restricted LGT network. It asks how to recognize such pairs from the rooted triples that the two trees induce on three labels.

**LGT networks.** An LGT network on a label set $S$ is a rooted phylogenetic network $N = (V,E)$ on $S$ (a rooted directed acyclic graph whose leaves are bijectively labelled by $S$, with no elementary node, that is, no node of out-degree 1) with a partition $E = E_p \sqcup E_s$ such that $T_0(N) = (V, E_p)$ is a rooted tree with leaves labelled by $S$, the *principal subtree*. Arcs in $E_p$ are *principal* and arcs in $E_s$ *secondary*; each reticulation (node of in-degree at least 2) has exactly one principal incoming arc. A child reached by a principal arc is a *principal child*, and a path made of principal arcs is a *principal path*. A node is *principally elementary* if it has exactly one principal child. For a secondary arc $e = (u,h)$, the *secondary subtree* $T_e(N)$ is obtained from $T_0(N)$ by deleting the principal arc into $h$ and adding $e$. Write $\tilde T$ for the reduced tree: recursively delete unlabelled leaves (with their incoming arcs), then suppress elementary nodes; $\tilde T_0(N)$ and $\tilde T_e(N)$ are the *reduced principal* and *reduced secondary subtrees*.

**Restricted LGT networks.** $N$ is *restricted* if (a) no principal child of a principally elementary node is principally elementary; (b) the target of a secondary arc is never principally elementary; (c) for every secondary arc $(u,h)$ there is no principal path $u \leadsto h$; and (d) for every secondary arc $(u,h)$ with $z = \mathrm{LCA}_{T_0(N)}(u,h)$, the lowest common ancestor of $u$ and $h$ in $T_0(N)$, the principal path $z \leadsto h$ has some intermediate node that is not principally elementary.

**Trees and triples.** A *phylogenetic tree* on $S$ is a rooted tree without elementary nodes whose leaves are bijectively labelled by $S$. On three different labels $x,y,z$ a tree induces the rooted triple $((x,y),z)$ when some node is an ancestor of $x$ and $y$ but not of $z$. The *principal-secondary condition on triples* is a condition on the pair $(T,T')$ stated entirely through the rooted triples that $T$ and $T'$ induce on sets of three different labels of $S$.

**Theorem.** Equivalent conditions on triples characterize these pairs: for phylogenetic trees $T, T'$ on the same labels, there is a restricted LGT network $N$ with a secondary arc $e$ such that $T = \tilde T_0(N)$ and $T' = \tilde T_e(N)$ if and only if $T$ and $T'$ satisfy the principal-secondary condition on triples.

## Depends on

- [Rooted triplet](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/triplet.md)

## Proof depends on

- [rSPR characterization of single-transfer pairs](rspr-characterization-of-single-transfer-pairs.md)
- [Reduced trees are equal iff their triples agree](reduced-trees-are-equal-iff-their-triples-agree.md)

## Sources

- G. Cardona, J. C. Pons, F. Rosselló, "A reconstruction problem for a class of phylogenetic networks with lateral gene transfers", Algorithms for Molecular Biology 10 (2015) 28, Proposition 5, <https://doi.org/10.1186/s13015-015-0059-z>, PMCID PMC4683721.
