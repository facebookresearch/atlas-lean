# Reduced principal and secondary subtrees differ

This page concerns restricted LGT networks, which are rooted networks that model lateral gene transfers on top of a principal tree. It compares the reduced principal subtree with the reduced tree obtained by following one transfer instead of the principal arc it competes with.

**LGT networks.** An LGT network on a label set $S$ is a rooted phylogenetic network $N = (V,E)$ on $S$ (a rooted directed acyclic graph whose leaves are bijectively labelled by $S$, with no elementary node, that is, no node of out-degree 1) with a partition $E = E_p \sqcup E_s$ such that $T_0(N) = (V, E_p)$ is a rooted tree with leaves labelled by $S$, the *principal subtree*. Arcs in $E_p$ are *principal* and arcs in $E_s$ *secondary*; each reticulation (node of in-degree at least 2) has exactly one principal incoming arc. A child reached by a principal arc is a *principal child*, and a path made of principal arcs is a *principal path*. A node is *principally elementary* if it has exactly one principal child. For a secondary arc $e = (u,h)$, the *secondary subtree* $T_e(N)$ is obtained from $T_0(N)$ by deleting the principal arc into $h$ and adding $e$. Write $\tilde T$ for the reduced tree: recursively delete unlabelled leaves (with their incoming arcs), then suppress elementary nodes; $\tilde T_0(N)$ and $\tilde T_e(N)$ are the *reduced principal* and *reduced secondary subtrees*.

**Restricted LGT networks.** $N$ is *restricted* if (a) no principal child of a principally elementary node is principally elementary; (b) the target of a secondary arc is never principally elementary; (c) for every secondary arc $(u,h)$ there is no principal path $u \leadsto h$; and (d) for every secondary arc $(u,h)$ with $z = \mathrm{LCA}_{T_0(N)}(u,h)$, the lowest common ancestor of $u$ and $h$ in $T_0(N)$, the principal path $z \leadsto h$ has some intermediate node that is not principally elementary.

**Theorem.** In a restricted LGT network, $\tilde T_0(N) \ne \tilde T_e(N)$ for every secondary arc $e$.

## Depends on

None.

## Proof depends on

- [Rooted triplet](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/triplet.md)
- [Reduced trees are equal iff their triples agree](reduced-trees-are-equal-iff-their-triples-agree.md)

## Expansion

Condition (c) makes the principal clusters of $u$ and $h$ disjoint, and condition (d) supplies a node $w$ on $z \leadsto h$ with a principal child outside that path. Taking $x_1$ below $u$, $x_2$ below $h$ and $x_3$ below that child, $T_0$ induces the triple $((x_2,x_3),x_1)$ while $T_e$ induces $((x_1,x_2),x_3)$, so the reduced trees differ.

## Sources

- G. Cardona, J. C. Pons, F. Rosselló, "A reconstruction problem for a class of phylogenetic networks with lateral gene transfers", Algorithms for Molecular Biology 10 (2015) 28, Proposition 2, <https://doi.org/10.1186/s13015-015-0059-z>, PMCID PMC4683721.
