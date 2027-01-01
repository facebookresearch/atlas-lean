# Mapping into the core diagram of a quasicategory

Let $X$ be a quasicategory. For a simplicial set $A$, write $X^A$ for the
simplicial exponential (the functor quasicategory), and $J(X^A)$ for its
maximal Kan subcomplex. In contrast,
write $X^{(A)}$ for the **full** simplicial subset of $X^A$ on the maps
$A \to X$ factoring through $J(X)$. In the first construction one takes the
core after forming the functor object; in the second one restricts its vertices.

Let $\Delta[m]$ denote the standard $m$-simplex. Form the simplicial space
$\Gamma(X)$ with $m$th space $J(X^{\Delta[m]})$ for $m \ge 0$, using
precomposition for the simplicial operators. For simplicial
sets $A,B$ let $A \boxtimes B$ have bidegree $(m,n)$ equal to $A_m \times B_n$.
For a bisimplicial set $W$ define two simplicial sets by

$$
(A \backslash W)_n = \operatorname{Hom}(A \boxtimes \Delta[n], W),
\qquad
(W / A)_m = \operatorname{Hom}(\Delta[m] \boxtimes A, W),
$$

where the maps are bisimplicial. Then there are canonical isomorphisms of
simplicial sets, natural in the arbitrary simplicial set $A$,

$$
A \backslash \Gamma(X) \cong J(X^A),
\qquad
\Gamma(X) / A \cong X^{(A)}.
$$

## Depends on

- [Simplicial set](../../../../../Topology/simplicial-homotopy-theory/simplicial-set.md)
- [Quasi-categories and inner horn fillers](../../../../../Topology/simplicial-homotopy-theory/quasi-category.md)
- [Simplicial core](../../../../../Topology/not-yet-classified/quasicategorical-models/core.md)
- [Core map](../../../../../Topology/not-yet-classified/quasicategorical-models/core-map.md)
- [Precomposition on simplicial functor objects](../../../../../Topology/not-yet-classified/quasicategorical-models/precomposition.md)
- [Quasicategory cores, equivalences and lifting](../../../../../Topology/simplicial-homotopy-theory/development-route/quasicategory-core-equivalences.md), for maximality and the Kan condition
- [Coherent nerves and semantic comparisons](../enriched-nerve-semantic-bridges.md), for functor quasicategories

## Proof depends on

- [Adjunction between functors](../../../../adjunctions-and-kan-extensions/adjunction.md), for the two contravariant adjunctions

## Sources

- André Joyal and Myles Tierney, [*Quasi-categories vs Segal spaces*](https://arxiv.org/abs/math/0607820v2), *Contemporary Mathematics* 431 (2007), 277–326. In the linked author version, see Propositions 1.16–1.17 and the notation between them (pp. 6–7), §2 (pp. 8–9) for the two divisions, and Lemma 4.8 and Proposition 4.9 (p. 24) for the diagram and both isomorphisms.
- Jacob Lurie, [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT.pdf), Princeton University Press, 2009, corrected copy of April 9, 2017, Proposition 1.2.5.3 and the following discussion (pp. 35–36), Notation 1.2.7.2 and Proposition 1.2.7.3(1) (p. 39), for the core and the functor quasicategory.
