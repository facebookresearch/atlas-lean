# Equivalences between exit paths

Let $X\to P$ be poset-stratified and suppose its exit-path simplicial set is a quasi-category. An edge of $\operatorname{Sing}_P(X)$ is an equivalence if and only if its image in $N(P)$ is degenerate, or equivalently its underlying path has image in one stratum. Thus $\operatorname{Sing}_P(X)\to N(P)$ reflects equivalences. The hypothesis concerns the actual simplicial set, not a fibrant replacement.

## Depends on

- [Exit-path simplicial set](exit-path-simplicial-set.md)
- [Quasi-categories and inner horn fillers](../../quasi-category.md)
- [Is Equivalence Edge](../../../not-yet-classified/quasicategorical-models/is-equivalence-edge.md)

## Proof

Every functor preserves equivalences, and in the nerve of a poset the only equivalences are identity arrows. Conversely an edge projecting to an identity belongs to the fibre over that label. This fibre is a Kan complex, so the edge is invertible there and remains an equivalence after inclusion. The simplex formula for $\operatorname{Sing}_P(X)$ identifies projecting to an identity with lying entirely in one stratum.

## Proof depends on

- [Fibres of the exit-path simplicial set](exit-path-stratum-fibre.md)
- [Quasicategory cores, equivalences and lifting](../quasicategory-core-equivalences.md)
- [Map](../../../not-yet-classified/quasicategorical-models/map.md)

## Sources

- Peter J. Haine, [*On the homotopy theory of stratified spaces*](https://doi.org/10.24033/asens.2576), Annales scientifiques de l'École normale supérieure 57 (2024), 351–384, §0.1, §1.2.7 and Proposition 2.2.4(2.2.4.3–4).
- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, the proof of Theorem A.6.4(3). Once the exit-path simplicial set is a quasi-category, the argument uses the Kan fibres, not conicality.
