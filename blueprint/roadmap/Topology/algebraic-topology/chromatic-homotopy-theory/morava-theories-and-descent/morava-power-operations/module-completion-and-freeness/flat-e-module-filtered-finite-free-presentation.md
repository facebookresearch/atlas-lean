# Flat E-modules are filtered finite-free homotopy colimits

An $E$-module $M$ is flat iff it is equivalent to $\operatorname{hocolim}_{\mathcal I}F$ for a continuous diagram of finite-free $E$-modules over a homotopy-filtered topological category $\mathcal I$.

## Proof sketch

For the forward implication take fibrant-cofibrant finite-free modules mapping to $M$ and form the full topological comma category. Finite equations among elements of $\pi_*M$ factor through free finite systems by flatness. Applied also to higher homotopies of maps from finite-free objects, this gives common targets and the sphere-extension property. The canonical diagram recovers $M$ because every homotopy class has a finite-free representative and every relation is killed at a later object. Conversely filtered homotopy commutes with the diagram and finite-free homotopy is flat, so the colimit is flat.

## Depends on

- [Flat Morava E-modules](../e-modules-and-completion/flat-morava-e-module.md)
- [Finite-free module homotopy has a finite wedge realization](finite-free-module-wedge-realization.md)
- [A homotopy-filtered category enriched in spaces](homotopy-filtered-topological-category.md)

## Proof depends on

- [The specified EKMM module category](../../../../stable-homotopy-theory/ekmm-topological-module-model/ekmm-r-module-category.md)
- [The specified EKMM module mapping spaces](../../../../stable-homotopy-theory/ekmm-topological-module-model/ekmm-module-topological-enrichment.md)
- [The enriched bar in the tensored module model](../../../../../../CategoryTheory/enriched-categories/topological-categories/enriched-bar-in-tensored-category.md)
- [The model and replacement hypotheses for a derived bar](../../../../../../CategoryTheory/enriched-categories/topological-categories/enriched-bar-cofibrancy-hypotheses.md)
- [Finite-free module homotopy is an equivalence](finite-free-module-homotopy-equivalence.md)

## Expansion

full flatness relation criterion and enriched comma-category sphere-extension proof: Rezk states the theorem and sketches this route; precise linear-relation/homotopy-colimit supports must be supplied or kept as not_ready by root.

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proposition 3.7 and proof, p. 336 (arXiv v2 Proposition3.14)..
