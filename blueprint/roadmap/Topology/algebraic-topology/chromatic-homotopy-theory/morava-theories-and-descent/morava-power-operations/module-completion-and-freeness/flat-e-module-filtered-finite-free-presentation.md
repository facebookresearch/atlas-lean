# Flat E-modules are filtered finite-free homotopy colimits

An $E$-module $M$ is flat iff it is equivalent to $\operatorname{hocolim}_{\mathcal I}F$ for a continuous diagram of finite-free $E$-modules over a homotopy-filtered topological category $\mathcal I$.

## Proof sketch

For the forward direction, use the named finite-relation factorization on both parity components and realize its matrices by finite-free E-modules. In the specified cofibrant/fibrant module slice, the first factorization kills the projected sphere relation. The remaining mapping-fiber class is a boundary from a suspended finite-free source; adding that source as a summand kills the chosen-nullhomotopy obstruction. The resulting finite-free comma category is homotopy filtered. The separate admitted model/enriched-bar comparison must then show that its canonical diagram realizes M. Conversely, the actual filtered homotopy-colimit/homotopy-group comparison makes its homotopy a filtered colimit of finite-free coefficient modules, hence flat. No arbitrary projectively-cofibrant structure-map or unproved ordinary-poset replacement is used.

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
- [Flat E-modules factor finite-free homotopy relations](../flat-module-proof/flat-module-homotopy-relation-factorization.md)
- [Flatness kills the comma-category sphere obstruction](../flat-module-proof/flat-comma-sphere-obstruction-killing.md)
- [The flat finite-free module comma category is homotopy filtered](../flat-module-proof/flat-finite-free-comma-homotopy-filtered.md)

## Expansion

Complete the named actual EKMM mapping/function-model and enriched-bar/filtered-homotopy-colimit reconstruction comparisons. The finite-relation and sphere-extension arguments are decomposed below; the full hocolim end state is retained.

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proposition 3.7 and proof, p. 336 (arXiv v2 Proposition3.14)..
