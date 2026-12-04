# The action-groupoid permutation colimit comparison

Let f:A//H→BH and Z:BH→Mod_E. The left Kan extension f_!(f^*Z) is the permutation tensor E[A] wedge_E Z, with its diagonal H-action. Consequently colim_(A//H)f^*Z≅(E[A] wedge_E Z)_(hH).

## Proof sketch

The projection is the groupoid fibration with discrete fiber A. Its pointwise left Kan extension sums the copies of Z over that fiber, and transport acts simultaneously on the labels and on Z. This is exactly the displayed permutation tensor. Composition of the two colimit left adjoints proves the final identity: maps into any target are the same coherent families from the original action-groupoid diagram. No ordinary coinvariant or projectively-cofibrant structure-map assertion is used.

## Depends on

- [Group deloopings and finite action groupoids](group-delooping-and-action-groupoid.md)
- [The finite permutation E-module and its fold](finite-permutation-e-module.md)
- [Homotopy orbits of an E-module action](e-module-action-homotopy-orbits.md)

## Proof depends on

- [Pointwise left Kan extension](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/pointwise-left-kan-extension.md)

## Sources

- T. Nikolaus and P. Scholze, On topological cyclic homology, Acta Mathematica221(2018)203–409; checked authorv2. — [source edition](https://arxiv.org/pdf/1707.01799v2), Definition I.1.5 and following Kan-extension convention,pp. 11–12.
- J. Lurie, Higher Topos Theory, Princeton2009, corrected2012authorcopy. — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Propositions4.3.2.17 and4.3.3.7,pointwise Kan/adjunction; specialization to the finite action-groupoid projection.
