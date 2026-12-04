# The flat finite-free module comma category is homotopy filtered

Let M be a fibrant flat Morava E-module. Let C(M) be the full topological subcategory of Mod_E/M spanned by a set of cofibrant/fibrant slice objects whose underlying E-modules are finite free, containing a representative of every finite-free slice object up to weak equivalence, with the specified slice mapping spaces and their induced coherent comparisons. Then C(M) is homotopy filtered in Rezk’s sense: it has common targets for every finite family, including the empty family, and every mapping-space sphere becomes disk-extendable after a map of targets.

## Proof sketch

For a finite family take its finite wedge with the map to M. Factor that map as an acyclic cofibration followed by a fibration, producing a cofibrant/fibrant slice object with the same finite-free homotopy type. The empty family uses the same factorization of0→M and supplies a representative with zero homotopy. The sphere-extension axiom is the two-stage obstruction-killing theorem. Passing to the chosen representative set preserves these maps and homotopies because it consists of cofibrant/fibrant slice objects in the same weak-equivalence classes. This establishes the actual comma-category filtering; the separate enriched-bar/filtered-hocolim comparison is still required to conclude that its diagram realizes M.

## Depends on

- [Flatness kills the comma-category sphere obstruction](flat-comma-sphere-obstruction-killing.md)
- [The topological enrichment of EKMM modules](../../../../stable-homotopy-theory/ekmm-topological-module-model/ekmm-module-topological-enrichment.md)

## Proof depends on

- [Strictifying a finite-free map over the module](module-slice-map-strictification.md)
- [A homotopy-filtered category enriched in spaces](../module-completion-and-freeness/homotopy-filtered-topological-category.md)

## Expansion

small representative choice and actual enriched homotopy-colimit reconstruction: Filtering proof supplied; the independent Root/Higher model/bar/pi-hocolim route is not replaced by an unproved ordinary-poset or HoveyA.9 claim..

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, HHA11(2)(2009)327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), §3.7 and Proposition3.7,p336 (arXivv2§3.13/Proposition3.14),the exact chosen finite-free slice category.
