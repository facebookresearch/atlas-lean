# Accessible dualizable-object functors and free rigid adjoints

Fix a universe U with an enclosing universe for the source's categories of U-small symmetric monoidal infinity-categories. The dualizable-object functor C ↦ C^rig preserves U-small limits and the filtered colimits required by the regular-cardinal accessible adjoint theorem. With the source's presentability and compact-generation hypotheses it admits a left adjoint. Compose rigidification with the free symmetric-monoidal construction to obtain Fr^rig on infinity-categories. The result is rigid, and for 1≤m≤n the free-rigid construction on (infinity,n)-categories preserves (infinity,m)-categories. C^rig retains every morphism between its dualizable objects; it is not only the maximal core.

## Proof sketch

The limit claim follows from the contractible space of duality data: dualizability is detected in each component of a monoidal limit. In a filtered colimit, a chosen dual pair, evaluation, coevaluation and triangle homotopies descend to a common stage; the chosen model for Cat-infinity colimits must preserve these finite data. Apply the regular-cardinal accessible adjoint theorem with both limit and filtered-colimit preservation. The rigidification unit/universal property makes the output rigid. Compatibility of (iota_m C)^rig and iota_m(C^rig), together with the adjunction, gives dimension preservation.

## Depends on

- [Symmetric monoidal infinity-category](../../../../monoidal-categories/higher-algebra/derived-morita-theory/monoidal-categories-and-algebras/symmetric-monoidal-infinity-category.md)
- [Dualizable object in a symmetric monoidal higher category](../../../../monoidal-categories/higher-algebra/derived-morita-theory/stable-linear-categories/dualizable-object.md)
- [Presentable infinity-category](../../../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/presentable-infinity-category.md)
- [Representability criterion for higher adjoints](../../../infinity-category-theory/yoneda-and-presheaves/representability-criterion-for-adjoints.md)

## Expansion

Supply the exact size-controlled accessible adjoint argument and filtered duality-data descent in the chosen source/project model before linking a native free-rigid constructor. Preserve all U/V and regular-cardinal hypotheses; no limit-only proof or ordinary-category substitute.

## Sources

- TV15 Proposition1.9(2), Theorem2.10 and Lemma2.11, printed pp22–23 and36–38
- HSS17 §2.2, printed pp9–10
- Higher Algebra Lemma4.6.1.10 and Proposition4.6.1.11 for limits

- Bertrand Toën and Gabriele Vezzosi, *Caractères de Chern, traces équivariantes et géométrie algébrique dérivée*, Selecta Mathematica 21 (2015), 449–554, DOI 10.1007/s00029-014-0158-6 — [fixed checked author edition](https://arxiv.org/pdf/0903.3292v2).
- Marc Hoyois, Sarah Scherotzke and Nicolò Sibilla, *Higher traces, noncommutative motives, and the categorified Chern character*, Advances in Mathematics (2017), DOI 10.1016/j.aim.2017.01.008 — [fixed checked edition](https://arxiv.org/pdf/1511.03589v3).
