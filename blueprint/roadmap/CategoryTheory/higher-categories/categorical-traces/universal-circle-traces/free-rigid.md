# The free rigid symmetric monoidal infinity-category

Fix size universes as in TV15. For a small infinity-category D, let Fr^rig(D) be the free rigid symmetric monoidal infinity-category characterized by Map^tensor(Fr^rig(D), C) ≃ Map(D, C^rig), naturally in the symmetric monoidal infinity-category C. C^rig is the full infinity-category of dualizable objects, not the groupoidal core. The adjunction is in the source's infinity-category of symmetric monoidal infinity-categories; it is not an ordinary-category constructor.

## Proof sketch

Use the exact source presentable/model setting for the rigid-object functor C↦C^rig. Its preservation of products and homotopy pullbacks is proved using duality data. In addition supply the source compact-generation and regular-cardinal filtered-colimit/accessibility conditions required by TV15 Proposition1.9(2), as applied in Theorem2.10. Limit preservation alone is not an adjoint-existence proof. HSS§2.1 quotes the resulting free-rigid adjunction; a full project implementation/model comparison remains a separate required producer.

## Depends on

- [Dualizable object in a symmetric monoidal higher category](../../../monoidal-categories/higher-algebra/derived-morita-theory/stable-linear-categories/dualizable-object.md)
- [Accessible dualizable-object functors and free rigid adjoints](coherent-actions-and-source-models/free-rigid-accessible-adjoint-application.md)
- [Symmetric monoidal infinity-category](../../../monoidal-categories/higher-algebra/derived-morita-theory/monoidal-categories-and-algebras/symmetric-monoidal-infinity-category.md)

## Expansion

A project point-set free-rigid construction and comparison with the source's size-controlled infinity-category remain separate suppliers. No existing ordinary monoidal free construction receives native credit for this node. Explicitly supply the source size-controlled compact-generation/accessibility input in the adjoint argument; do not infer it from limits alone.

## Sources

- TV15 Theorem 2.10 and proof, printed pp.36–38; HSS17 §2.1, printed pp.8–9

- Bertrand Toën and Gabriele Vezzosi, *Caractères de Chern, traces équivariantes et géométrie algébrique dérivée*, Selecta Mathematica 21 (2015), 449–554, DOI 10.1007/s00029-014-0158-6 — [fixed checked author edition](https://arxiv.org/pdf/0903.3292v2).
- Marc Hoyois, Sarah Scherotzke and Nicolò Sibilla, *Higher traces, noncommutative motives, and the categorified Chern character*, Advances in Mathematics (2017), DOI 10.1016/j.aim.2017.01.008 — [fixed checked edition](https://arxiv.org/pdf/1511.03589v3).
