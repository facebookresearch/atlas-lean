# Face1

For an enriched index functor `T : EnrichedFunctor V A B` over a braided
closed base, let `w a : W.obj (op a) ⟶ W'.obj (op (T.obj a))` and
`q a : Q.obj a ⟶ Q'.obj (T.obj a)` be component maps. Assume the diagram-action
compatibility `hQ`: for every `a`, `b`,
`MonoidalClosed.uncurry (Q.map a b) ≫ q b =
 (q a ⊗ₘ T.map a b) ≫ MonoidalClosed.uncurry (Q'.map (T.obj a) (T.obj b))`.
Then `objectMap` and `relationMap` intertwine the diagram faces along `T`.
