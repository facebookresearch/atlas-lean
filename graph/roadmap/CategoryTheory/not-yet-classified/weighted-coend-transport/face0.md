# Face0

For an enriched index functor `T : EnrichedFunctor V A B` over a braided
closed base, let `w a : W.obj (op a) ⟶ W'.obj (op (T.obj a))` and
`q a : Q.obj a ⟶ Q'.obj (T.obj a)` be component maps. Assume the weight-action
compatibility `hW`: for every `a`, `b`,
`MonoidalClosed.uncurry (W.map (op b) (op a)) ≫ w a =
 (w b ⊗ₘ T.map a b) ≫
 MonoidalClosed.uncurry (W'.map (op (T.obj b)) (op (T.obj a)))`.
Then `objectMap` and `relationMap` intertwine the weight faces along `T`.
