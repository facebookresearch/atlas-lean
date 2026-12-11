# Map

For an enriched index functor `T : EnrichedFunctor V A B` over a braided
closed base, let `w a : W.obj (op a) ⟶ W'.obj (op (T.obj a))` and
`q a : Q.obj a ⟶ Q'.obj (T.obj a)` be component maps. Assume both action
compatibilities: for every `a`, `b`, `hW` is the equation
`MonoidalClosed.uncurry (W.map (op b) (op a)) ≫ w a =
 (w b ⊗ₘ T.map a b) ≫
 MonoidalClosed.uncurry (W'.map (op (T.obj b)) (op (T.obj a)))`, and `hQ` is
`MonoidalClosed.uncurry (Q.map a b) ≫ q b =
 (q a ⊗ₘ T.map a b) ≫ MonoidalClosed.uncurry (Q'.map (T.obj a) (T.obj b))`.
If the named object/relation coproducts and coequalizers exist for both pairs,
`w a ⊗ₘ q a` descends to a map `weightedCoend W Q ⟶ weightedCoend W' Q'`.
