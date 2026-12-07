# Balanced of unit Points

In a braided closed base `V`, assume the tensor unit is a separator:
`hU : IsSeparator (𝟙_ V)`. Let `W`, `F` be an enriched weight and diagram on the
`V`-enriched index `A`, with `q a : M ⊗ (W.obj (op a) ⊗ F.obj a) ⟶ Z`.
For every `a`, `b` and `p : 𝟙_ V ⟶ (a ⟶[V] b)`, write
`wₚ = (ρ_ (W.obj (op b))).inv ≫ W.obj (op b) ◁ p ≫
 MonoidalClosed.uncurry (W.map (op b) (op a))` and
`fₚ = (ρ_ (F.obj a)).inv ≫ F.obj a ◁ p ≫ MonoidalClosed.uncurry (F.map a b)`.
Assume the unit-point balancing equations `hq`:
`(M ◁ (wₚ ⊗ₘ 𝟙 (F.obj a))) ≫ q a =
 (M ◁ (𝟙 (W.obj (op b)) ⊗ₘ fₚ)) ≫ q b` for all such `a`, `b`, `p`.
Then `q` satisfies `Balanced W F (tensorLeft M) q`: for every `a`, `b`,
`(M ◁ face0 W F a b) ≫ q a = (M ◁ face1 W F a b) ≫ q b`
on the full Hom-object relation.
