# Iso

On a `V`-enriched index `A` over a braided closed base, suppose the weight
and diagram component isomorphisms `eW`, `eQ` satisfy both action compatibilities.
For every `a`, `b`, `hW` is the equation
`MonoidalClosed.uncurry (W.map (op b) (op a)) ≫ (eW a).hom =
 ((eW b).hom ⊗ₘ 𝟙 (a ⟶[V] b)) ≫
 MonoidalClosed.uncurry (W'.map (op b) (op a))`, and `hQ` is the equation
`MonoidalClosed.uncurry (Q.map a b) ≫ (eQ b).hom =
 ((eQ a).hom ⊗ₘ 𝟙 (a ⟶[V] b)) ≫ MonoidalClosed.uncurry (Q'.map a b)`.
If the named object/relation coproducts and coequalizers exist for both pairs,
the tensor component maps descend to `weightedCoend W Q ≅ weightedCoend W' Q'`.
