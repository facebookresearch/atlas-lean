# Representable By Universal Evaluation right injective

For `e : (linearMapFamilyPresheaf M N).RepresentableBy W`, the universal evaluation
determines every parameter morphism by the following injectivity statement:
`Function.Injective (fun f : V ⟶ W ↦ ((𝟙 M.X) ⊗ₘ f) ≫ MonoidalClosed.uncurry (e.homEquiv (𝟙
W)).hom)`.
