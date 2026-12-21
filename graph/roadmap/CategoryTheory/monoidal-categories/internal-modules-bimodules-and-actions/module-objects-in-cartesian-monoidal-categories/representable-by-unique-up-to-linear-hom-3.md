# Representable By Unique Up To Linear Hom evaluation

For `e : (linearMapFamilyPresheaf M N).RepresentableBy W`, the forward comparison satisfies
the evaluation equation:
`((𝟙 M.X) ⊗ₘ (e.uniqueUpToIso (linearMapFamilyPresheafRepresentableBy M N)).hom) ≫
evaluation M N = MonoidalClosed.uncurry (e.homEquiv (𝟙 W)).hom`.
