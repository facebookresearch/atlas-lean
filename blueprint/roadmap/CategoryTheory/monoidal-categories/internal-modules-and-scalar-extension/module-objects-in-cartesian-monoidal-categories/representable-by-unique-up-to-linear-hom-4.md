# Representable By Unique Up To Linear Hom inv evaluation

For `e : (linearMapFamilyPresheaf M N).RepresentableBy W`, the inverse comparison satisfies
the evaluation equation:
`(M.X ◁ (e.uniqueUpToIso (linearMapFamilyPresheafRepresentableBy M N)).inv) ≫
MonoidalClosed.uncurry (e.homEquiv (𝟙 W)).hom = evaluation M N`.
