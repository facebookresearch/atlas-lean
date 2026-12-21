# Representable By Universal Evaluation iso ext

For `e : (linearMapFamilyPresheaf M N).RepresentableBy W` and
`hev : MonoidalClosed.uncurry (e.homEquiv (𝟙 W)).hom = ev`, assume
`hg : (p.hom.hom ⊗ₘ g.hom) ≫ ev = ev ≫ q.hom.hom` and
`hg' : (p.hom.hom ⊗ₘ g'.hom) ≫ ev = ev ≫ q.hom.hom`. Then:
`g = g'`.
