# Three Tip Likelihood

`threeTipLikelihood b d x₁ x₂ = 2 * treeDensity b d x₂ .nil * treeDensity b d x₂
(.node x₁ .nil .nil)`: the root splits at age `x₂`, and one daughter splits at age `x₁`.
The factor `2` counts the two choices of which daughter splits. There is no incoming root
edge or root speciation factor.
