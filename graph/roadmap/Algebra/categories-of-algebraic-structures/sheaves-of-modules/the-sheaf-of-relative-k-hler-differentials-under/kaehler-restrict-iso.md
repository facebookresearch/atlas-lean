# Restriction of the sheaf of relative differentials to an open (Stacks Project, Tag 01US)

For a scheme `X` over a ring `R` (via `f : X ⟶ Spec R`) and an open immersion `j : Y ⟶ X`, the
restriction `j^* Ω_{X/R}` (`Scheme.Modules.restrict`) is isomorphic, as an `𝒪_Y`-module, to the
sheaf of relative differentials `(j ≫ f).kaehler` of `Y` over `R`. On sections over `V ⊆ Y` the
inverse sends `d s` to `d ((j^♯)⁻¹ s) ∈ Γ(Ω_{X/R}, j(V))` (`kaehlerRestrictIso_inv_d`). The base
is the constant ring `R` rather than a base scheme `S`.
