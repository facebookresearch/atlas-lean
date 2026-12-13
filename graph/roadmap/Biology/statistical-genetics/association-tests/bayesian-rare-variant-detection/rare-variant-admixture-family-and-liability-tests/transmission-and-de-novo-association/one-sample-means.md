# One Sample Means

`oneSampleMeans μ q γ f₀ = ![∫ s, (trioCounts s 0 : ℝ) ∂trioLaw μ q γ f₀,
∫ s, (trioCounts s 1 : ℝ) ∂trioLaw μ q γ f₀, ∫ s, (trioCounts s 2 : ℝ) ∂trioLaw μ q γ f₀,
∫ c, (c.toNat : ℝ) ∂caseControlLaw q γ f₀ true,
∫ c, (c.toNat : ℝ) ∂caseControlLaw q γ f₀ false]`: the expected de novo, transmitted and
non-transmitted counts of one trio, then the expected carrier indicator of one case and of one
control.
