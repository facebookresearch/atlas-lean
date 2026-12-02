# The function `f₁`

**The function `f₁`** of Kersting, Siri-Jégousse and Wences (equation (2) of the
introduction, (1.2) in the journal version):
`f₁(u) = ∫₀¹ u^{-1-p} (1 - u)^{p-1} sin(π p) / (π p) dp` for `u ∈ (0, 1)`, with real powers. By
Theorem 3.4 (iii) of the source (stated, not proved, in the wanted theorem
`siteFrequencySpectrum_bolthausenSznitman`), `n E[SFS_{n,b}] → μ f₁(u)` when `b / n → u ∈ (0, 1)`,
for mutations at rate `μ` per lineage per unit time. By Theorem 2.1 of the source (not proved
here), `∫_I f₁(u) du` is the expected total length of the branches of the coalescent of an infinite
population whose families have asymptotic frequencies in `I ⊆ (0, 1)`. The source uses `f₁` only
for `u ∈ (0, 1)`; at `p = 0`, where Lean reads `sin(π p) / (π p)` as `0`, the integrand is changed
on a null set only.
