# Neumann-`H²` regularity on a domain

`f : ℝⁿ → ℝ` satisfies `MemNeumannH2 Ω f` if
`f ∈ L²(Ω)`, there are weak partial derivatives `Dᵢf ∈ L²(Ω)` of `f` on `Ω`
(`IsWeakPartialDerivOn`, `i < n`), and there is `L ∈ L²(Ω)` with
`∫_Ω L(x) v(x) dx = -∫_Ω ∑ᵢ Dᵢf(x) ∂ᵢv(x) dx`
for every test function `v` on `ℝⁿ` (`IsTestFunctionOn univ`), whose support need not lie in `Ω`.
The source's space is `W₀ = {v ∈ H²(Ω) : ∂ₙv = 0 on ∂Ω}` of (2.1); this identity is the form in
which it enters here.

## Sources

- P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 2, (2.1) (the space `W₀`).
