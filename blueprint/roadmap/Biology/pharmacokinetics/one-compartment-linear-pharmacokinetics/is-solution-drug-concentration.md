# The Duhamel integral solves the pharmacokinetic equation

For every elimination rate `M₀`,
horizon `T ≥ 0` and supply `u` integrable on `[0, T]`, the concentration
`s(t) = ∫₀ᵗ e^{-M₀ (t - τ)} u(τ) dτ` is a Carathéodory solution of `s' = -M₀ s + u` on `[0, T]`
with `s(0) = 0`: it is absolutely continuous on `[0, T]` and satisfies the equation at almost every
`t ∈ [0, T]` (`MathlibExt.Analysis.ODE.Caratheodory.IsSolution`, state operator `s ↦ -M₀ s`, input
operator the identity).

## Sources

- A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an anti-tumor therapy model*, arXiv:2407.08345 (2024), equation (2) and the proof of Lemma 1, https://doi.org/10.48550/arXiv.2407.08345.
