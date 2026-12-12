# Well-posedness of the tumor-density state equation

Let the model `M` satisfy (i)–(ii)
(`Model.Hypotheses`: `Ω ⊆ ℝⁿ` bounded and open, `k` measurable with `0 < k₀ ≤ k ≤ k₁` on `Ω`,
`y₀ ∈ L²(Ω)`, `d(s) (s - s_m) < 0` for `s ≠ s_m`, `d` Lipschitz on each `[-a, a]`, `M₀ > 0`,
`T > 0`). Then for every supply `u ∈ L²(0, T)` the state equation
`y_t - ∇ · (k ∇y) = d(s(t)) y` in `Q = (0, T) × Ω`, `y = 0` on `∂Ω`, `y(0) = y₀`, with
`s(t) = ∫₀ᵗ e^{-M₀ (t - τ)} u(τ) dτ`, has a weak solution `(y, g)` in `L²(0, T; H¹₀(Ω))`
(`Model.IsState`), and any two weak solutions agree, together with their spatial gradients, almost
everywhere on `Q`.

## Sources

- A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an anti-tumor therapy model*, arXiv:2407.08345 (2024), Lemma 2, https://doi.org/10.48550/arXiv.2407.08345.
