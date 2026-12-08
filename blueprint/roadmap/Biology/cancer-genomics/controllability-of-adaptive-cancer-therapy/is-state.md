# Tumor-density state of a supply

For a supply `u`, a pair `(y, g)` is a state of the model
when it is a weak solution (`IsWeakSolution`) of
`y_t - ∇ · (k ∇y) = d(s(t)) y`, `y = 0` on `∂Ω`, `y(0) = y₀`, with the drug concentration
`s = drugConcentration M₀ u`, `s(t) = ∫₀ᵗ e^{-M₀ (t - τ)} u(τ) dτ`.

## Sources

- A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an anti-tumor therapy model*, arXiv:2407.08345 (2024), equations (1)–(3), https://doi.org/10.48550/arXiv.2407.08345.
