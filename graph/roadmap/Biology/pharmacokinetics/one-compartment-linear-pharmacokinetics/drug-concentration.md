# Drug concentration under a supply schedule

The normalized tissue concentration driven by
the supply `u` with first-order elimination rate `M₀`,
`s(t) = ∫₀ᵗ e^{-M₀ (t - τ)} u(τ) dτ`, the variation-of-constants solution of
`s'(t) + M₀ s(t) = u(t)`, `s(0) = 0` (`isSolution_drugConcentration`). It is the relaxation
`relaxation M₀ u 0` with zero initial value. It is defined for every real `t`, as an oriented
interval integral, and is used for `t ∈ [0, T]`; for a supply that is not interval integrable the
integral takes Lean's value `0`.

## Sources

- A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an anti-tumor therapy model*, arXiv:2407.08345 (2024), equation (2) and the proof of Lemma 1, https://doi.org/10.48550/arXiv.2407.08345.
