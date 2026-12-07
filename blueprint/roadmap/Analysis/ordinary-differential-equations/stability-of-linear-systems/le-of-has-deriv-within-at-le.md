# Relaxation bound for `f' ≤ K - k f`

Let `k > 0`, let `f` be continuous on `[t₀, ∞)`,
and let `f` have right derivative `f'(t)` at every `t ≥ t₀` with `f'(t) ≤ K - k f(t)`. Then for
every `t ≥ t₀`,
`f(t) ≤ K / k + max (f(t₀) - K / k) 0 · e^{-k (t - t₀)}`.
In particular `f(t₀) ≤ K / k` gives `f ≤ K / k` on `[t₀, ∞)`. This is Mathlib's Gronwall bound
`le_gronwallBound_of_liminf_deriv_right_le` with rate `-k` and forcing `K`, in closed form.

## Sources

- D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, inequality (1.4) and the comparison principle for ODEs it invokes.
