# Decay-rate certificate for the two-class COVID-19 network model

Let `A` be an irreducible
mixing matrix on a nonempty finite index type, let `β_a ≥ 0`, `β_s > 0` be the transmission rates
and `ε > 0` the symptom-onset rate (the recovery rates `r_a`, `r_s` are arbitrary reals), and let
`(s, xa, xs)` solve the two-class network model on `[0, ∞)` with nonnegative initial data. Let
`t₀ ≥ 0` be a time at which every susceptible fraction `s_i(t₀)` is positive, and suppose every
complex eigenvalue `μ` of `M(s(t₀))` has `Re μ ≤ -α`, that is, `λ_max(M(s(t₀))) ≤ -α`. Then there
are a real `r` and a vector `v` on `ι ⊕ ι` with positive entries such that `vᵀ M(s(t₀)) = r vᵀ` and
every complex eigenvalue `μ` of `M(s(t₀))` has `Re μ ≤ r`, and the positive combination
`v ⬝ (xa(t), xs(t))` of the infected fractions satisfies
`v ⬝ (xa(t), xs(t)) ≤ e^{-α (t - t₀)} (v ⬝ (xa(t₀), xs(t₀)))` for every `t ≥ t₀`.

## Sources

- Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control", arXiv:2010.12923v4 (2022), Supplementary Information, Section 4.3, Proposition 4.2 for the model (4.5) (main text (2.1)–(2.2)).
