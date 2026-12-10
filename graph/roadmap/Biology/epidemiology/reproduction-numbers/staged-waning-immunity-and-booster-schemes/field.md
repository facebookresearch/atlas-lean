# Vector field of the staged-waning-immunity model

A state `x : Unit ⊕ Fin (n + 1) → ℝ` holds
the prevalence `I = x (.inl ())` and the susceptible stages `S_i = x (.inr i)` for `i = 0, …, n`.
Write `S = fun j => x (.inr j)`. The `I` component of `field n P x` is
`I * (∑ j, β j * S j - (r + μ))`. Its `S_i` component is
`(suscMatrix n P *ᵥ S) i + c_i + I * (d_i - β i * S i)`, where `c_i = μ` if `i = n` and `0`
otherwise, and `d_i = r` if `i = 0` and `0` otherwise. `field_inr_zero`, `field_inr_of_lt` and
`field_inr_last` write the `S_i` components stage by stage.

## Sources

- S. Elgart, *A perturbative approach to the analysis of many-compartment models characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 2.1, system (2.1) with the rates of Eq. (2.2).
