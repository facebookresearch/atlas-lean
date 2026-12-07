# The Bernoulli parameter as `1 - k_{i+2} / k_i`

For `Δk ≥ 0` (`hΔk`) and `i + 2 ≤ e`
(`hi`), `survivalProb e Δk i = 1 - deathRate e Δk (i + 2) / deathRate e Δk i`, that is
`2 Δk / k_i = 1 - k_{i+2} / k_i` with `k_i = deathRate e Δk i`. (Context, not proved here: for
`Δk > 0` this is the survival probability `1 - d / b` of a linear birth–death process with
`b = k_i` and `d = k_{i+2}`, compare
`MathlibExt.Probability.InhomogeneousLinearBirthDeath.survivalProb_const`; the source's §3.1 and
§5.1 explain why these rates apply to a new escape mutant of class `𝓔_{i+2}` while `𝓔_i`
dominates.)

## Sources

- Leviyang (2012), arXiv:1108.0686v1, Eqs. (2.11) and (3.14), §3.1 and §5.1.
