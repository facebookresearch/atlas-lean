# Vector field of the day–night commuting metapopulation SIR model

For a value `a` of the
switch and a state `x`, whose entries `x i 0 = S_i`, `x i 1 = I_i` and `x i 2 = R_i` are the
susceptible, infectious and recovered fractions of the residents of city `i`, the right-hand
side of

`S_i' = μ - a β_i S_i I_i - (1 - a) S_i ∑_j β_j p_ij I_j^eff - μ S_i`,

`I_i' = a β_i S_i I_i + (1 - a) S_i ∑_j β_j p_ij I_j^eff - (γ + μ) I_i`,

`R_i' = γ I_i - μ R_i`,

where `I_j^eff = (∑_k p_kj I_k n_k) / P_j^eff` is the effective daytime prevalence of city `j`
and `P_j^eff = ∑_k p_kj n_k` its effective daytime population, with Lean's convention `x / 0 = 0`
when `P_j^eff = 0`. The value `a = 1` gives the night, when the cities do not interact, `a = 0`
the day, and a constant `a ∈ [0, 1]` the time-averaged system, in which `a` is the fraction of
time spent at home.

## Sources

- M. S. Aronna and L. M. Moschen, Infect. Dis. Model. 9 (2024) 1198–1222, model (1).
