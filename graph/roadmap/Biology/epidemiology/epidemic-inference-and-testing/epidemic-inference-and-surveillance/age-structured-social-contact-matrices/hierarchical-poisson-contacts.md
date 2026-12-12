# Existence and basic properties of the hierarchical Poisson contact law

Let `K > 0` age groups and `n` participants have ages `a_i`, sociabilities `σ_i > 0`,
cohabitant counts `ν_{i,α} ∈ ℕ`, attendances `w_i, s_i ∈ Fin 2`, backgrounds
`δH, δW, δS ≥ 0`, rates `λ^L_c > 0` and hyperparameters `ε^L_c`, with the prior
`log λ^L_c = (∑_{d ∈ N(c)} ε^L_d) / |N(c)|` for every location `L` and cell `c`. Write
`μ^L_{i,α} = σ_i λ^L_{(a_i,α)} E^L_{i,α}` (`contactMean`). Then there is a probability
measure `P` on count vectors `X^L_{i,α} ∈ ℕ` such that:

1. the counts are independent, with `X^L_{i,α} ~ Poisson(μ^L_{i,α})`;
2. each count is integrable, with `E[X^L_{i,α}] = μ^L_{i,α}`;
3. for every `m ∈ ℕ`, the Poisson law of home mean `σ_i λ^H_{(a_i,α)} (m + δH)` has mean
   `σ_i λ^H_{(a_i,α)} m + σ_i λ^H_{(a_i,α)} δH`;
4. if `w_i = s_i = 0`, then `E[X^W_{i,α}] = σ_i λ^W_{(a_i,α)} δW` and
   `E[X^S_{i,α}] = σ_i λ^S_{(a_i,α)} δS`;
5. `μ^L_{i,α} / μ^M_{i,β}` is unchanged when `σ_i` is replaced by `1` (real division with
   `x / 0 = 0`, so this also holds at zero denominators);
6. every cell `c` has `c ∈ N(c)` and `1 ≤ |N(c)| ≤ 5`;
7. for adjacent cells `c` and `d`, `c ∈ N(d)` and `d ∈ N(c)`, and for `e ∈ {c, d}`,
   `1 / |N(e)| > 0` and
   `log λ^L_e = (ε^L_c + ε^L_d + ∑_{q ∈ N(e) ∖ {c, d}} ε^L_q) / |N(e)|`.

`Fin K` relabels ages `1, …, K`. No distribution for the hyperparameters or sociability is
specified: the law is conditional on their fixed values.

## Sources

- K. Prem, A. R. Cook and M. Jit, "Projecting social contact matrices in 152 countries using contact surveys and demographic data", PLoS Computational Biology 13(9) (2017), e1005697, Materials and methods, "Hierarchical model of POLYMOD contact data", Eq. (1), and Results, "Contact patterns at home". https://doi.org/10.1371/journal.pcbi.1005697.
