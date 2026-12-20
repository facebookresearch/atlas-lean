# Annual risk of infection

Let the hazard `λ = hazard` be locally integrable, let
`P(a, T) = probEverInfected λ a T`, and let `H(s, t) = ∫ v in s..t, λ v`. For the year
`[u, u + 1]`:

* for every age `x`, among the cohort of age `x` at time `u` (born at `u - x`), the fraction of
  those uninfected at `u` who are infected by `u + 1` is
  `(P(x + 1, u + 1) - P(x, u)) / (1 - P(x, u)) = 1 - exp (-H(u, u + 1))`, the same for every
  cohort: this is the annual risk of infection `r(u)`;
* in a year of constant hazard, `λ v = c` for `v ∈ [u, u + 1]`, `r(u) = 1 - e^{-c}`;
* for every `c ≥ 0`, `c - c ^ 2 / 2 ≤ 1 - e^{-c} ≤ c`, and `1 - e^{-c} ∼ c` as `c → 0`
  (`Asymptotics.IsEquivalent`): in a year of small constant hazard `λ`, the annual risk is close
  to `λ`, below it by at most `λ ^ 2 / 2`.

The model is that of R. M. G. J. Houben and P. J. Dodd, PLoS Medicine 13 (2016), e1002152,
Methods, and S1 Text, “Modelling LTBI burden given ARI”, which approximates `1 - e^{-λ a}` by
`λ a` in “Uncertainty in ARI estimates from TST surveys”.
