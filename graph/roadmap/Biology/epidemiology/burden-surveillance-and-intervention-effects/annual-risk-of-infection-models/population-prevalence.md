# Population prevalence is a proportion

Let the hazard `λ = hazard` be nonnegative and
locally integrable, let `P(a, T) = probEverInfected λ a T`, and let `N(a, T)` be the population
of age `a` at time `T`.

* If `N(a, T) ≥ 0` for `a ≥ 0`, and `a ↦ N(a, T)` is integrable over `a ≥ 0` with a positive
  integral, the population prevalence
  `π(T) = (∫ a in Ici 0, P(a, T) N(a, T)) / ∫ a in Ici 0, N(a, T)` satisfies `0 ≤ π(T) < 1`.
* So does its form for a finite set `s` of ages, a sum over single-year age groups in practice,
  `π(T) = (∑ a ∈ s, P(a, T) N(a, T)) / ∑ a ∈ s, N(a, T)`, when every `a ∈ s` has `a ≥ 0` and
  `N(a, T) ≥ 0`, and `∑ a ∈ s, N(a, T) > 0`.

R. M. G. J. Houben and P. J. Dodd, PLoS Medicine 13 (2016), e1002152, Methods, and S1 Text,
“Modelling LTBI burden given ARI”, where the number infected in an age group is the sum of
`P(a, T) N(a, T)` over its ages.
