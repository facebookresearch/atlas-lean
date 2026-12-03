# Infection prevalence rises with age

Let the hazard `λ = hazard` be nonnegative and
locally integrable, and let `P(a, T) = probEverInfected λ a T = 1 - exp (-H(T - a, T))`, with
`H(s, t) = ∫ u in s..t, λ u`. For a fixed time `T`:

* `a ↦ P(a, T)` is monotone (nondecreasing), as a function of every real `a`, ages `a ≥ 0`
  included;
* for all ages `a` and `a'`, `P(a, T) < P(a', T)` if and only if `H(T - a', T - a) > 0`: the
  hazard has positive integral over the extra calendar interval `[T - a', T - a]` to which the
  cohort of age `a'` was exposed (for `a' ≤ a` both sides are false);
* for `a ≤ a'`, `P(a, T) = P(a', T)` if and only if `λ = 0` almost everywhere on
  `(T - a', T - a]`: a stretch of zero hazard gives a plateau, whatever the hazard elsewhere;
* for every set `I` of ages, an age interval in particular, `P(·, T)` is strictly increasing on
  `I` if and only if `H(T - a', T - a) > 0` for all `a < a'` in `I`.

The model is that of R. M. G. J. Houben and P. J. Dodd, PLoS Medicine 13 (2016), e1002152,
Methods, and S1 Text, “Modelling LTBI burden given ARI”.
