# Extinction Prob

Kendall's extinction probability `α(s, t) = B(s, t) / (1 + B(s, t))`, with `B` the death
integral `deathIntegral b d s t`. For rates continuous on `[s, ∞)` with `d ≥ 0` there, every
solution `p` of the forward equations from one individual at time `s` has `p t 0 = α(s, t)` for
every `t ≥ s` (`IsForwardSolution.eq_extinctionProb`).
