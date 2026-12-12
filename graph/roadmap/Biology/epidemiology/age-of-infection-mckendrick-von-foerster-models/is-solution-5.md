# Solutions of the age-structured SEQIR model

**Solutions of the age-structured SEQIR model** (Kumar and Abbas 2020, Eq. (2.3)): the
fractions `s a t`, `e a t`, `q a t`, `i a t` of susceptible, exposed, quarantined and infectious
individuals at age `a` and time `t`. For `t > 0` they equal `1, 0, 0, 0` at age `0` and are
continuous at age `0` from the right; at all `a > 0` and `t > 0` they are differentiable in `a`
and in `t`, and along cohorts `(∂_t + ∂_a) s = -φ s`, `(∂_t + ∂_a) e = φ s - (μ₁ + q₁) e`,
`(∂_t + ∂_a) q = q₁ e - (γ₁ + γ₂) q` and `(∂_t + ∂_a) i = μ₁ e + γ₁ q - γ i`, where
`φ(a, t) = forceOfInfection U k₁ k₂ (i · t) a = ∫₀^∞ k₁(a) k₂(σ) U(σ) i(σ, t) dσ`. The recovered
fraction is `r = 1 - s - e - q - i`.
