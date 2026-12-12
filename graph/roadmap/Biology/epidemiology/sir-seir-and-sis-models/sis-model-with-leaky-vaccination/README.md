# SIS model with leaky vaccination

## Two comparison lemmas for differential inequalities

- [Nonnegativity propagates along a differential inequality](nonneg-of-has-deriv-at.md)
- [Exponential comparison for a linear differential inequality](le-mul-exp-of-has-deriv-at.md)

## The model, the reproduction number and the critical coverage

- [Solution of the SIS model with leaky vaccination](is-solution.md)
- [Vaccinated reproduction number](rv.md)
- [Critical vaccination coverage](critical-coverage.md)

## Threshold algebra

- [Without transmission the vaccinated reproduction number is zero](rv-zero-transmission.md)
- [At zero coverage the vaccinated reproduction number is the SIS R₀](rv-zero-coverage-eq-r0.md)
- [For β, γ, ε > 0, Rᵥ < 1 iff p exceeds the critical coverage](rv-lt-one-iff.md)
- [For β, γ, ε > 0, Rᵥ ≤ 1 iff p is at least the critical coverage](rv-le-one-iff.md)
- [For β, γ, ε > 0, Rᵥ > 1 iff p is below the critical coverage](one-lt-rv-iff.md)
- [For ε > 0, the critical coverage is at most one iff ε ≥ 1 − γ/β](critical-coverage-le-one-iff.md)
- [For β, γ, ε > 0, if R₀ ≤ 1 the critical coverage is nonpositive](critical-coverage-nonpos.md)

## Conservation and the reduction to the SIS model

- [The unvaccinated group size is conserved](unvaccinated-total.md)
- [The vaccinated group size is conserved](vaccinated-total.md)
- [A vaccine of zero efficacy gives the unvaccinated SIS model](to-sis.md)
- [With zero efficacy and γ < β, an infection present at time 0 settles at the SIS level](tendsto-total-infected-endemic-of-effica.md)
- [The total-infected equation](has-deriv-at-total-infected.md)

## Forward invariance of the nonnegative orthant

- [The total infected stays nonnegative](total-infected-nonneg.md)
- [Forward invariance of the nonnegative orthant](nonneg.md)

## The disease-free side

- [With Rᵥ ≤ 1 the total infected never exceeds its initial value](total-infected-le-initial.md)
- [Exponential bound on the total infected](total-infected-le-exp.md)
- [At Rᵥ = 1 the total infected obeys an algebraic bound](total-infected-le-critical.md)
- [For Rᵥ < 1, or Rᵥ = 1 with ε < 1 and β > 0, the infection dies out](tendsto-dfe.md)
- [For 0 < ε < 1, reaching the critical coverage clears the infection](tendsto-dfe-of-critical-coverage-le.md)

## The endemic equilibrium

- [Endemic equilibrium of the vaccination model](is-endemic-eq.md)
- [An endemic equilibrium is a constant solution](is-solution-const-endemic.md)
- [The disease-free state is a constant solution](is-solution-const-dfe.md)
- [An endemic equilibrium forces Rᵥ > 1](one-lt-rv-of-is-endemic-eq.md)
- [For 0 < p < 1 and ε < 1, Rᵥ > 1 gives an endemic equilibrium](exists-is-endemic-eq.md)
- [Endemic infective levels lie below the group sizes](lt-groups.md)
- [Uniqueness of the endemic equilibrium](unique.md)

## The Lyapunov function and global stability

- [Lyapunov function of the endemic equilibrium](lyapunov.md)
- [Derivative of the Lyapunov function along the infected field](lyapunov-deriv.md)
- [The Volterra function is at most the squared gap over x](volterra-le-sq-div.md)
- [The Lyapunov derivative identity at an endemic equilibrium](lyapunov-deriv-eq.md)
- [For γ ≥ 0 the Lyapunov derivative is at most its two squared terms](lyapunov-deriv-le.md)
- [The Lyapunov derivative along solutions](has-deriv-at-lyapunov.md)
- [Infectives present in both groups at time zero stay positive](infected-pos.md)
- [With infectives in both groups, the Lyapunov function never exceeds its initial value](lyapunov-le-initial.md)
- [With an endemic equilibrium and infectives in both groups, Iᵤ stays bounded away from zero](persistence.md)
- [With β > 0 and infectives in both groups, the Lyapunov function decays exponentially](exists-lyapunov-le-exp.md)
- [With infectives in both groups, the squared distance to equilibrium is at most 2N times V](sq-add-sq-le-lyapunov.md)
- [Attractivity of the endemic equilibrium for infections in both groups](tendsto-endemic.md)
- [Lyapunov stability of the endemic equilibrium](endemic-stability.md)
- [For β > 0 and 0 < ε < 1, below the critical coverage, infections in both groups become endemic](tendsto-endemic-of-lt.md)

## Basic reproduction number of an SISI model with vaccination and reinfection

- [Parameters of the SISI model](params.md)
- [Admissible parameters](valid.md)
- [Exit rate of an infected class](exit-rate.md)
- [Total infected level](infected.md)
- [Total population](total-population.md)
- [The vector field of the model](field.md)
- [The region `Ω`](invariant-region.md)
- [Population balance](sum-field.md)
- [Equation for the infected level](field-infected.md)
- [Global existence](exists-is-forward-solution.md)
- [Uniqueness](is-forward-solution-unique.md)
- [Positivity](nonneg-of-is-forward-solution.md)
- [Population bound](total-population-le.md)
- [Boundedness](norm-le-of-is-forward-solution.md)
- [Positive invariance of `Ω`](mem-invariant-region.md)
- [The disease-free equilibrium](dfe.md)
- [The basic reproduction number](reproduction-number.md)
- [New infections at the disease-free state](new-infections.md)
- [Transitions out of the infected classes](transitions.md)
- [Coupling block of the Jacobian](coupling-block.md)
- [Uninfected block of the Jacobian](uninfected-block.md)
- [The Jacobian at the disease-free state](dfe-jacobian.md)
- [The disease-free state is an equilibrium](field-dfe.md)
- [The disease-free state lies in `Ω`](dfe-mem-invariant-region.md)
- [Uniqueness of the disease-free equilibrium](eq-dfe-of-field-eq-zero.md)
- [`R₀` is the spectral radius of `F V⁻¹`](reproduction-number-eq-r0.md)
- [Derivative of the field at the disease-free state](has-fderiv-at-field-dfe.md)
- [Linear threshold](is-hurwitz-dfe-jacobian-iff.md)
- [Local exponential stability below the threshold](dfe-stable.md)
- [Local asymptotic stability below the threshold](dfe-locally-asymptotically-stable.md)
- [Instability above the threshold](dfe-unstable.md)
- [The disease-free state is unstable above the threshold](not-is-lyapunov-stable-dfe.md)
- [Leading coefficient of the endemic quadratic](quad-a.md)
- [Middle coefficient of the endemic quadratic](quad-b.md)
- [Constant coefficient of the endemic quadratic](quad-c.md)
- [The equilibrium with total infected level `I`](endemic-state.md)
- [The endemic infected level](endemic-level.md)
- [Equilibria with infected individuals](eq-endemic-state-of-field-eq-zero.md)
- [Positive roots give equilibria](field-endemic-state.md)
- [The endemic level is a positive root](endemic-level-pos-and-root.md)
- [The quadratic formula for `I⁽¹⁾`](endemic-level-eq-quadratic-formula.md)
- [Existence of an endemic equilibrium](exists-endemic-iff.md)
- [Uniqueness of the endemic equilibrium](endemic-unique.md)
- [Endemic equilibria lie in `Ω`](endemic-mem-invariant-region.md)
- [When every entry is positive](endemic-pos-iff.md)
- [Vanishing entries at the boundary](endemic-eq-zero-of-boundary.md)
- [`R₀` and vaccination](reproduction-number-eq-mul.md)
- [The second form of `ℬ`](quad-b-eq.md)
