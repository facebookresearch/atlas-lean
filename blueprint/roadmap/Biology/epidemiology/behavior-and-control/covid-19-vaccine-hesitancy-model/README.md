# COVID-19 vaccine hesitancy model

A COVID-19 vaccination model in which the vaccination rate depends on an information index that follows the symptomatic prevalence, with an exposed class and asymptomatic and symptomatic infectious classes.

- [Control reproduction number and critical vaccination rate](control-reproduction-number-and-critical-vaccination-rate.md)
- [Threshold dynamics and the unique endemic equilibrium](threshold-dynamics-and-the-unique-endemic-equilibrium.md)

## The model

- [Parameters of the information-dependent vaccination model](params.md)
- [Force of infection](force-of-infection.md)
- [Vector field of the information-dependent vaccination model](field.md)

## The disease-free equilibrium

- [Susceptibles at the disease-free equilibrium](dfe-susceptible.md)
- [Vaccinated individuals at the disease-free equilibrium](dfe-vaccinated.md)
- [Disease-free equilibrium](dfe.md)
- [Effective susceptible pool at the disease-free equilibrium](dfe-susceptible-add-mul-dfe-vaccinated.md)
- [The disease-free state is an equilibrium](field-dfe.md)
- [Uniqueness of the disease-free equilibrium](field-eq-zero-iff-eq-dfe.md)

## The next-generation matrix

- [New-infection rates](new-infections.md)
- [Transfer rates](transfers.md)
- [New-infection Jacobian at the disease-free equilibrium](ngm-f.md)
- [Transfer Jacobian](ngm-v.md)
- [The infected rates split as `ℱ - 𝒱`](infected-field-eq.md)
- [`F` is the Jacobian of `ℱ`](has-fderiv-at-new-infections.md)
- [`V` is the Jacobian of `𝒱`](has-fderiv-at-transfers.md)
- [The infected-block Jacobian is `F - V`](has-fderiv-at-infected-field.md)
- [`F` is entrywise nonnegative](ngm-f-nonneg.md)
- [`V` is a nonsingular M-matrix](ngm-v-is-nonsingular-mmatrix.md)

## Reproduction numbers

- [Basic reproduction number](basic-reproduction-number.md)
- [Control reproduction number](control-reproduction-number.md)
- [Vaccinated fraction at the disease-free equilibrium](vaccinated-fraction.md)
- [Critical vaccination rate](critical-vaccination-rate.md)
- [Positivity of `R₀`](basic-reproduction-number-pos.md)
- [`R_V` is the spectral radius of the next-generation matrix](r0-ngm-f-ngm-v.md)
- [Without vaccination `R_V = R₀`](control-reproduction-number-of-rate-eq-z.md)
- [`R₀` is the spectral radius of the next-generation matrix without vaccination](r0-ngm-f-ngm-v-of-rate-eq-zero.md)
- [Vaccinated fraction in closed form](vaccinated-fraction-eq.md)
- [`R_V` through the vaccinated fraction](control-reproduction-number-eq.md)
- [`R_V` is a leaky-vaccine reproduction number](control-reproduction-number-eq-rv.md)
- [Vaccination does not raise the reproduction number](control-reproduction-number-le.md)
- [An imperfect vaccine strictly lowers the reproduction number](control-reproduction-number-lt.md)
- [Equality case of `R_V ≤ R₀`](control-reproduction-number-eq-iff.md)

## Critical vaccination (Proposition 5)

- [Critical vaccination rate threshold](control-reproduction-number-lt-one-iff.md)
- [No constant vaccination rate suffices when `σ ≥ 1 / R₀`](one-lt-of-inv-basic-reproduction-number.md)
- [Vaccination below the critical rate](one-lt-control-reproduction-number-of-lt.md)
- [Critical vaccinated fraction](control-reproduction-number-lt-one-iff-c.md)

## Linearized threshold of the infected block

- [Linearized threshold, stable side](is-hurwitz-iff.md)
- [Linearized threshold, unstable side](exists-re-pos-iff.md)
