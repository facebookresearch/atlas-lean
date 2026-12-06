# Admissible

Effective contact rate. -/
  β : ℝ
  /-- Fraction of the public wearing masks. -/
  cM : ℝ
  /-- Mask efficacy. -/
  εM : ℝ
  /-- Relative infectiousness of asymptomatic cases. -/
  ηa : ℝ
  /-- Relative infectiousness of hospitalized or isolated cases. -/
  ηh : ℝ
  /-- Efficacy of quarantine, isolation and intensive care in removing individuals from mixing. -/
  θq : ℝ
  /-- Per-contact probability of infection. -/
  p : ℝ
  /-- Fraction of traced contacts infected when quarantined. -/
  q : ℝ
  /-- Fraction of quarantined exposed cases progressing to hospitalization or isolation. -/
  r : ℝ
  /-- Fraction of non-quarantined exposed cases progressing to symptomatic infection. -/
  f1 : ℝ
  /-- Fraction of non-quarantined exposed cases progressing to hospitalization or isolation. -/
  f2 : ℝ
  /-- Residual susceptibility of quarantined susceptibles. -/
  θj : ℝ
  /-- Release rate of quarantined susceptibles. -/
  ψq : ℝ
  /-- Progression rate of non-quarantined exposed cases. -/
  σu : ℝ
  /-- Progression rate of quarantined exposed cases. -/
  σq : ℝ
  /-- Contact-tracing rate moving exposed cases into quarantine. -/
  αu : ℝ
  /-- Hospitalization or isolation rate of symptomatic cases. -/
  φu : ℝ
  /-- Detection rate moving asymptomatic cases into isolation. -/
  σa : ℝ
  /-- Rate of admission from hospitalization to intensive care. -/
  νh : ℝ
  /-- Recovery rate of symptomatic cases. -/
  γu : ℝ
  /-- Recovery rate of hospitalized or isolated cases. -/
  γh : ℝ
  /-- Recovery rate of asymptomatic cases. -/
  γa : ℝ
  /-- Recovery rate of intensive-care cases. -/
  γicu : ℝ
  /-- Disease-induced mortality rate of symptomatic cases. -/
  δu : ℝ
  /-- Disease-induced mortality rate of hospitalized or isolated cases. -/
  δh : ℝ
  /-- Disease-induced mortality rate of asymptomatic cases. -/
  δa : ℝ
  /-- Disease-induced mortality rate of intensive-care cases. -/
  δicu : ℝ

/-- Admissible parameters: `c_M, ε_M, θ_q, p ∈ (0, 1]`; `η_a, η_h ∈ (0, 1)`;
`q, r, f_1, f_2, θ_j ∈ [0, 1]` with `f_1 + f_2 ≤ 1`, so that the three progression fractions
`f_1`, `f_2` and `1 - f_1 - f_2` are nonnegative; and the sixteen rates `β`, `ψ_q`, `σ_u`, `σ_q`,
`α_u`, `φ_u`, `σ_a`, `ν_h`, `γ_u`, `γ_h`, `γ_a`, `γ_icu`, `δ_u`, `δ_h`, `δ_a`, `δ_icu` are
nonnegative.
