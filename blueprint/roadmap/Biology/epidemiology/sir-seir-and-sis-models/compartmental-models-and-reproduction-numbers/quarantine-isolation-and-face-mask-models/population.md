# Population

Non-quarantined susceptibles. -/
  Su : ℝ
  /-- Quarantined susceptibles. -/
  Sq : ℝ
  /-- Non-quarantined exposed individuals. -/
  Eu : ℝ
  /-- Quarantined exposed individuals. -/
  Eq : ℝ
  /-- Symptomatic infectious individuals. -/
  Iu : ℝ
  /-- Asymptomatic or mildly symptomatic infectious individuals. -/
  Ia : ℝ
  /-- Hospitalized or isolated individuals. -/
  Ih : ℝ
  /-- Individuals in intensive care. -/
  Iicu : ℝ
  /-- Recovered individuals. -/
  R : ℝ

/-- The living population `N = S_u + S_q + E_u + E_q + I_u + I_a + I_h + I_icu + R`, the sum of
the nine compartments.
