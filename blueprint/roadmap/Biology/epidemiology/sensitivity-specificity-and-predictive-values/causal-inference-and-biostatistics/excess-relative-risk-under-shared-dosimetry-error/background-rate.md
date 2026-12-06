# Background Rate

Fixed person-year design: follow-up times, three background covariates, two effect
modifiers, and the known second exposure. -/
structure ERRDesign (n : ℕ) where
  time : Fin n → ℝ
  background : Fin 3 → Fin n → ℝ
  modifier : Fin 2 → Fin n → ℝ
  knownDose : Fin n → ℝ

/-- Background hazard $e^{a_0 + a_1 C_{1,i} + a_2 C_{2,i} + a_3 C_{3,i}}$ of person-year $i$, with
the parameter order $\theta = (a_0, a_1, a_2, a_3, b_1, a_4, a_5, b_2)$.
