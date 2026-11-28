/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.MinimalUnique

/-!
# Tests for the uniqueness of minimal Weierstrass equations
-/

#check @WeierstrassCurve.heightOneSpectrum_eq_maximalIdeal
#check @WeierstrassCurve.mem_range_of_valuation_le_one
#check @WeierstrassCurve.exists_unit_of_valuation_eq_one
#check @WeierstrassCurve.valuation_Δ_aux_eq_of_isMinimal
#check @WeierstrassCurve.valuation_u_eq_one_of_isMinimal
#check @WeierstrassCurve.exists_baseChange_eq_of_isMinimal
#check @WeierstrassCurve.isIntegral_baseChange_smul
#check @WeierstrassCurve.valuation_Δ_aux_baseChange_smul
#check @WeierstrassCurve.isMinimal_baseChange_smul
#check @WeierstrassCurve.isMinimal_smul_iff

/-- The curve `11a3`, `y² + y = x³ - x²`, over `ℚ`. -/
def W11mu : WeierstrassCurve ℚ := ⟨0, -1, 1, 0, 0⟩

/-- The discriminant of `11a3` is `-11`. -/
theorem W11mu_Δ : W11mu.Δ = -11 := by
  simp [W11mu, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

/-- Over `ℤ_(2)`, any minimal equation of `11a3` differs from `11a3` itself, if minimal, by an
integral change of variables. -/
example (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R ℚ]
    [IsFractionRing R ℚ] [W11mu.IsMinimal R] (C : WeierstrassCurve.VariableChange ℚ) :
    (C • W11mu).IsMinimal R ↔ ∃ CR : WeierstrassCurve.VariableChange R, CR.baseChange ℚ = C :=
  WeierstrassCurve.isMinimal_smul_iff (by rw [W11mu_Δ]; norm_num) C
