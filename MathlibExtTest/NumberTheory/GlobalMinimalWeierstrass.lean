/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GlobalMinimalWeierstrass

/-!
# Tests for global minimal Weierstrass models

For the elliptic curve `y² = x³ - x`, construct distinct global minimal equations using
translations with scaling `1` and `-1`, and apply integral uniqueness to both equations.

Source: J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer,
2009, Chapter VIII, §8, Proposition VIII.8.2 and Corollary VIII.8.3, pp. 244–245 (existence),
and Chapter VII, Proposition VII.1.3(b), p. 186 (local uniqueness),
doi:10.1007/978-0-387-09494-6.
-/

namespace MathlibExtTest.NumberTheory.GlobalMinimalWeierstrass

open IsDedekindDomain NumberField WithZero WeierstrassCurve

private def curve : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

private instance : curve.IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  norm_num [curve, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]

private theorem translation_case (u : ℤˣ) :
    let T : VariableChange ℤ := ⟨u, 1, 0, 1⟩
    ∃ (M : WeierstrassCurve ℤ) (C : VariableChange ℚ),
      M.baseChange ℚ = C • curve ∧ M.Δ ≠ 0 ∧
      (∀ v : HeightOneSpectrum (𝓞 ℚ),
        v.valuation ℚ (M.Δ : ℚ) = exp (-(curve.minimalDiscriminantOrd v : ℤ))) ∧
      M ≠ T • M ∧ ∃ D : VariableChange ℤ,
        D • M = T • M ∧ ((D.u : ℤ) = 1 ∨ (D.u : ℤ) = -1) ∧ M.Δ = (T • M).Δ := by
  let T : VariableChange ℤ := ⟨u, 1, 0, 1⟩
  obtain ⟨M, C, hM, h0, hmin⟩ := (MetaMathlibExt.exists_globalMinimalModel_unique curve).1
  have hΔ : (T • M).Δ = M.Δ := by
    rw [variableChange_Δ]
    rcases Int.units_eq_one_or u with hu | hu <;> simp [T, hu]
  have hTC : (T • M).baseChange ℚ = (T.baseChange ℚ * C) • curve := by
    change (T • M).map (algebraMap ℤ ℚ) = _
    rw [← map_variableChange]
    change T.baseChange ℚ • M.baseChange ℚ = _
    rw [hM, mul_smul]
  have htmin : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      v.valuation ℚ ((T • M).Δ : ℚ) = exp (-(curve.minimalDiscriminantOrd v : ℤ)) := by
    intro v
    rw [hΔ]
    exact hmin v
  obtain ⟨D, hD, hu, hd⟩ := (MetaMathlibExt.exists_globalMinimalModel_unique curve).2
    M (T • M) C (T.baseChange ℚ * C) hM hTC hmin htmin
  refine ⟨M, C, hM, h0, hmin, ?_, D, hD, hu, hd⟩
  intro he
  have ha := congrArg WeierstrassCurve.a₂ he
  rw [variableChange_a₂] at ha
  rcases Int.units_eq_one_or u with hu | hu <;> simp [hu] at ha

example :
    let T : VariableChange ℤ := ⟨1, 1, 0, 1⟩
    ∃ (M : WeierstrassCurve ℤ) (C : VariableChange ℚ),
      M.baseChange ℚ = C • curve ∧ M.Δ ≠ 0 ∧
      (∀ v : HeightOneSpectrum (𝓞 ℚ),
        v.valuation ℚ (M.Δ : ℚ) = exp (-(curve.minimalDiscriminantOrd v : ℤ))) ∧
      M ≠ T • M ∧ ∃ D : VariableChange ℤ,
        D • M = T • M ∧ ((D.u : ℤ) = 1 ∨ (D.u : ℤ) = -1) ∧ M.Δ = (T • M).Δ :=
  translation_case 1

example :
    let T : VariableChange ℤ := ⟨-1, 1, 0, 1⟩
    ∃ (M : WeierstrassCurve ℤ) (C : VariableChange ℚ),
      M.baseChange ℚ = C • curve ∧ M.Δ ≠ 0 ∧
      (∀ v : HeightOneSpectrum (𝓞 ℚ),
        v.valuation ℚ (M.Δ : ℚ) = exp (-(curve.minimalDiscriminantOrd v : ℤ))) ∧
      M ≠ T • M ∧ ∃ D : VariableChange ℤ,
        D • M = T • M ∧ ((D.u : ℤ) = 1 ∨ (D.u : ℤ) = -1) ∧ M.Δ = (T • M).Δ :=
  translation_case (-1)

end MathlibExtTest.NumberTheory.GlobalMinimalWeierstrass
