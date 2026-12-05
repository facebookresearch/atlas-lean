/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.PlanarCompetitive
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Interval.Set.Pi

/-! Tests for `MathlibExt.Analysis.ODE.PlanarCompetitive`: the decaying field `F z = -z`, whose
off-diagonal partial derivatives vanish, with the solution `t ↦ e^{-t} (1, 1)`, which converges to
the zero of `F`; and its constant solution at the zero, the degenerate periodic orbit. -/

@[expose] public section

open Set Filter
open scoped Topology

namespace MathlibExtTest.Analysis.ODE.PlanarCompetitive

open MathlibExt.Analysis.ODE.PlanarCompetitive

/-- The field `F z = -z` on `ℝ²` is `C¹` and competitive everywhere. -/
private theorem neg_competitive :
    ∀ z ∈ (univ : Set (Fin 2 → ℝ)),
      fderiv ℝ (fun z : Fin 2 → ℝ => -z) z (Pi.single 1 1) 0 ≤ 0 ∧
        fderiv ℝ (fun z : Fin 2 → ℝ => -z) z (Pi.single 0 1) 1 ≤ 0 := by
  intro z _
  have h : fderiv ℝ (fun z : Fin 2 → ℝ => -z) z = -ContinuousLinearMap.id ℝ _ :=
    ((hasFDerivAt_id z).neg).fderiv
  rw [h]
  simp

/-- The solution `t ↦ e^{-t} (1, 1)` of `z' = -z`. -/
private theorem decay_solution :
    ∀ t, 0 ≤ t → HasDerivAt (fun s => Real.exp (-s) • (![1, 1] : Fin 2 → ℝ))
      (-(Real.exp (-t) • (![1, 1] : Fin 2 → ℝ))) t := by
  intro t _
  have h := ((hasDerivAt_neg t).exp).smul_const (![1, 1] : Fin 2 → ℝ)
  convert h using 1
  simp [neg_smul]

-- Bounded orbits converge to a zero: here `e^{-t} (1, 1) → 0`.
example : ∃ p ∈ Icc (0 : Fin 2 → ℝ) (fun _ => 1), -p = 0 ∧
    Tendsto (fun s => Real.exp (-s) • (![1, 1] : Fin 2 → ℝ)) atTop (𝓝 p) :=
  exists_tendsto_of_competitive isOpen_univ contDiff_neg.contDiffOn neg_competitive
    isCompact_Icc (subset_univ _) decay_solution fun t _ => by
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
        simp [(Real.exp_pos (-t)).le, Real.exp_le_one_iff.2 (by linarith : -t ≤ 0)]

-- The degenerate case: the constant solution at the zero `0` is periodic with every period, and
-- the theorem returns that it is constant.
example (T : ℝ) (hT : 0 < T) : ∀ t, 0 ≤ t → (fun _ : ℝ => (0 : Fin 2 → ℝ)) t =
    (fun _ : ℝ => (0 : Fin 2 → ℝ)) 0 :=
  eq_of_periodic_of_competitive (F := fun z : Fin 2 → ℝ => -z) isOpen_univ
    contDiff_neg.contDiffOn neg_competitive
    (fun t _ => by simpa using hasDerivAt_const t (0 : Fin 2 → ℝ)) (fun _ _ => mem_univ _) hT
    fun _ _ => rfl

end MathlibExtTest.Analysis.ODE.PlanarCompetitive
