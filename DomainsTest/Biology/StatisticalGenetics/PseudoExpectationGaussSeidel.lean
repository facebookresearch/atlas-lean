/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.PseudoExpectationGaussSeidel
import Mathlib.Algebra.Order.Star.Real

/-! # Tests for residual-maintaining Gauss–Seidel sweeps -/

open Matrix Filter Set

open scoped Topology

namespace WantedExt.Biology.PseudoExpectationGaussSeidelWanted.Tests

private def ones : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1

private def start : State 2 2 := ⟨0, fun _ => 0, fun _ => 3⟩

-- Identical marker columns make the visit order visible. The first marker absorbs two
-- units, the second two thirds, and the unpenalized intercept absorbs the remainder.
example : let t := sweep ones 1 (Equiv.refl _) start
    t.effects 0 = 2 ∧ t.effects 1 = 2 / 3 ∧ t.intercept = 1 / 3 ∧ t.residual = 0 := by
  norm_num [sweep, show List.finRange 2 = [0, 1] by decide, markerStep, interceptStep,
    ones, start, Fin.sum_univ_two, Function.update, funext_iff]

example : let t := sweep ones 1 (Equiv.swap 0 1) start
    t.effects 0 = 2 / 3 ∧ t.effects 1 = 2 := by
  norm_num [sweep, show List.finRange 2 = [0, 1] by decide, markerStep, interceptStep,
    ones, start, Fin.sum_univ_two, Function.update]

-- With no markers, one sweep sets the intercept to the sample mean.
example (y : Fin 2 → ℝ) :
    (sweep (0 : Matrix (Fin 2) (Fin 0) ℝ) 1 (Equiv.refl _) ⟨0, 0, y⟩).intercept =
      (y 0 + y 1) / 2 := by
  simp [sweep, interceptStep, Fin.sum_univ_two]

-- Both orders above, and any sequence alternating between them, share the same limit.
example : ∃ θ, ∀ orders : ℕ → Equiv.Perm (Fin 2),
    Tendsto (fun k => let t := iterates ones 1 orders start k; (t.intercept, t.effects))
      atTop (𝓝 θ) := by
  obtain ⟨θ, _, _, h⟩ := (gaussSeidel_specification (by decide) ones (fun _ => 3) 1 1
    zero_lt_one zero_lt_one).2.2.2.2.2.1
  refine ⟨θ, fun orders => ?_⟩
  have hr : start.residual = residual ones (fun _ => 3) (start.intercept, start.effects) := by
    funext i
    simp [start, residual, MathlibExt.Probability.Statistics.ElasticNet.linearScore]
  simpa only [div_one] using (h orders start hr).2.2

-- Absorb the intercept from a marker whose entries are 1 and 0, not a centered column.
-- The sweep fits slope 3/2 and intercept 5/4. Re-estimation uses that updated state.
example : let X : Matrix (Fin 2) (Fin 1) ℝ := fun _ _ => 1
    let Z : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => if i = 0 then 1 else 0
    let y : Fin 2 → ℝ := fun i => if i = 0 then 3 else 1
    (pseudoSweep X Z y 1 1 (Equiv.refl _) ⟨0, 0, y⟩).2 = (3, 1 / 2) := by
  intro X Z y
  have hc := (gaussSeidel_specification (by decide) Z y 1 1 zero_lt_one zero_lt_one).2.2.2.2.2.2.2.1
  unfold pseudoSweep pseudoVariances
  rw [hc.1, hc.2]
  simp only [mulVec, dotProduct, Matrix.transpose_apply]
  norm_num [Z, y, sweep, show List.finRange 1 = [0] by decide, markerStep, interceptStep,
    Fin.sum_univ_two]

-- No observation selects the second environment. Its old effect disappears, whereas the
-- first effect contributes to the right-hand side before its update.
example : let Z : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 1
    let env : Fin 1 → Fin 2 := fun _ => 0
    let W := environmentDesign Z env 0
    let b : Fin 2 → ℝ := fun k => if k = 0 then 3 else 7
    let x := blockMarkerStep W 1 1 (fun _ => 1) b
    x 0 = 2 ∧ x 1 = 0 := by
  intro Z env W b x
  have h := (gaussSeidel_specification (by decide) Z 0 1 1 zero_lt_one zero_lt_one).2.2.2.2.2.2.2.2
    2 env 0 1 1 Matrix.PosDef.one Matrix.PosDef.one (fun _ => 1) b
  have hnormal : (Wᵀ * W + 1) *ᵥ x = Wᵀ *ᵥ (fun _ => 1) + (Wᵀ * W) *ᵥ b := by
    simpa only [inv_one, Matrix.mul_one] using h.1
  rw [add_mulVec, one_mulVec] at hnormal
  simp only [← mulVec_mulVec] at hnormal
  have row (k) := congrFun hnormal k
  simp only [Pi.add_apply, mulVec, dotProduct,
    Matrix.transpose_apply] at row
  constructor
  · have h₀ : x 0 + x 0 = 1 + 3 := by
      simpa [W, environmentDesign, env, Z, b, Fin.sum_univ_two] using row 0
    linarith
  · simpa [W, environmentDesign, env, Z, Fin.sum_univ_two] using row 1

end WantedExt.Biology.PseudoExpectationGaussSeidelWanted.Tests
