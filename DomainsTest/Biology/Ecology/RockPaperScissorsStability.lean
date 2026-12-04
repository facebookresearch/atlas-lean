/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.RockPaperScissorsStability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Checks for Zeeman's equivalences in rock–paper–scissors

* Losses `a = (1, 1, 1)` with wins `b = (2, 2, 2)`, `(1, 1, 1)` and `(1/2, 1/2, 1/2)`: `det A` is
  `7`, `0` and `-7/8`, the interior rest point is the barycenter, and `zᵀ A z` is `1/3`, `0` and
  `-1/6`. By `zeeman_tfae` the barycenter is globally and asymptotically stable in the first game,
  and neither in the other two.
* `a = (1, 1, 1)` and `b = (10, 1, 1)`: `det A = 9`, `z = (1/12, 1/3, 7/12)` and `zᵀ A z = 1/4`, so
  `z` is globally stable, although `zᵀ A x - xᵀ A x`, the rate of the power product `∏ xᵢ ^ zᵢ`, is
  `1/64` at `x = (1/8, 7/24, 7/12)` and `-1/64` at `x = (1/8, 3/8, 1/2)`.
* `a = (1, 2, 3)` and `b = (1, 1, 1)`: `det A = -5` and `z = (1/2, 1/4, 1/4)`; the Lyapunov weights
  are `u = (9, 7, 4)`, with `bᵢ uᵢ - aᵢ₊₁ uᵢ₊₁ = -5`, and `T(z) = (56/155, 36/155, 63/155)`; the
  Lyapunov function vanishes at `z` and is positive at the barycenter, and a solution starting at
  the barycenter does not converge to `z`.
-/

open Matrix Filter Topology
open Domains.Biology.Ecology.RockPaperScissors
open WantedExt.Biology.Ecology.RockPaperScissorsWanted
open MathlibExt.Biology.Dynamics

namespace DomainsTest.Biology.Ecology.RockPaperScissorsStability

private lemma barycenter_interior : InInterior ![1 / 3, 1 / 3, 1 / 3] := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_three]

private lemma ones_pos : ∀ i, (0 : ℝ) < ![1, 1, 1] i := fun i => by fin_cases i <;> norm_num

/-! ### `det A = 7 > 0`: every payoff at the barycenter is `1/3` -/

private lemma rest_two :
    Replicator.IsRestPoint (fun y => rpsMatrix ![1, 1, 1] ![2, 2, 2] *ᵥ y)
      ![1 / 3, 1 / 3, 1 / 3] := by
  intro i
  fin_cases i <;>
    norm_num [Replicator.meanFitness, rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three]

example : (rpsMatrix ![1, 1, 1] ![2, 2, 2]).det = 7 := by
  rw [det_rpsMatrix]
  norm_num

example : ![1 / 3, 1 / 3, 1 / 3] ⬝ᵥ (rpsMatrix ![1, 1, 1] ![2, 2, 2] *ᵥ ![1 / 3, 1 / 3, 1 / 3]) =
    1 / 3 := by
  norm_num [rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three]

example : IsGloballyStable (rpsMatrix ![1, 1, 1] ![2, 2, 2]) ![1 / 3, 1 / 3, 1 / 3] ∧
    WantedExt.Biology.Ecology.BoundaryESSStabilityWanted.IsAsymptoticallyStable
      (rpsMatrix ![1, 1, 1] ![2, 2, 2]) ![1 / 3, 1 / 3, 1 / 3] := by
  have h := zeeman_tfae ![1, 1, 1] ![2, 2, 2] ones_pos (fun i => by fin_cases i <;> norm_num) _
    barycenter_interior rest_two
  have hdet : 0 < (rpsMatrix ![1, 1, 1] ![2, 2, 2]).det := by
    rw [det_rpsMatrix]
    norm_num
  exact ⟨h.2.1.2 hdet, h.1.2 (h.2.1.2 hdet)⟩

/-! ### `det A = 0`: every payoff at the barycenter is `0` -/

private lemma rest_one :
    Replicator.IsRestPoint (fun y => rpsMatrix ![1, 1, 1] ![1, 1, 1] *ᵥ y)
      ![1 / 3, 1 / 3, 1 / 3] := by
  intro i
  fin_cases i <;>
    norm_num [Replicator.meanFitness, rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three]

example : (rpsMatrix ![1, 1, 1] ![1, 1, 1]).det = 0 := by
  rw [det_rpsMatrix]
  norm_num

example : ![1 / 3, 1 / 3, 1 / 3] ⬝ᵥ (rpsMatrix ![1, 1, 1] ![1, 1, 1] *ᵥ ![1 / 3, 1 / 3, 1 / 3]) =
    0 := by
  norm_num [rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three]

example : ¬ IsGloballyStable (rpsMatrix ![1, 1, 1] ![1, 1, 1]) ![1 / 3, 1 / 3, 1 / 3] ∧
    ¬ WantedExt.Biology.Ecology.BoundaryESSStabilityWanted.IsAsymptoticallyStable
      (rpsMatrix ![1, 1, 1] ![1, 1, 1]) ![1 / 3, 1 / 3, 1 / 3] := by
  have h := zeeman_tfae ![1, 1, 1] ![1, 1, 1] ones_pos ones_pos _ barycenter_interior rest_one
  have hdet : (rpsMatrix ![1, 1, 1] ![1, 1, 1]).det = 0 := by
    rw [det_rpsMatrix]
    norm_num
  exact ⟨fun hg => (h.2.1.1 hg).ne' hdet, fun has => (h.2.1.1 (h.1.1 has)).ne' hdet⟩

/-! ### `det A = -7/8 < 0`: every payoff at the barycenter is `-1/6` -/

private lemma rest_half :
    Replicator.IsRestPoint (fun y => rpsMatrix ![1, 1, 1] ![1 / 2, 1 / 2, 1 / 2] *ᵥ y)
      ![1 / 3, 1 / 3, 1 / 3] := by
  intro i
  fin_cases i <;>
    norm_num [Replicator.meanFitness, rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three]

example : (rpsMatrix ![1, 1, 1] ![1 / 2, 1 / 2, 1 / 2]).det = -7 / 8 := by
  rw [det_rpsMatrix]
  norm_num

example : ![1 / 3, 1 / 3, 1 / 3] ⬝ᵥ
    (rpsMatrix ![1, 1, 1] ![1 / 2, 1 / 2, 1 / 2] *ᵥ ![1 / 3, 1 / 3, 1 / 3]) = -1 / 6 := by
  norm_num [rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three]

example : ¬ IsGloballyStable (rpsMatrix ![1, 1, 1] ![1 / 2, 1 / 2, 1 / 2]) ![1 / 3, 1 / 3, 1 / 3] ∧
    ¬ WantedExt.Biology.Ecology.BoundaryESSStabilityWanted.IsAsymptoticallyStable
      (rpsMatrix ![1, 1, 1] ![1 / 2, 1 / 2, 1 / 2]) ![1 / 3, 1 / 3, 1 / 3] := by
  have h := zeeman_tfae ![1, 1, 1] ![1 / 2, 1 / 2, 1 / 2] ones_pos
    (fun i => by fin_cases i <;> norm_num) _ barycenter_interior rest_half
  have hdet : (rpsMatrix ![1, 1, 1] ![1 / 2, 1 / 2, 1 / 2]).det < 0 := by
    rw [det_rpsMatrix]
    norm_num
  exact ⟨fun hg => (h.2.1.1 hg).not_gt hdet, fun has => (h.2.1.1 (h.1.1 has)).not_gt hdet⟩

/-! ### `det A = 9 > 0` with unequal wins: every payoff at `(1/12, 1/3, 7/12)` is `1/4` -/

private lemma interior_ten : InInterior ![1 / 12, 1 / 3, 7 / 12] := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_three]

private lemma rest_ten :
    Replicator.IsRestPoint (fun y => rpsMatrix ![1, 1, 1] ![10, 1, 1] *ᵥ y)
      ![1 / 12, 1 / 3, 7 / 12] := by
  intro i
  fin_cases i <;>
    norm_num [Replicator.meanFitness, rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three]

example : (rpsMatrix ![1, 1, 1] ![10, 1, 1]).det = 9 ∧
    ![1 / 12, 1 / 3, 7 / 12] ⬝ᵥ (rpsMatrix ![1, 1, 1] ![10, 1, 1] *ᵥ ![1 / 12, 1 / 3, 7 / 12]) =
      1 / 4 := by
  rw [det_rpsMatrix]
  norm_num [rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three]

example : IsGloballyStable (rpsMatrix ![1, 1, 1] ![10, 1, 1]) ![1 / 12, 1 / 3, 7 / 12] := by
  have h := zeeman_tfae ![1, 1, 1] ![10, 1, 1] ones_pos (fun i => by fin_cases i <;> norm_num) _
    interior_ten rest_ten
  exact h.2.1.2 (by rw [det_rpsMatrix]; norm_num)

-- The rate `zᵀ A x - xᵀ A x` of the power product `∏ xᵢ ^ zᵢ` takes both signs near `z`.
example : ![1 / 12, 1 / 3, 7 / 12] ⬝ᵥ
        (rpsMatrix ![1, 1, 1] ![10, 1, 1] *ᵥ ![1 / 8, 7 / 24, 7 / 12]) -
      ![1 / 8, 7 / 24, 7 / 12] ⬝ᵥ
        (rpsMatrix ![1, 1, 1] ![10, 1, 1] *ᵥ ![1 / 8, 7 / 24, 7 / 12]) = 1 / 64 ∧
    ![1 / 12, 1 / 3, 7 / 12] ⬝ᵥ (rpsMatrix ![1, 1, 1] ![10, 1, 1] *ᵥ ![1 / 8, 3 / 8, 1 / 2]) -
      ![1 / 8, 3 / 8, 1 / 2] ⬝ᵥ (rpsMatrix ![1, 1, 1] ![10, 1, 1] *ᵥ ![1 / 8, 3 / 8, 1 / 2]) =
      -1 / 64 := by
  norm_num [rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three]

/-! ### `det A = -5 < 0`: every payoff at `(1/2, 1/4, 1/4)` is `-1/4` -/

private lemma interior_quarter : InInterior ![1 / 2, 1 / 4, 1 / 4] := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_three]

private lemma rest_quarter :
    Replicator.IsRestPoint (fun y => rpsMatrix ![1, 2, 3] ![1, 1, 1] *ᵥ y)
      ![1 / 2, 1 / 4, 1 / 4] := by
  intro i
  fin_cases i <;>
    norm_num [Replicator.meanFitness, rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three]

private lemma pos_123 : ∀ i, (0 : ℝ) < ![1, 2, 3] i := fun i => by fin_cases i <;> norm_num

example : (rpsMatrix ![1, 2, 3] ![1, 1, 1]).det = -5 := by
  rw [det_rpsMatrix]
  norm_num

example : lyapunovWeight ![1, 2, 3] ![1, 1, 1] = ![9, 7, 4] := by
  ext i
  fin_cases i <;> norm_num [lyapunovWeight]

-- `bᵢ uᵢ - aᵢ₊₁ uᵢ₊₁ = det A` for `i = 1, 2, 3`: `9 - 14 = 7 - 12 = 4 - 9 = -5`.
example : ![(1 : ℝ), 1, 1] 0 * lyapunovWeight ![1, 2, 3] ![1, 1, 1] 0 -
      ![(1 : ℝ), 2, 3] 1 * lyapunovWeight ![1, 2, 3] ![1, 1, 1] 1 =
        (rpsMatrix ![1, 2, 3] ![1, 1, 1]).det ∧
    ![(1 : ℝ), 1, 1] 1 * lyapunovWeight ![1, 2, 3] ![1, 1, 1] 1 -
      ![(1 : ℝ), 2, 3] 2 * lyapunovWeight ![1, 2, 3] ![1, 1, 1] 2 =
        (rpsMatrix ![1, 2, 3] ![1, 1, 1]).det ∧
    ![(1 : ℝ), 1, 1] 2 * lyapunovWeight ![1, 2, 3] ![1, 1, 1] 2 -
      ![(1 : ℝ), 2, 3] 0 * lyapunovWeight ![1, 2, 3] ![1, 1, 1] 0 =
        (rpsMatrix ![1, 2, 3] ![1, 1, 1]).det := by
  rw [det_rpsMatrix]
  norm_num [lyapunovWeight]

example : lyapunovPoint ![1, 2, 3] ![1, 1, 1] ![1 / 2, 1 / 4, 1 / 4] =
    ![56 / 155, 36 / 155, 63 / 155] := by
  ext i
  fin_cases i <;> norm_num [lyapunovPoint, lyapunovWeight, Fin.sum_univ_three]

example : lyapunovFunction ![1, 2, 3] ![1, 1, 1] ![1 / 2, 1 / 4, 1 / 4] = 0 := by
  rw [eq_restWeight_div_of_isRestPoint pos_123 ones_pos interior_quarter rest_quarter]
  exact lyapunovFunction_restWeight_div pos_123 ones_pos

private lemma barycenter_ne :
    (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) ≠ ![1 / 2, 1 / 4, 1 / 4] := by
  intro h
  have h0 := congrFun h 0
  norm_num at h0

example : 0 < lyapunovFunction ![1, 2, 3] ![1, 1, 1] ![1 / 3, 1 / 3, 1 / 3] := by
  refine lyapunovFunction_pos pos_123 ones_pos barycenter_interior.1 barycenter_interior.2 ?_
  rw [← eq_restWeight_div_of_isRestPoint pos_123 ones_pos interior_quarter rest_quarter]
  exact barycenter_ne

-- A solution starting at the barycenter exists, and it does not converge to `z`.
example : ∃ x : ℝ → Fin 3 → ℝ, x 0 = ![1 / 3, 1 / 3, 1 / 3] ∧
    Replicator.IsSolution (fun y => rpsMatrix ![1, 2, 3] ![1, 1, 1] *ᵥ y) x ∧
    ¬ Tendsto x atTop (𝓝 ![1 / 2, 1 / 4, 1 / 4]) := by
  obtain ⟨x, hx0, hx⟩ := Replicator.exists_isSolution_mulVec (rpsMatrix ![1, 2, 3] ![1, 1, 1])
    (x₀ := ![1 / 3, 1 / 3, 1 / 3]) ⟨fun i => (barycenter_interior.1 i).le, barycenter_interior.2⟩
  refine ⟨x, hx0, hx, not_tendsto_of_det_nonpos pos_123 ones_pos ?_ interior_quarter rest_quarter
    hx (hx0 ▸ barycenter_interior) (hx0 ▸ barycenter_ne)⟩
  rw [det_rpsMatrix]
  norm_num

end DomainsTest.Biology.Ecology.RockPaperScissorsStability
