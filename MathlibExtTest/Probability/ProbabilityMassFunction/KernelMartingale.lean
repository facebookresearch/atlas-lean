/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ProbabilityMassFunction.KernelMartingale

open MathlibExt.Probability.KernelMartingale MathlibExt.Probability.AbsorptionLaw

namespace MathlibExtTest.Probability.ProbabilityMassFunction.KernelMartingale

-- Chebyshev's inequality for a function vanishing at the point mass.
example {a : ℝ} (ha : 0 < a) :
    ((PMF.pure true).toOuterMeasure {s : Bool | a ≤ |(0 : Bool → ℝ) s|}).toReal ≤
      (PMF.pure true).expect (fun s => (0 : Bool → ℝ) s ^ 2) / a ^ 2 :=
  toOuterMeasure_le_expect_sq _ _ ha

/-! ### A chain where both bounds are attained -/

-- The chain on `{0, 1, 2}` that stays at `0` and at `2`, and jumps from `1` to `0` or to `2`
-- with probability `1 / 2` each.
private noncomputable def K3 (s : Fin 3) : PMF (Fin 3) :=
  if s = 1 then
    PMF.ofFintype (fun s' => if s' = 1 then 0 else 2⁻¹) (by
      simp [Fin.sum_univ_three, ENNReal.inv_two_add_inv_two])
  else PMF.pure s

-- The state as a real number: a martingale function of `K3`.
private def M (s : Fin 3) : ℝ := (s : ℕ)

-- The one-step variance bound and the potential: `1` at the state `1`, `0` elsewhere.
private def Ψ (s : Fin 3) : ℝ := if s = 1 then 1 else 0

private theorem expect_K3_one (f : Fin 3 → ℝ) : (K3 1).expect f = (f 0 + f 2) / 2 := by
  rw [PMF.expect_eq_sum, Fin.sum_univ_three]
  simp [K3]
  ring

private theorem expect_K3_of_ne {s : Fin 3} (hs : s ≠ 1) (f : Fin 3 → ℝ) :
    (K3 s).expect f = f s := by
  simp [K3, hs, PMF.expect_pure]

private theorem iterLaw_K3_one : iterLaw K3 1 1 = K3 1 := by
  simp [iterLaw, PMF.bind_pure]

-- The deviation bound applies to `K3`, `M` and `c = Ψ` from the state `1`, for every number of
-- steps.
example (k : ℕ) :
    (iterLaw K3 k 1).expect (fun s => (M s - M 1) ^ 2) + (iterLaw K3 k 1).expect Ψ ≤ Ψ 1 := by
  refine expect_sq_sub_add_le K3 (fun _ => True) (fun _ _ _ _ => trivial) M Ψ Ψ ?_ ?_ ?_ 1
    trivial k
  · intro s _
    rcases (by decide : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2) s with rfl | rfl | rfl
    · exact expect_K3_of_ne (by decide) M
    · rw [expect_K3_one]; norm_num [M]
    · exact expect_K3_of_ne (by decide) M
  · intro s _
    rcases (by decide : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2) s with rfl | rfl | rfl
    · rw [expect_K3_of_ne (by decide)]; norm_num [Ψ]
    · rw [expect_K3_one]; norm_num [M, Ψ]
    · rw [expect_K3_of_ne (by decide)]; norm_num [Ψ]
  · intro s _
    rcases (by decide : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2) s with rfl | rfl | rfl
    · rw [expect_K3_of_ne (by decide)]; norm_num [Ψ]
    · rw [expect_K3_one]; norm_num [Ψ]
    · rw [expect_K3_of_ne (by decide)]; norm_num [Ψ]

-- After one step from `1` the bound is attained: `E[(M - M 1)²] + E[Ψ] = 1 + 0 = Ψ 1`.
example :
    (iterLaw K3 1 1).expect (fun s => (M s - M 1) ^ 2) + (iterLaw K3 1 1).expect Ψ = Ψ 1 := by
  rw [iterLaw_K3_one, expect_K3_one, expect_K3_one]
  norm_num [M, Ψ]

-- Chebyshev's inequality with `a = 1` is attained after one step from `1`: both sides are `1`.
example :
    ((K3 1).toOuterMeasure {s | 1 ≤ |M s - M 1|}).toReal = 1 ∧
      (K3 1).expect (fun s => (M s - M 1) ^ 2) / 1 ^ 2 = 1 ∧
      ((K3 1).toOuterMeasure {s | 1 ≤ |M s - M 1|}).toReal ≤
        (K3 1).expect (fun s => (M s - M 1) ^ 2) / 1 ^ 2 := by
  refine ⟨?_, ?_, toOuterMeasure_le_expect_sq _ _ one_pos⟩
  · rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr, ENNReal.toReal_one]
    intro s hs
    rcases (by decide : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2) s with rfl | rfl | rfl
    · norm_num [M]
    · simp [K3] at hs
    · norm_num [M]
  · rw [expect_K3_one]; norm_num [M]

end MathlibExtTest.Probability.ProbabilityMassFunction.KernelMartingale
