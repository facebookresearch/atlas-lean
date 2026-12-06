/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.SparseWalshApproximation
import CSLibExt.Complexity.BooleanFunctions.KKL.WalshPartialSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Tests for the best m-term Walsh approximation

The landscape on two loci with pure pairwise epistasis, `W(g) = (-1)^{g_1 + g_2}`, has the single
nonzero epistatic coefficient `E_W(1, 1) = 1`.

* Keeping the interactions of order at most `1` (three indices) is not a best three-term
  approximation: its sum of squares is `4`, and it is the flat landscape `0`, while `W` takes the
  values `1` and `-1`.
* Keeping the index `(1, 1)` alone is a best one-term approximation, with sum of squares `0`.
-/

namespace DomainsTest.Biology.PopulationGenetics.SparseWalshApproximation

open Finset StatMech.Probability Domains.Biology.PopulationGenetics.SparseWalshApproximation

/-- The landscape `W(g) = (-1)^{g_1 + g_2}` on two loci. -/
noncomputable def W : (Fin 2 → Bool) → ℝ := khc_walshChar univ

/-- The interactions of order at most `1`. -/
def K₁ : Finset (Fin 2 → Bool) := {h | #{i | h i = true} ≤ 1}

theorem epistaticCoeff_W (h : Fin 2 → Bool) :
    epistaticCoeff W h = if h = (fun _ => true) then 1 else 0 := by
  have key : ∀ h : Fin 2 → Bool,
      ((univ : Finset (Fin 2)) = ({i | h i = true} : Finset (Fin 2))) ↔ h = fun _ => true := by
    decide
  rw [epistaticCoeff, W, khc_fourierCoeff, khc_orthonormal]
  exact if_congr (key h) rfl rfl

theorem compl_K₁ : K₁ᶜ = {fun _ => true} := by decide

-- The order-at-most-`1` truncation is not a best three-term approximation.
example : ¬ ∀ K' : Finset (Fin 2 → Bool), #K' = #K₁ →
    ∑ g, (W g - subsettingApprox W K₁ g) ^ 2 ≤ ∑ g, (W g - subsettingApprox W K' g) ^ 2 := by
  intro hopt
  have h4 := ((best_m_term_walsh_approximation W 0).2.2.2 1).mp hopt
  have := h4 (fun _ => false) (by simp) (fun _ => true) (by simp)
  have hne : (fun _ : Fin 2 => false) ≠ fun _ => true := fun h' =>
    absurd (congrFun h' 0) (by decide)
  simp only [epistaticCoeff_W, hne, ite_true, ite_false, abs_one, abs_zero] at this
  norm_num at this

-- Its sum of squares is `2^2 · E_W(1, 1)^2 = 4`.
example : ∑ g, (W g - subsettingApprox W K₁ g) ^ 2 = 4 := by
  rw [(best_m_term_walsh_approximation W 0).1, compl_K₁, sum_singleton, epistaticCoeff_W]
  norm_num

-- It is the flat landscape `0`, while `W` takes the values `1` and `-1`.
example (g : Fin 2 → Bool) : subsettingApprox W K₁ g = 0 := by
  refine sum_eq_zero fun h hh => ?_
  have hne : h ≠ fun _ => true := fun h' => by
    rw [h'] at hh
    exact absurd hh (by decide)
  simp [epistaticCoeff_W, hne]

example : W ![false, false] = 1 ∧ W ![false, true] = -1 := by
  rw [W, khc_walshChar_eq_neg_one_pow, khc_walshChar_eq_neg_one_pow,
    show #{i ∈ (univ : Finset (Fin 2)) | ![false, false] i = true} = 0 by decide,
    show #{i ∈ (univ : Finset (Fin 2)) | ![false, true] i = true} = 1 by decide]
  norm_num

-- Keeping `(1, 1)` alone is a best one-term approximation, with sum of squares `0`.
example : ∀ K' : Finset (Fin 2 → Bool), #K' = 1 →
    ∑ g, (W g - subsettingApprox W {fun _ => true} g) ^ 2 ≤
      ∑ g, (W g - subsettingApprox W K' g) ^ 2 := by
  refine ((best_m_term_walsh_approximation W 1).2.1 _ rfl).2 fun h hh h' hh' => ?_
  rw [mem_singleton] at hh hh'
  simp [epistaticCoeff_W, hh, hh']

example : ∑ g, (W g - subsettingApprox W {fun _ => true} g) ^ 2 = 0 := by
  rw [(best_m_term_walsh_approximation W 1).1]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun h hh => ?_)
  have hne : h ≠ fun _ => true := fun h' => by simp [h'] at hh
  simp [epistaticCoeff_W, hne]

end DomainsTest.Biology.PopulationGenetics.SparseWalshApproximation
