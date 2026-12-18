/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.DarbouxIntegral
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

open MathlibExt.Analysis.Integration Set

private def unitCell : Partition 0 1 where
  n := 1
  points := ![0, 1]
  ordered := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    exact zero_lt_one
  first := rfl
  last := rfl

-- The one-cell partition sees the two different extrema of the identity, including both endpoints.
example : lowerDarbouxSum id unitCell = 0 ∧ upperDarbouxSum id unitCell = 1 := by
  unfold lowerDarbouxSum upperDarbouxSum
  dsimp only [unitCell]
  constructor <;> erw [Fin.sum_univ_one] <;> norm_num [csInf_Icc, csSup_Icc]

-- The two extremal integrals pin down the signed height of any constant on an increasing interval.
example (c a b : ℝ) (hab : a < b) :
    lowerDarbouxIntegral (fun _ => c) a b = c * (b - a) ∧
    upperDarbouxIntegral (fun _ => c) a b = c * (b - a) ∧
    RiemannIntegrable (fun _ => c) a b ∧ riemannIntegral (fun _ => c) a b = c * (b - a) := by
  obtain ⟨hl, hlu, hu⟩ := lowerDarbouxIntegral_le_upperDarbouxIntegral_of_bounds
    (f := fun _ => c) (m := c) (M := c) hab (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have hL := le_antisymm (hlu.trans hu) hl
  have hU := le_antisymm hu (hl.trans hlu)
  refine ⟨hL, hU, ⟨⟨c, ?_⟩, ⟨c, ?_⟩, hL.trans hU.symm⟩, hU⟩ <;>
    rintro _ ⟨_, _, rfl⟩ <;> exact le_rfl

-- Reversed endpoints give no partitions, not the negative of the increasing integral.
example (f : ℝ → ℝ) (a b : ℝ) (hba : b < a) :
    lowerDarbouxIntegral f a b = 0 ∧ upperDarbouxIntegral f a b = 0 ∧
    riemannIntegral f a b = 0 := by
  let : IsEmpty (Partition a b) := ⟨fun P => (not_le.mpr hba P.a_le_b).elim⟩
  simp [lowerDarbouxIntegral, upperDarbouxIntegral, riemannIntegral, iSup, iInf, Set.range_eq_empty]

-- The same two bounded functions make both inequalities strict, even though their sum
-- is integrable. Specialize to an interval not based at zero.
example : ∃ f g : ℝ → ℝ, ¬ RiemannIntegrable f (-1) 2 ∧ ¬ RiemannIntegrable g (-1) 2 ∧
    RiemannIntegrable (f + g) (-1) 2 ∧
    lowerDarbouxIntegral f (-1) 2 + lowerDarbouxIntegral g (-1) 2 <
      lowerDarbouxIntegral (f + g) (-1) 2 ∧
    upperDarbouxIntegral (f + g) (-1) 2 < upperDarbouxIntegral f (-1) 2 +
      upperDarbouxIntegral g (-1) 2 := by
  obtain ⟨f, g, _, hsum, h⟩ := exists_complementary_darboux_addition_example
  obtain ⟨hf, hg, hF, hG, hL, hU⟩ := h (-1) 2 (by norm_num)
  refine ⟨f, g, fun z => ?_, fun z => ?_, ?_, ?_, ?_⟩
  · have he := z.2.2; rw [hf, hF] at he; norm_num at he
  · have he := z.2.2; rw [hg, hG] at he; norm_num at he
  · have hb : ∀ x ∈ Icc (-1 : ℝ) 2, (f + g) x = 1 := fun x _ => congrFun hsum x
    refine ⟨⟨1, ?_⟩, ⟨1, ?_⟩, hL.trans hU.symm⟩ <;>
      rintro _ ⟨x, hx, rfl⟩ <;> rw [hb x hx]
  · rw [hf, hg, hL]; norm_num
  · rw [hF, hG, hU]; norm_num

-- The universal bounds need no integrability assumption and impose no global bound outside [0,1].
example (f : ℝ → ℝ) (hf : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ 2) :
    upperDarbouxIntegral (f + id) 0 1 ≤
      upperDarbouxIntegral f 0 1 + upperDarbouxIntegral id 0 1 := by
  apply (darbouxIntegral_add_bounds zero_lt_one ?_ ?_ ?_ ?_).2
  · exact ⟨-2, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hf x hx)).1⟩
  · exact ⟨2, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hf x hx)).2⟩
  · exact ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hx.1⟩
  · exact ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact hx.2⟩
