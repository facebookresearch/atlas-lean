/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MultipleTesting.ProductBH
import Mathlib.Tactic.FinCases

/-! # Inclusive and strict BH reporting on small pooled families -/

public section

open MathlibExt.Probability.Statistics.MultipleTesting

namespace MathlibExtTest.Probability.Statistics.MultipleTesting

private noncomputable def quarter : Set.Icc (0 : ℝ) 1 := ⟨1 / 4, by constructor <;> norm_num⟩

-- Constant p-values equal to the level: inclusive BH selects the entire family. Strict
-- reporting selects nothing, even though each nominal p-value is on the boundary.
private theorem constantIndex {n : ℕ} (level : Set.Icc (0 : ℝ) 1) (hn : 0 < n) :
    bhIndex (m := n) level (fun _ => (level : ℝ)) = n := by
  apply le_antisymm (bhIndex_le _ _)
  apply le_bhIndex le_rfl
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [numBelow, hn']

example (i : Fin 2 × Fin 2) : i ∈ productBHRejections quarter (fun _ => quarter) := by
  rw [mem_productBHRejections]
  change (quarter : ℝ) ≤ quarter.val * (bhIndex (m := 4) quarter (fun _ => quarter.val) : ℝ) / 4
  rw [constantIndex quarter (by decide)]
  norm_num

example (i : Fin 2 × Fin 2) : i ∉ strictProductBHRejections quarter (fun _ => quarter) := by
  classical
  intro hi
  obtain ⟨t, ht, htmem⟩ := (Finset.mem_filter.mp hi).2
  have h := (mem_productBHRejections t (fun _ : Fin 2 × Fin 2 => quarter) i).mp htmem
  have hk : (bhIndex (m := 4) t (fun _ => (quarter : ℝ)) : ℝ) ≤ 4 := by
    exact_mod_cast bhIndex_le (m := 4) t (fun _ => (quarter : ℝ))
  have hmul := mul_le_mul_of_nonneg_left hk t.2.1
  change (t : ℝ) < quarter at ht
  change (quarter : ℝ) ≤ t.val * _ / (4 : ℝ) at h
  linarith

-- The first feature alone is significant at 1/4. Pooling it with a second feature with
-- p-value one gives no rejections: 1/4 exceeds the first of the two critical values, 1/8.
private noncomputable def mixedP (i : Fin 2 × Fin 1) : Set.Icc (0 : ℝ) 1 :=
  if i.1 = 0 then quarter else ⟨1, by constructor <;> norm_num⟩

example : ((0, 0) : Fin 1 × Fin 1) ∈ productBHRejections quarter (fun _ => quarter) := by
  rw [mem_productBHRejections]
  change quarter.val ≤ quarter.val * (bhIndex (m := 1) quarter (fun _ => quarter.val) : ℝ) /
    ↑(1 * 1 : ℕ)
  rw [constantIndex quarter (by decide)]
  simp

private theorem mixedIndex : bhIndex (m := 2) quarter
    (fun j => (mixedP (finProdFinEquiv.symm j) : ℝ)) = 0 := by
  let p : Fin 2 → ℝ := fun j => (mixedP (finProdFinEquiv.symm j) : ℝ)
  have p0 : p 0 = 1 / 4 := rfl
  have p1 : p 1 = 1 := rfl
  let bound (k : ℕ) := quarter.val * k / ↑(2 : ℕ)
  have h1 : numBelow p (bound 1) = 0 := by
    have e : Finset.univ.filter (fun j => p j ≤ bound 1) = ∅ := by
      ext j; fin_cases j <;> norm_num [p0, p1, bound, quarter]
    exact congrArg Finset.card e
  have h2 : numBelow p (bound 2) = 1 := by
    have e : Finset.univ.filter (fun j => p j ≤ bound 2) = {0} := by
      ext j; fin_cases j <;> norm_num [p0, p1, bound, quarter]
    simp only [numBelow, e, Finset.card_singleton]
  change bhIndex quarter p = 0
  have h := bhIndex_le_numBelow quarter p
  have hk := bhIndex_le quarter p
  rcases (by omega : bhIndex quarter p = 0 ∨ bhIndex quarter p = 1 ∨ bhIndex quarter p = 2)
      with h0 | h0 | h0
  · exact h0
  · rw [h0, h1] at h; omega
  · rw [h0, h2] at h; omega

example : ((0, 0) : Fin 2 × Fin 1) ∉ productBHRejections quarter mixedP := by
  rw [mem_productBHRejections]
  change ¬ (quarter : ℝ) ≤ quarter.val * (bhIndex (m := 2) quarter _ : ℝ) / 2
  rw [mixedIndex]
  norm_num [quarter]

-- Strict reporting is nonempty below the boundary: 1/8 itself witnesses a smaller level.
private noncomputable def eighth : Set.Icc (0 : ℝ) 1 := ⟨1 / 8, by constructor <;> norm_num⟩

/-- The existential strict rejection rule can retain a pair, not just exclude boundary ties. -/
theorem strictProductBH_singleton_below (i : Fin 1 × Fin 1) :
    i ∈ strictProductBHRejections ⟨1 / 4, by constructor <;> norm_num⟩
      (fun _ => ⟨1 / 8, by constructor <;> norm_num⟩) := by
  change i ∈ strictProductBHRejections quarter (fun _ => eighth)
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, eighth, by change (1 : ℝ) / 8 < 1 / 4; norm_num, ?_⟩
  rw [mem_productBHRejections]
  change eighth.val ≤ eighth.val * (bhIndex (m := 1) eighth (fun _ => eighth.val) : ℝ) /
    ↑(1 * 1 : ℕ)
  rw [constantIndex eighth (by decide)]
  simp

example : strictProductBHRejections (p := 0) (q := 2) quarter (fun _ => eighth) = ∅ := by
  ext i; exact i.1.elim0

end MathlibExtTest.Probability.Statistics.MultipleTesting
