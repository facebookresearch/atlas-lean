/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **Pairwise independent changes of sliding majority can have exponentially inflated streaks.**
Apply a majority-of-three window to a binary chain with iid raw changes of rate $t$.
The output changes at a central raw change exactly when its two neighboring change
bits agree. Of the interior rates only $1/2$ gives independence of adjacent output
changes. At that rate the overlapping distance-two flags are independent too, and
more distant flags use disjoint bits. But any streak of $m\ge2$ switches forces all
$m+2$ underlying changes, giving probability $2^{-(m+2)}$ instead of $4^{-m}$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.1, p. 43, defines odd-panel majority. The dependence of
change flags in sliding three-site windows is proved here. -/
theorem sliding_majority_change_streak :
    let F := fun (a b c : Bool) => b && (a==c)
    let B := fun t : ℝ => fun b : Bool => if b then t else 1-t
    let one := fun t => ∑ a,∑ b,∑ c,if F a b c then B t a*B t b*B t c else 0
    let pair := fun t => ∑ a,∑ b,∑ c,∑ d,if F a b c && F b c d then B t a*B t b*B t c*B t d else 0
    let far := fun t => ∑ a,∑ b,∑ c,∑ d,∑ e,if F a b c && F c d e then
      B t a*B t b*B t c*B t d*B t e else 0
    (∀ t∈Ioo (0:ℝ) 1,pair t=(one t)^2 ↔ t=1/2) ∧ one (1/2)=1/4 ∧ far (1/2)=(one (1/2))^2 ∧
      ∀ (m : ℕ),2≤m → ∀ t : ℝ,
        let event := fun v : Fin (m+2) → Bool => ∀ i : Fin m,
          F (v ⟨i.val,by omega⟩) (v ⟨i.val+1,by omega⟩) (v ⟨i.val+2,by omega⟩)=true
        (∑ v : Fin (m+2) → Bool,if event v then ∏ j,B t (v j) else 0)=t^(m+2) := by
  intro F B one pair far
  have single t : one t=t*((1-t)^2+t^2) := by simp [one,B,F]; ring
  have both t : pair t=t^4 := by simp [pair,B,F]; ring
  refine ⟨?_,by norm_num [single],by norm_num [far,F,B,single,Fintype.sum_bool],?_⟩
  · intro t ht; rw [both,single]; constructor
    · intro eq
      have sq : t^2=t*((1-t)^2+t^2) :=
        (sq_eq_sq₀ (sq_nonneg _) (mul_nonneg ht.1.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))).mp
          (by nlinarith only [eq])
      have id : t*(1-t)*(1-2*t)=0 := by linear_combination -sq
      have z := (mul_eq_zero.mp id).resolve_left (mul_pos ht.1 (sub_pos.mpr ht.2)).ne'
      linarith only [z]
    · rintro rfl; norm_num
  · intro m hm t event; let v0 : Fin (m+2) → Bool := fun _ => true
    have iff v : event v ↔ v=v0 := by
      constructor
      · intro h; funext j
        have center (i : ℕ) (hi : i<m) : v ⟨i+1,by omega⟩=true := by
          have e := h ⟨i,hi⟩; simp only [F,Bool.and_eq_true] at e; exact e.1
        have ends (i : ℕ) (hi : i<m) : v ⟨i,by omega⟩=v ⟨i+2,by omega⟩ := by
          have e := h ⟨i,hi⟩; simp only [F,Bool.and_eq_true,beq_iff_eq] at e; exact e.2
        by_cases low : j.val=0
        · have e : j=⟨0,by omega⟩ := Fin.ext low
          rw [e]; exact (ends 0 (by omega)).trans (center 1 (by omega))
        by_cases hi : j.val=m+1
        · have e : j=⟨(m-1)+2,by omega⟩ := Fin.ext (show j.val=(m-1)+2 by omega)
          rw [e]; have back := (ends (m-1) (by omega)).symm
          exact back.trans (by convert center (m-2) (by omega) using 1; congr 2; omega)
        · have e : j=⟨(j.val-1)+1,by omega⟩ := Fin.ext (show j.val=(j.val-1)+1 by omega)
          exact (congrArg v e).trans (center (j.val-1) (by omega))
      · rintro rfl; intro i; rfl
    simp_rw [iff]; simp [v0,B]

end MathlibExt.Probability
