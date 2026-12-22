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
open Set

/-- **Two covariance bands identify a nested-event profile, with a sharp four-site cutoff.**
For events increasing by inclusion, the covariance at $i<j$ is $x_i(1-x_j)$, where
$x$ gives the event probabilities. Compare profiles of $n+4$ interior probabilities;
the second and third levels of the first profile are strictly ordered. Agreement at
separations one and two already identifies every level, without means or diagonal
variances. Three strictly ordered levels can remain ambiguous even with every pair read.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 8.16, p. 211, relates covariance to nonconstant Fourier
coefficients in product probability spaces. Recovery of a strictly increasing nested-event
profile without means or diagonal variances is proved here. -/
theorem nested_covariance_band_inverse (n : ℕ) (x y : ℕ → ℝ)
    (hx : ∀ i < n + 4, x i ∈ Ioo (0 : ℝ) 1) (hy : ∀ i < n + 4, y i ∈ Ioo (0 : ℝ) 1)
    (sep : x 1 < x 2) :
    let C := fun (p : ℕ → ℝ) i j => p i*(1-p j)
    ((∀ i<n+3,C x i (i+1)=C y i (i+1)) ∧ (∀ i<n+2,C x i (i+2)=C y i (i+2)) ↔
      ∀ i<n+4,x i=y i) ∧
      ∃ p q : Fin 3 → ℝ,StrictMono p ∧ StrictMono q ∧ (∀ i,p i∈Ioo (0:ℝ) 1 ∧ q i∈Ioo (0:ℝ) 1) ∧
        p≠q ∧ ∀ i j,i<j → p i*(1-p j)=q i*(1-q j) := by
  intro C
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨one,two⟩
    have f (p : ℕ → ℝ) (h : ∀ i<n+4,p i∈Ioo (0:ℝ) 1) :
        C p 0 2/C p 0 1=(1-p 2)/(1-p 1) ∧ C p 1 3/C p 2 3=p 1/p 2 := by
      dsimp only [C]; constructor
      · field_simp [(h 0 (by omega)).1.ne',(sub_pos.mpr (h 1 (by omega)).2).ne']
      · field_simp [(h 2 (by omega)).1.ne',(sub_pos.mpr (h 3 (by omega)).2).ne']
    obtain ⟨a,b⟩ := f x hx
    rw [two 0 (by omega),one 0 (by omega),(f y hy).1] at a
    rw [two 1 (by omega),one 2 (by omega),(f y hy).2] at b
    field_simp [(sub_pos.mpr (hx 1 (by omega)).2).ne',(sub_pos.mpr (hy 1 (by omega)).2).ne'] at a
    field_simp [(hx 2 (by omega)).1.ne',(hy 2 (by omega)).1.ne'] at b
    have gap : x 2-x 1=y 2-y 1 := by linarith only [a,b]
    have e1 : x 1=y 1 := by
      apply mul_left_cancel₀ (sub_pos.mpr sep).ne'; linear_combination -b+x 1*gap
    have e0 : x 0=y 0 := by
      have z := one 0 (by omega); dsimp only [C] at z; rw [←e1] at z
      exact mul_right_cancel₀ (sub_pos.mpr (hx 1 (by omega)).2).ne' z
    intro i hi; induction i with
    | zero => exact e0
    | succ i ih =>
      have h := one i (by omega); dsimp only [C] at h; rw [←ih (by omega)] at h
      have e := mul_left_cancel₀ (hx i (by omega)).1.ne' h; linarith only [e]
  · intro h; constructor <;> intro i hi <;> dsimp only [C] <;> rw [h i (by omega),h _ (by omega)]
  · let p : Fin 3 → ℝ := ![1/10,2/5,4/5]; let q : Fin 3 → ℝ := ![3/20,3/5,13/15]
    refine ⟨p,q,?_,?_,?_,?_,?_⟩
    · intro i j ij; fin_cases i <;> fin_cases j <;> norm_num [p] at *
    · intro i j ij; fin_cases i <;> fin_cases j <;> norm_num [q] at *
    · intro i; fin_cases i <;> norm_num [p,q,mem_Ioo]
    · intro h; have eq := congrFun h 0; norm_num [p,q] at eq
    · intro i j ij; fin_cases i <;> fin_cases j <;> norm_num [p,q] at *

end MathlibExt.Probability
