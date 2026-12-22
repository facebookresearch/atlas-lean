/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import MathlibExt.Probability.FiniteConditioning
import Mathlib.Tactic

/-!
# Collision gain from a finer shared label

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.7 and Lemma 6.8, pp. 171–172; §6.4, Problem 6.1(2), p. 203. Vadhan defines
collision probability and asks a conditional min-entropy question. The two-copy experiment and
exact posterior refinement gain here concern collision probability, not a logarithmic conditional
entropy.
-/

@[expose] public section
namespace MathlibExt.Probability.PosteriorCollisionRefinementGain
open Finset MathlibExt.Probability.FiniteConditioning
variable {Y B A : Type*} [Fintype Y] [Fintype B] [Fintype A] [DecidableEq B]

/-- **Exact gain and equality criterion for sharing finer information.** For finite
observations, coarse labels and outcomes, suppose two draws are independent conditional on
the public observation and both use its posterior. Replacing the coarse observation by the
fine one increases their agreement probability by the weighted squared Euclidean distances
between the fine posterior rows and the pooled rows (the cell means `cellMean` of the fine rows
over each coarse cell, with cell masses `cellMass`). There is equality iff the rows already agree
on every positive-mass fine observation. Probability language assumes normalized weights
and posterior rows; the algebra only requires nonnegative weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.7 and Lemma 6.8, pp. 171–172; §6.4, Problem 6.1(2), p. 203. Definition 6.7
uses the collision probability of a single law. This comparison uses differently shared
observations, not independent unconditional copies. -/
theorem gain (f : Y → B) (w : Y → ℝ) (p : Y → A → ℝ) (hw : ∀ y, 0 ≤ w y) :
    let F := ∑ y,w y*(∑ a,(p y a)^2)
    let C := ∑ b,cellMass w f b*(∑ a,(cellMean w f (fun z ↦ p z a) b)^2)
    F-C=(∑ y,w y*∑ a,(p y a-cellMean w f (fun z ↦ p z a) (f y))^2) ∧ C ≤ F ∧
      (F=C ↔ ∀ y,0<w y → ∀ a,p y a=cellMean w f (fun z ↦ p z a) (f y)) := by
  intro F C
  have weighted b a : (∑ y with f y=b,w y*p y a)=cellMass w f b*cellMean w f (fun z ↦ p z a) b :=
    (cellMass_mul_cellMean hw f (fun z ↦ p z a) b).symm
  have one b a : (∑ y with f y=b,w y*(p y a-cellMean w f (fun z ↦ p z a) b)^2)=
      (∑ y with f y=b,w y*(p y a)^2)-cellMass w f b*(cellMean w f (fun z ↦ p z a) b)^2 := by
    have id y : w y*(p y a-cellMean w f (fun z ↦ p z a) b)^2=w y*(p y a)^2-
        (w y*p y a)*(2*cellMean w f (fun z ↦ p z a) b)+
          w y*(cellMean w f (fun z ↦ p z a) b)^2 := by ring
    simp_rw [id,sum_add_distrib,sum_sub_distrib,← sum_mul,weighted]; change _ = _
    unfold cellMass; ring
  have localE b : (∑ y with f y=b,w y*∑ a,(p y a-cellMean w f (fun z ↦ p z a) (f y))^2)=
      (∑ y with f y=b,w y*∑ a,(p y a)^2)-cellMass w f b*∑ a,(cellMean w f (fun z ↦ p z a) b)^2 := by
    rw [sum_congr rfl (fun y hy ↦ show w y*∑ a,(p y a-cellMean w f (fun z ↦ p z a) (f y))^2=
          w y*∑ a,(p y a-cellMean w f (fun z ↦ p z a) b)^2 by rw [(mem_filter.mp hy).2])]
    simp_rw [mul_sum]; rw [sum_comm,sum_comm (s := univ.filter (fun y ↦ f y=b)) (t := univ)]
    simp_rw [one,sum_sub_distrib]
  have eq : F-C=∑ y,w y*∑ a,(p y a-cellMean w f (fun z ↦ p z a) (f y))^2 := by
    conv_rhs => rw [← sum_fiberwise univ f]
    simp_rw [localE,sum_sub_distrib,sum_fiberwise]; rfl
  have nn y : 0 ≤ w y*(∑ a,(p y a-cellMean w f (fun z ↦ p z a) (f y))^2) :=
    mul_nonneg (hw y) (sum_nonneg fun a _ ↦ sq_nonneg _)
  have bound : C ≤ F := sub_nonneg.mp (eq ▸ sum_nonneg (fun y _ ↦ nn y))
  refine ⟨eq,bound,⟨?_,?_⟩⟩
  · intro h y pos a; rw [h,sub_self] at eq
    have e := (sum_eq_zero_iff_of_nonneg (fun y _ ↦ nn y)).mp eq.symm y (mem_univ _)
    have inner := (mul_eq_zero.mp e).resolve_left pos.ne'
    have term := (sum_eq_zero_iff_of_nonneg (fun a _ ↦ sq_nonneg _)).mp inner a (mem_univ _)
    nlinarith [sq_nonneg (p y a-cellMean w f (fun z ↦ p z a) (f y))]
  · intro rows; apply sub_eq_zero.mp; rw [eq]; apply sum_eq_zero; intro y _
    by_cases h : w y=0
    · rw [h,zero_mul]
    · simp [rows y (lt_of_le_of_ne (hw y) (Ne.symm h))]

end MathlibExt.Probability.PosteriorCollisionRefinementGain
