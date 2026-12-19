/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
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
open Finset
variable {Y B A : Type*} [Fintype Y] [Fintype B] [Fintype A] [DecidableEq B]

/-- **Pooled mass for a public bucket.** A fine observation $y$ has probability $w_y$.
A coarser public label reports only its bucket. Empty or zero-mass buckets are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.7 and Lemma 6.8, pp. 171–172; §6.4, Problem 6.1(2), p. 203. Vadhan discusses
deterministic postprocessing and conditioning. This sum defines the marginal law of a merged
label. -/
noncomputable def pool (f : Y → B) (w : Y → ℝ) (b : B) := ∑ y with f y=b,w y

/-- **Posterior after forgetting the refinement.** Average fine posterior rows within a
coarse bucket using their probabilities. Lean's zero-denominator convention gives zero in
an impossible bucket; such rows carry no weight in the collision experiment.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.7 and Lemma 6.8, pp. 171–172; §6.4, Problem 6.1(2), p. 203. The book asks
about min-entropy after conditioning. This row instead enters a calculation for two independent
conditional draws. -/
noncomputable def post (f : Y → B) (w : Y → ℝ) (p : Y → A → ℝ) (b : B) (a : A) :=
  (∑ y with f y=b,w y*p y a)/pool f w b

/-- **Exact gain and equality criterion for sharing finer information.** For finite
observations, coarse labels and outcomes, suppose two draws are independent conditional on
the public observation and both use its posterior. Replacing the coarse observation by the
fine one increases their agreement probability by the weighted squared Euclidean distances
between the fine and pooled posterior rows. There is equality iff the rows already agree
on every positive-mass fine observation. Probability language assumes normalized weights
and posterior rows; the algebra only requires nonnegative weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.7 and Lemma 6.8, pp. 171–172; §6.4, Problem 6.1(2), p. 203. Definition 6.7
uses the collision probability of a single law. This comparison uses differently shared
observations, not independent unconditional copies. -/
theorem gain (f : Y → B) (w : Y → ℝ) (p : Y → A → ℝ) (hw : ∀ y, 0 ≤ w y) :
    let F := ∑ y,w y*(∑ a,(p y a)^2)
    let C := ∑ b,pool f w b*(∑ a,(post f w p b a)^2)
    F-C=(∑ y,w y*∑ a,(p y a-post f w p (f y) a)^2) ∧ C ≤ F ∧
      (F=C ↔ ∀ y,0<w y → ∀ a,p y a=post f w p (f y) a) := by
  intro F C
  have weighted b a : (∑ y with f y=b,w y*p y a)=pool f w b*post f w p b a := by
    by_cases z : pool f w b=0
    · rw [z,zero_mul]; apply sum_eq_zero; intro y hy
      have h := (sum_eq_zero_iff_of_nonneg (fun y _ ↦ hw y)).mp z y hy; rw [h,zero_mul]
    · unfold post; field_simp
  have one b a : (∑ y with f y=b,w y*(p y a-post f w p b a)^2)=
      (∑ y with f y=b,w y*(p y a)^2)-pool f w b*(post f w p b a)^2 := by
    have id y : w y*(p y a-post f w p b a)^2=w y*(p y a)^2-
        (w y*p y a)*(2*post f w p b a)+w y*(post f w p b a)^2 := by ring
    simp_rw [id,sum_add_distrib,sum_sub_distrib,← sum_mul,weighted]; change _ = _; unfold pool; ring
  have localE b : (∑ y with f y=b,w y*∑ a,(p y a-post f w p (f y) a)^2)=
      (∑ y with f y=b,w y*∑ a,(p y a)^2)-pool f w b*∑ a,(post f w p b a)^2 := by
    rw [sum_congr rfl (fun y hy ↦ show w y*∑ a,(p y a-post f w p (f y) a)^2=
          w y*∑ a,(p y a-post f w p b a)^2 by rw [(mem_filter.mp hy).2])]
    simp_rw [mul_sum]; rw [sum_comm,sum_comm (s := univ.filter (fun y ↦ f y=b)) (t := univ)]
    simp_rw [one,sum_sub_distrib]
  have eq : F-C=∑ y,w y*∑ a,(p y a-post f w p (f y) a)^2 := by
    conv_rhs => rw [← sum_fiberwise univ f]
    simp_rw [localE,sum_sub_distrib,sum_fiberwise]; rfl
  have nn y : 0 ≤ w y*(∑ a,(p y a-post f w p (f y) a)^2) :=
    mul_nonneg (hw y) (sum_nonneg fun a _ ↦ sq_nonneg _)
  have bound : C ≤ F := sub_nonneg.mp (eq ▸ sum_nonneg (fun y _ ↦ nn y))
  refine ⟨eq,bound,⟨?_,?_⟩⟩
  · intro h y pos a; rw [h,sub_self] at eq
    have e := (sum_eq_zero_iff_of_nonneg (fun y _ ↦ nn y)).mp eq.symm y (mem_univ _)
    have inner := (mul_eq_zero.mp e).resolve_left pos.ne'
    have term := (sum_eq_zero_iff_of_nonneg (fun a _ ↦ sq_nonneg _)).mp inner a (mem_univ _)
    nlinarith [sq_nonneg (p y a-post f w p (f y) a)]
  · intro rows; apply sub_eq_zero.mp; rw [eq]; apply sum_eq_zero; intro y _
    by_cases h : w y=0
    · rw [h,zero_mul]
    · simp [rows y (lt_of_le_of_ne (hw y) (Ne.symm h))]

end MathlibExt.Probability.PosteriorCollisionRefinementGain
