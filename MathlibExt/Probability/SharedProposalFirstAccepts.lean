/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# First accepted labels on a common stream

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§1.3, finite probability; §2.3.3, Algorithm 2.35, pp. 29–30. Vadhan uses a finite proposal
population and a membership test for approximate counting. The coupled first-accept experiment is
different; its joint law is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.SharedProposalFirstAccepts
open Finset
variable {A B : Type*} [Fintype A] [Fintype B]

/-- **Joint mass of two first-accepted labels.** For one proposal, $k_{ij}$ is the
both-accept mass, $l_i$ and $v_j$ are the two one-sided masses and $r$ is the double
rejection mass. The remaining selector on a one-sided acceptance continues with its own
normalized first-accept law. Both selectors see the same iid proposal sequence.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§1.3, finite probability; §2.3.3, Algorithm 2.35, pp. 29–30. Vadhan samples proposal points and
tests membership in a target. Here two selectors stop at different times; the joint label formula
is proved here. -/
noncomputable def pair (k : A → B → ℝ) (l : A → ℝ) (v : B → ℝ) (r : ℝ)
    (a : A → ℝ) (b : B → ℝ) (i : A) (j : B) := (k i j+l i*b j+a i*v j)/(1-r)

/-- **Shared-stream renewal, marginals and uniqueness.** On finite label sets
assume the four types of one-proposal outcomes form a nonnegative probability law and
each selector accepts with positive mass. The identities also hold for a signed double-rejection
entry if the three acceptance tables stay nonnegative and the total remains one.
Their first accepted pair is the unique table
satisfying the one-step renewal equation displayed here. Its marginals equal the separate
normalized acceptance laws. The mass of simultaneous identical returns is only part of
the agreement probability when labels are subsequently compared; the formula applies
to arbitrary label relations and quantifies both asynchronous contributions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§1.3, finite probability; §2.3.3, Algorithm 2.35, pp. 29–30. Vadhan's approximate counting
algorithm uses a proposal population and membership tests. The shared-stream stopping and
comparison identities are proved here. -/
theorem resolve (k : A → B → ℝ) (l : A → ℝ) (v : B → ℝ) (r : ℝ)
    (kn : ∀ i j, 0 ≤ k i j) (ln : ∀ i, 0 ≤ l i) (vn : ∀ j, 0 ≤ v j)
    (norm : r + (∑ i, l i) + (∑ j, v j) + (∑ i, ∑ j, k i j) = 1) :
    let X := fun i ↦ l i+∑ j,k i j; let Y := fun j ↦ v j+∑ i,k i j
    let sx := ∑ i,X i; let sy := ∑ j,Y j
    0<sx → 0<sy → let a := fun i ↦ X i/sx; let b := fun j ↦ Y j/sy
    let J := pair k l v r a b
    (∀ i j,0 ≤ J i j) ∧ (∀ i,∑ j,J i j=a i) ∧ (∀ j,∑ i,J i j=b j) ∧
      (∀ T : A → B → ℝ,T=J ↔ ∀ i j,T i j=k i j+l i*b j+a i*v j+r*T i j) ∧
      ∀ E : A → B → Prop,[DecidableRel E] → (∑ i,∑ j,if E i j then J i j else 0)=
        ((∑ i,∑ j,if E i j then k i j else 0)+
         (∑ i,∑ j,if E i j then l i*b j else 0)+(∑ i,∑ j,if E i j then a i*v j else 0))/(1-r) := by
  classical
  intro X Y sx sy px py a b J
  have xsum : sx=(∑ i,l i)+∑ i,∑ j,k i j := by simp [sx,X,sum_add_distrib]
  have ysum : sy=(∑ j,v j)+∑ i,∑ j,k i j := by
    dsimp [sy,Y]; rw [sum_add_distrib,sum_comm (f := fun j i ↦ k i j)]
  have vl : 0 ≤ ∑ j,v j := sum_nonneg fun j _ ↦ vn j
  have den : 0 < 1-r := by linarith
  have ax : ∑ i,a i=1 := by dsimp only [a]; rw [← sum_div]; exact div_self px.ne'
  have byy : ∑ j,b j=1 := by dsimp only [b]; rw [← sum_div]; exact div_self py.ne'
  have ai i : a i*sx=X i := div_mul_cancel₀ _ px.ne'
  have bj j : b j*sy=Y j := div_mul_cancel₀ _ py.ne'
  have reset i j : J i j=k i j+l i*b j+a i*v j+r*J i j := by dsimp [J,pair]; field_simp; ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j
    have ar : 0 ≤ a i := div_nonneg (add_nonneg (ln i) (sum_nonneg (fun j _ ↦ kn i j))) px.le
    have br : 0 ≤ b j := div_nonneg (add_nonneg (vn j) (sum_nonneg (fun i _ ↦ kn i j))) py.le
    exact div_nonneg
      (add_nonneg (add_nonneg (kn i j) (mul_nonneg (ln i) br)) (mul_nonneg ar (vn j))) den.le
  · intro i; dsimp only [J,pair]; rw [← sum_div]; apply (div_eq_iff den.ne').mpr
    simp_rw [sum_add_distrib,← mul_sum,byy,mul_one]; have time : 1-r=sx+∑ j,v j := by linarith
    rw [time,mul_add,ai]; dsimp [X]; ring
  · intro j; dsimp only [J,pair]; rw [← sum_div]; apply (div_eq_iff den.ne').mpr
    simp_rw [sum_add_distrib,← sum_mul,ax,one_mul]; have time : 1-r=sy+∑ i,l i := by linarith
    rw [time,mul_add,bj]; dsimp [Y]; ring
  · intro T; constructor
    · rintro rfl; exact reset
    · intro eq; funext i j; apply (eq_div_iff den.ne').mpr; linarith [eq i j]
  · intro E dec; have term i j : (if E i j then J i j else 0)=
        ((if E i j then k i j else 0)+(if E i j then l i*b j else 0)+
          (if E i j then a i*v j else 0))/(1-r) := by by_cases h : E i j <;> simp [J,pair,h]
    simp_rw [term,← sum_div,sum_add_distrib]

end MathlibExt.Probability.SharedProposalFirstAccepts
