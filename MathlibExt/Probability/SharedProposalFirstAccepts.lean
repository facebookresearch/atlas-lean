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

Related reading, not a source for these results: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), §2.3.3, Algorithm 2.35, pp. 29–30, uses a finite proposal population
and a membership test for approximate counting. The real tables and identities below are defined
and proved here; no probabilistic coupling is formalized.
-/

@[expose] public section
namespace MathlibExt.Probability.SharedProposalFirstAccepts
open Finset
variable {A B : Type*} [Fintype A] [Fintype B]

/-- **Explicit table from one-step masses.** For real tables $k_{ij}$, $l_i$, $v_j$, a real
number $r$ and real weights $a_i$, $b_j$, the value at $(i,j)$ is
$(k_{ij}+l_i b_j+a_i v_j)/(1-r)$.

Read probabilistically, with $k$, $l$, $v$ and $r$ the one-proposal masses of joint acceptance,
the two one-sided acceptances and double rejection, and $a$, $b$ the two separate first-accept
laws, this is the intended joint law of the two first accepted labels on a common iid proposal
stream; that coupling is not formalized here.

Source: defined here. -/
noncomputable def pair (k : A → B → ℝ) (l : A → ℝ) (v : B → ℝ) (r : ℝ)
    (a : A → ℝ) (b : B → ℝ) (i : A) (j : B) := (k i j+l i*b j+a i*v j)/(1-r)

/-- **Renewal equation, marginals and uniqueness for the explicit table.** On finite label sets
let the tables $k$, $l$, $v$ be nonnegative, and let $r$ plus their total masses equal one; $r$
itself may be negative. Put $X_i=l_i+\sum_j k_{ij}$ and $Y_j=v_j+\sum_i k_{ij}$, suppose both
totals are positive, and let $a$ and $b$ be $X$ and $Y$ divided by their totals. Then the table
$J$ = `pair k l v r a b` is nonnegative, its row sums are $a$ and its column sums are $b$. It is
the unique table $T$ with $T_{ij}=k_{ij}+l_i b_j+a_i v_j+r\,T_{ij}$ for all $i,j$. For every
relation $E$, the $J$-mass of $E$ is
$(\sum_E k_{ij}+\sum_E l_i b_j+\sum_E a_i v_j)/(1-r)$.

Source: proved here. -/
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
