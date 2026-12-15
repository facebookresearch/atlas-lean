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
# Sharp variation loss on hiding one exceptional draw

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, event and half-norm variation, p. 169; §2.3.1, sampling, p. 24. Vadhan defines finite
statistical difference and considers product laws. The hidden-position experiment and its optimal
two-atom examples are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ConcealedSingleDrawVariationFloor
open Finset

/-- **Signed pair mass after concealing a single exceptional draw.** The baseline
is two independent draws from $q$. In the alternative, choose one of the two positions
fairly for a draw from $p$; the other draw is independent with law $q$. This is the
difference of the resulting ordered-pair masses, without revealing which position changed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, event and half-norm variation, p. 169; §2.3.1, sampling, p. 24. Vadhan defines
statistical difference for finite laws. This hidden-position experiment is defined here. -/
noncomputable def excess {I : Type*} (p q : I → ℝ) (i j : I) :=
  (p i*q j+q i*p j)/2-q i*q j

/-- **Hiding one exceptional position preserves at least the larger of half and square.**
For two normalized nonnegative laws $p$ and $q$ on a finite alphabet, with $p$ the law of the
exceptional draw and $q$ the law of every other draw as in `excess p q`, take an event $S$ with
nonnegative advantage $d=\sum_{i\in S}p_i-\sum_{i\in S}q_i$ in favor of the exceptional draw.
The both-in-$S$ and neither-in-$S$ tests on the pair, whose signed advantages are the sums of
`excess p q i j` over $i,j\in S$ and over $i,j\notin S$, have absolute advantages whose maximum
is at least $d/2$ and at least $d^2$. For every real $z$ with $0\le z\le 1$ there are functions
$x, y$ on `Bool`, nonnegative and each summing to $1$, with one-draw half-norm
$\frac12\sum_i |x_i-y_i| = z$ and pair half-norm $\frac12\sum_{i,j}|e_{ij}| = \max(z/2, z^2)$,
where $e_{ij}$ is `excess x y i j`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, event and half-norm variation, p. 169; §2.3.1, sampling, p. 24. Vadhan uses event
advantages and a finite half-norm. The universal concealment floor and binary extremizers are
proved here. -/
theorem sharp {I : Type*} [Fintype I] [DecidableEq I] (p q : I → ℝ)
    (pp : ∀ i, 0 ≤ p i) (pq : ∀ i, 0 ≤ q i) (np : (∑ i, p i) = 1) (nq : (∑ i, q i) = 1)
    (S : Finset I) (nonneg : 0 ≤ (∑ i ∈ S, p i) - (∑ i ∈ S, q i)) :
    let d := (∑ i ∈ S,p i)-(∑ i ∈ S,q i)
    let event := fun T : Finset I ↦ ∑ i ∈ T,∑ j ∈ T,excess p q i j
    (max (d/2) (d^2) ≤ max |event S| |event Sᶜ|) ∧
      (∀ z : ℝ,z∈Set.Icc (0:ℝ) 1 → ∃ x y : Bool → ℝ,
        (∀ i,0 ≤ x i ∧ 0 ≤ y i) ∧ (∑ i,x i)=1 ∧ (∑ i,y i)=1 ∧
        (∑ i,|x i-y i|)/2=z ∧ (∑ i,∑ j,|excess x y i j|)/2=max (z/2) (z^2)) := by
  classical
  intro d event
  have square T : event T=((∑ i ∈ T,p i)-(∑ i ∈ T,q i))*(∑ i ∈ T,q i) := by
    dsimp only [event,excess]
    simp_rw [sum_sub_distrib,← sum_div,sum_add_distrib,← mul_sum,← sum_mul]; ring
  let u := ∑ i ∈ S,q i
  have u0 : 0 ≤ u := sum_nonneg fun i _ ↦ pq i
  have comp := sum_add_sum_compl S p; have comp' := sum_add_sum_compl S q
  rw [np] at comp; rw [nq] at comp'
  have nn := sum_nonneg (s := Sᶜ) (fun i _ ↦ pp i)
  have ub : u+d ≤ 1 := by dsimp [u,d]; linarith only [nn,comp]
  have posD : 0 ≤ d := nonneg
  have x : event S=d*u := square S
  have y : event Sᶜ= -d*(1-u) := by
    rw [square,show (∑ i ∈ Sᶜ,p i)=1-(∑ i ∈ S,p i) by linarith,
      show (∑ i ∈ Sᶜ,q i)=1-u by dsimp [u]; linarith]; dsimp [d,u]; ring
  constructor
  · have c0 : 0 ≤ 1-u := by linarith
    rw [x,y,abs_of_nonneg (mul_nonneg posD u0),
      abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr posD) c0)]
    have a := le_max_left (d*u) (-(-d*(1-u))); have b := le_max_right (d*u) (-(-d*(1-u)))
    exact max_le (by linarith only [a,b])
      (by nlinarith only [b,mul_nonneg posD (by linarith : 0 ≤ 1-u-d)])
  · intro z hz; obtain ⟨lo,hi⟩ := hz; let v := min (1/2:ℝ) (1-z)
    let y := fun i : Bool ↦ if i then v else 1-v
    let x := fun i : Bool ↦ if i then v+z else 1-v-z
    have v0 : 0 ≤ v := le_min (by norm_num) (by linarith)
    have va : v ≤ 1/2 := min_le_left ..; have vb : v ≤ 1-z := min_le_right ..
    refine ⟨x,y,?_,?_,?_,?_,?_⟩
    · intro i; cases i <;> dsimp [x,y] <;> constructor <;> linarith
    · simp [x]
    · simp [y]
    · simp [x,y,abs_of_nonneg lo]
    · have table : (∑ i,∑ j,|excess x y i j|)/2=z*(1-v) := by
        rw [Fintype.sum_bool]
        simp only [Fintype.sum_bool,excess,x,y,Bool.false_eq_true,ite_false,ite_true]
        rw [show ((v+z)*v+v*(v+z))/2-v*v=z*v by ring,
          show ((1-v-z)*(1-v)+(1-v)*(1-v-z))/2-(1-v)*(1-v)= -z*(1-v) by ring,
          show ((v+z)*(1-v)+v*(1-v-z))/2-v*(1-v)=z*(1-2*v)/2 by ring,
          show ((1-v-z)*v+(1-v)*(v+z))/2-(1-v)*v=z*(1-2*v)/2 by ring]
        have lowSign : -z*(1-v) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        have highSign : 0 ≤ z*(1-2*v)/2 := by
          exact div_nonneg (mul_nonneg lo (by linarith)) (by norm_num)
        simp only [abs_of_nonneg (mul_nonneg lo v0),abs_of_nonpos lowSign,abs_of_nonneg highSign]
        ring
      rw [table]; dsimp only [v]; rw [min_def,max_def]; split_ifs <;>
        nlinarith [mul_nonneg lo (by linarith : 0 ≤ 1-z),sq_nonneg (z-1/2)]

end MathlibExt.Probability.ConcealedSingleDrawVariationFloor
