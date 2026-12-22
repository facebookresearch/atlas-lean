/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Reciprocal balance behind local cut energies

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, pp. 31–32. Vadhan evaluates the expectation of a random cut. Incident squared-weight
exposures here arise from removing a vertex before the variance measurement.
-/

@[expose] public section
namespace MathlibExt.Probability.EvenCutRingReciprocalBalance
open Finset

/-- **Reciprocal-weight imbalance between alternating banks on a ring.**
Write the positive edge weights in successive pairs $a_i,b_i$; the next
edge after $b_i$ belongs to the first bank. Subtract the sum of the inverse
second-bank weights from that of the first bank. The factor two fixes a
convenient unit and does not affect its sign.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, pp. 31–32. Vadhan averages over random cuts. Here a second-moment audit records incident
squared weights, with a separate first-moment reading for the total weight. -/
noncomputable def imbalance {I : Type*} [Fintype I] (a b : I → ℝ) :=
  ∑ i,(1/(2*a i)-1/(2*b i))

private theorem between {I : Type*} [Fintype I] (o : I) (a b A B : I → ℝ) (t : ℝ) (pt : 0 < t)
    (pos : ∀ i, 0 < a i ∧ 0 < b i ∧ 0 < A i ∧ 0 < B i)
    (shift : ∀ i, A i ^ 2 - a i ^ 2 = t ∧ b i ^ 2 - B i ^ 2 = t)
    (total : (∑ i, (A i + B i)) = ∑ i, (a i + b i)) : 0 < imbalance a b ∧ imbalance A B < 0 := by
  let s := fun i ↦ 1/(A i+a i)-1/(B i+b i)
  have inc i : A i-a i=t/(A i+a i) := by
    apply (eq_div_iff (add_pos (pos i).2.2.1 (pos i).1).ne').mpr
    linear_combination (shift i).1
  have dec i : b i-B i=t/(B i+b i) := by
    apply (eq_div_iff (add_pos (pos i).2.2.2 (pos i).2.1).ne').mpr
    linear_combination (shift i).2
  have zero : (∑ i,s i)=0 := by
    apply mul_left_cancel₀ pt.ne'; rw [mul_zero,mul_sum]
    have each i : t*s i=(A i+B i)-(a i+b i) := by
      dsimp only [s]; rw [mul_sub,mul_one_div,mul_one_div,←inc,←dec]; ring
    simp only [each,sum_sub_distrib,total,sub_self]
  have cmp i : (1/(2*A i)-1/(2*B i) < s i) ∧ (s i < 1/(2*a i)-1/(2*b i)) := by
    obtain ⟨pa,pb,pA,pB⟩ := pos i
    have up : a i<A i := by have h := inc i; linarith only [h,div_pos pt (add_pos pA pa)]
    have down : B i<b i := by have h := dec i; linarith only [h,div_pos pt (add_pos pB pb)]
    dsimp only [s]; constructor <;> apply sub_lt_sub <;> apply one_div_lt_one_div_of_lt <;> linarith
  have l := sum_lt_sum (s:=(univ:Finset I)) (fun i _ ↦ (cmp i).1.le) ⟨o,mem_univ _,(cmp o).1⟩
  have r := sum_lt_sum (s:=(univ:Finset I)) (fun i _ ↦ (cmp i).2.le) ⟨o,mem_univ _,(cmp o).2⟩
  rw [zero] at l r; exact ⟨r,l⟩

/-- **Two distinct positive cut-energy fits have opposite reciprocal imbalances.**
On a finite ring of alternating edge banks take positive reference and rival
weights. The successor on pairs reaches every pair from a named origin.
Read each adjacent squared-weight sum and the total linear weight. Two fits
with the same first weight at the origin coincide everywhere. If that weight
increases between fits, the original reciprocal imbalance is strictly positive
and the new one strictly negative. Consequently there cannot be three distinct
positive fits, and zero reciprocal imbalance certifies uniqueness. Distinct
fits really occur: interchanging any two distinct positive constant bank
weights preserves every reading.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, pp. 31–32. Vadhan computes the expected cut size. Squared incident weights arise in the
variance for independent fair vertex sides on a simple cycle; the algebraic statement takes the
squared-weight sums as measurements. -/
theorem fits {I : Type*} [Fintype I] (o : I) (f : I → I) (cycle : ∀ i, ∃ k : ℕ, f^[k] o = i)
    (a b : I → ℝ) (live : ∀ i, 0 < a i ∧ 0 < b i) :
    let ok := fun (x y : I → ℝ) ↦ (∀ i,0<x i ∧ 0<y i) ∧ (∑ i,(x i+y i))=(∑ i,(a i+b i)) ∧
      ∀ i,x i^2+y i^2=a i^2+b i^2 ∧ y i^2+x (f i)^2=b i^2+a (f i)^2
    ok a b ∧ (∀ x y X Y,ok x y → ok X Y → ((x o=X o ↔ x=X ∧ y=Y) ∧
      (x o<X o → 0 < imbalance x y ∧ imbalance X Y<0))) ∧
      (∀ x y X Y z w,ok x y → ok X Y → ok z w → x o<X o → X o<z o → False) ∧
      ∀ u v : ℝ,0<u → 0<v → u≠v → (fun _ : I ↦ u)≠(fun _ ↦ v) ∧
        (∑ _ : I,(u+v))=(∑ _ : I,(v+u)) ∧ u^2+v^2=v^2+u^2 := by
  intro ok
  have compare (x y X Y : I → ℝ) (h : ok x y) (H : ok X Y) :
      (x o=X o ↔ x=X ∧ y=Y) ∧ (x o<X o → 0 < imbalance x y ∧ imbalance X Y<0) := by
    let t := X o^2-x o^2
    have same i : X i^2-x i^2=t := by
      obtain ⟨k,rfl⟩ := cycle i; induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']; let j := f^[k] o
        change X (f j)^2-x (f j)^2=t; change X j^2-x j^2=t at ih
        linear_combination (H.2.2 j).2-(h.2.2 j).2-(H.2.2 j).1+(h.2.2 j).1+ih
    have pair i : X i^2-x i^2=t ∧ y i^2-Y i^2=t :=
      ⟨same i, by linear_combination same i-(H.2.2 i).1+(h.2.2 i).1⟩
    constructor
    · refine ⟨?_,fun ⟨e,_⟩ ↦ congrFun e o⟩; intro eq; have z : t=0 := by dsimp [t]; rw [eq,sub_self]
      refine ⟨funext fun i ↦ ?_,funext fun i ↦ ?_⟩
      · nlinarith only [(pair i).1,z,(H.1 i).1,(h.1 i).1]
      · nlinarith only [(pair i).2,z,(H.1 i).2,(h.1 i).2]
    · intro lt
      have pt : 0<t := by
        dsimp [t]
        nlinarith only [mul_pos (sub_pos.mpr lt) (add_pos (H.1 o).1 (h.1 o).1)]
      exact between o x y X Y t pt (fun i ↦ ⟨(h.1 i).1,(h.1 i).2,H.1 i⟩) pair
        (H.2.1.trans h.2.1.symm)
  refine ⟨⟨live,rfl,fun _ ↦ ⟨rfl,rfl⟩⟩,compare,?_,?_⟩
  · intro x y X Y z w h H g l r
    exact ((compare _ _ _ _ h H).2 l).2.not_gt ((compare _ _ _ _ H g).2 r).1
  · intro u v _ _ ne; exact ⟨fun eq ↦ ne (congrFun eq o),by rw [add_comm u],add_comm _ _⟩

end MathlibExt.Probability.EvenCutRingReciprocalBalance
