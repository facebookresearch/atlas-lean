/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

private def det (t : Bool → Bool → ℝ) := t false false * t true true - t false true * t true false

private lemma zero_iff (t : Bool → Bool → ℝ) (h : (∑ i, ∑ j, t i j) = 1) :
    det t = 0 ↔ ∀ i j, t i j = (∑ k, t i k)*(∑ k, t k j) := by
  simp only [Fintype.sum_bool] at h ⊢
  constructor
  · intro d i j; unfold det at d
    have e : t i j * (t true true + t true false + (t false true + t false false)) = t i j := by
      rw [h,mul_one]
    cases i <;> cases j <;> nlinarith only [e,d]
  · intro f; have h₀ := f false false
    have e := congrArg (fun s => t false false * s) h
    unfold det; nlinarith only [h₀,e]

/-- **Independence and conditioning in a biased XOR triangle.**
Let $X,Z$ be independent Bernoulli bits with interior biases $a,b$, and form $Y=X\oplus Z$.
The pair $X,Y$ is independent exactly when $b=1/2$, and $Z,Y$ is independent exactly when
$a=1/2$. Nevertheless, conditioning on either value of the third variable always makes the
other two dependent. This is expressed by nonzero two-by-two determinants of the slices;
a positive slice mass can be normalized without changing whether its determinant is zero.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.27(a), (I.7)–(I.8), pp. 179–180, asks about graphical models
for one biased XOR law. The pairwise independence thresholds and the conditional dependence
classification for two arbitrary interior biases are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem biased_xor_markov_structure (a b : ℝ) (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    let bern := fun (p : ℝ) (i : Bool) => if i then p else 1-p
    let P := fun (x z y : Bool) => if y = (x ^^ z) then bern a x * bern b z else 0
    let independent := fun t : Bool → Bool → ℝ => ∀ i j, t i j = (∑ k, t i k)*(∑ k, t k j)
    let cross := fun t : Bool → Bool → ℝ => t false false*t true true - t false true*t true false
    independent (fun x z => ∑ y, P x z y) ∧
      (independent (fun x y => ∑ z, P x z y) ↔ b = 1/2) ∧
      (independent (fun z y => ∑ x, P x z y) ↔ a = 1/2) ∧
      ∀ i, cross (fun z y => P i z y) ≠ 0 ∧ cross (fun x y => P x i y) ≠ 0 ∧
        cross (fun x z => P x z i) ≠ 0 := by
  intro bern P independent cross
  let XZ := fun x z => ∑ y, P x z y
  let XY := fun x y => ∑ z, P x z y
  let ZY := fun z y => ∑ x, P x z y
  have nxz : (∑ x, ∑ z, XZ x z) = 1 := by simp [XZ,P,bern]; ring
  have nxy : (∑ x, ∑ y, XY x y) = 1 := by simp [XY,P,bern]; ring
  have nzy : (∑ z, ∑ y, ZY z y) = 1 := by simp [ZY,P,bern]; ring
  have first : det XZ = 0 := by simp [det,XZ,P,bern]; ring
  have second : det XY = a*(1-a)*(1-2*b) := by simp [det,XY,P,bern]; ring
  have third : det ZY = b*(1-b)*(1-2*a) := by simp [det,ZY,P,bern]; ring
  have pa : 0 < 1-a := sub_pos.mpr ha.2
  have pb : 0 < 1-b := sub_pos.mpr hb.2
  refine ⟨(zero_iff XZ nxz).mp first, ?_, ?_, ?_⟩
  · change (∀ i j, XY i j = _) ↔ _; rw [← zero_iff XY nxy,second]
    simp only [mul_eq_zero, (mul_pos ha.1 pa).ne', false_or]; constructor <;> intro h <;> linarith
  · change (∀ i j, ZY i j = _) ↔ _; rw [← zero_iff ZY nzy,third]
    simp only [mul_eq_zero, (mul_pos hb.1 pb).ne', false_or]; constructor <;> intro h <;> linarith
  · intro i; cases i <;> simp [cross,P,bern,ha.1.ne',hb.1.ne',pa.ne',pb.ne']

end InformationTheory
