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

/-- **The pairwise-fair binary triple laws form exactly the parity family.**
Suppose each pair of three bits is uniform on its four possible values. The joint law
has one free parameter $t\in[-1,1]$: the even-parity atoms have mass $(1+t)/8$ and the
odd-parity atoms have mass $(1-t)/8$. Its total variation distance from the independent
fair triple is $|t|/2$. Thus even full support is compatible with pairwise independence
and failure of joint independence. The parameter is uniquely determined by one atom.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.30(b–c), pp. 180–181, asks whether pairwise independence
implications survive for discrete variables with positive joint masses. The complete
pairwise-uniform binary classification and distance formula are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fair_parity_interaction (P : Bool → Bool → Bool → ℝ) :
    let U := fun t : ℝ => fun x y z : Bool => if (x ^^ y ^^ z) then (1-t)/8 else (1+t)/8
    let fair := (∀ x y, (∑ z, P x y z) = 1/4) ∧ (∀ x z, (∑ y, P x y z) = 1/4) ∧
      (∀ y z, (∑ x, P x y z) = 1/4) ∧ ∀ x y z, 0 ≤ P x y z
    (fair ↔ ∃! t, t ∈ Set.Icc (-1:ℝ) 1 ∧ P = U t) ∧
      (∀ t, P = U t →
        ((∀ x y z, 0 < P x y z) ↔ t ∈ Set.Ioo (-1:ℝ) 1) ∧
        (∑ x, ∑ y, ∑ z, |P x y z - 1/8|)/2 = |t|/2) := by
  intro U fair
  constructor
  · constructor
    · rintro ⟨xy,xz,yz,nonneg⟩
      let t := 8 * P false false false - 1
      simp only [Fintype.sum_bool] at xy xz yz
      have eq : P = U t := by
        funext x y z; cases x <;> cases y <;> cases z <;>
          simp [U,t] <;> linarith only [xy false false,xy false true,xy true false,xy true true,
            xz false false,xz true false,yz false false,yz true false]
      have bounds : t ∈ Set.Icc (-1:ℝ) 1 := by
        constructor <;> dsimp only [t] <;> linarith only [nonneg false false false,
          nonneg false false true,xy false false]
      refine ⟨t,⟨bounds,eq⟩,?_⟩
      rintro s ⟨_,h⟩; have e := congrFun (congrFun (congrFun h false) false) false
      change P false false false = (1+s)/8 at e
      dsimp only [t]; linarith only [e]
    · rintro ⟨t,⟨ht,rfl⟩,_⟩
      refine ⟨?_,?_,?_,?_⟩
      · intro x y; cases x <;> cases y <;> simp [U] <;> ring
      · intro x z; cases x <;> cases z <;> simp [U] <;> ring
      · intro y z; cases y <;> cases z <;> simp [U] <;> ring
      · intro x y z; dsimp only [U]; split_ifs <;> linarith [ht.1,ht.2]
  · rintro t rfl
    constructor
    · constructor
      · intro h; have h₀ := h false false false; have h₁ := h false false true
        change 0 < (1+t)/8 at h₀; change 0 < (1-t)/8 at h₁
        constructor <;> linarith
      · intro h x y z; dsimp only [U]; split_ifs <;> linarith [h.1,h.2]
    · have each (x y z : Bool) : |U t x y z - 1/8| = |t|/8 := by
        dsimp only [U]; split_ifs
        · rw [show (1-t)/8-1/8 = -t/8 by ring,abs_div,abs_neg,
            abs_of_nonneg (by norm_num : 0 ≤ (8:ℝ))]
        · rw [show (1+t)/8-1/8 = t/8 by ring,abs_div,abs_of_nonneg (by norm_num : 0 ≤ (8:ℝ))]
      simp only [each,Fintype.sum_bool]; ring

end InformationTheory
