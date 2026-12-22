/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-! # Threshold classes at a toll gate with a sparse coin system -/

@[expose] public section
namespace TollClasses

/-- **Sum the values of the coins in a continuation.**
Coins may repeat freely, including zero-valued letters. At least one positive denomination
is assumed in the quotient theorem so every deficit can eventually be covered.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.1, toll-gate example, pp. 21–22,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is the aggregate
payment used to compare residual gate behaviors. -/
def pay {A : Type*} (value : A → Nat) (w : List A) := (w.map value).sum

private theorem attainable {A : Type*} (v : A → Nat) (h : ∃ a, 0 < v a) (d : Nat) :
    ∃ n, d ≤ n ∧ ∃ w, pay v w=n := by
  obtain ⟨a,ha⟩ := h
  refine ⟨pay v (List.replicate d a),?_,_,rfl⟩; simp [pay]; nlinarith

/-- **Round a deficit upward to the smallest attainable payment that covers it.**
Coin values and the deficit `d` are natural numbers, and at least one coin has positive
value. The ceiling of `d` is the least natural number `n` with `d ≤ n` such that `n` is the
total value of some finite list of coins (repetitions allowed). The empty list pays `0`,
so deficit `0` has ceiling `0`. The ceiling can exceed `d`.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.1, toll-gate example, pp. 21–22,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This abstracts away
unattainable future payments in the toll example. -/
@[no_expose] noncomputable def ceiling {A : Type*} (v : A → Nat)
    (positive : ∃ a, 0 < v a) (d : Nat) : Nat := by
  classical exact Nat.find (attainable v positive d)

/-- **Rounded deficits classify future opening decisions and update under each new coin.**
Two deficits, for any denomination system with a positive coin, pass exactly the same
suffixes if and only if their ceilings agree. When the ceilings differ, a word paying
the smaller ceiling distinguishes them. Subtracting a newly read coin (with floor zero)
then rounding gives the same next class whether one starts at the raw or rounded deficit.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.1, toll-gate example, pp. 21–22,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The book specifies
the positive-credit threshold example. This complete residual classification addresses
arbitrary denominations, including systems with no unit coin. -/
theorem classes {A : Type*} (v : A → Nat) (positive : ∃ a, 0 < v a) (d e : Nat) :
    (ceiling v positive d=ceiling v positive e ↔ ∀ w, d ≤ pay v w ↔ e ≤ pay v w) ∧
    (ceiling v positive d<ceiling v positive e → ∃ w, pay v w=ceiling v positive d ∧
      d ≤ pay v w ∧ pay v w<e) ∧
    ∀ a, ceiling v positive (d-v a)=ceiling v positive (ceiling v positive d-v a) := by
  classical
  have wit (x : Nat) : x ≤ ceiling v positive x ∧ ∃ w, pay v w=ceiling v positive x :=
    Nat.find_spec (attainable v positive x)
  have least (x : Nat) (w : List A) (h : x ≤ pay v w) : ceiling v positive x ≤ pay v w :=
    Nat.find_min' (attainable v positive x) ⟨h,w,rfl⟩
  have accept (x : Nat) (w : List A) : x ≤ pay v w ↔ ceiling v positive x ≤ pay v w :=
    ⟨least x w,fun h => (wit x).1.trans h⟩
  have equiv (x y : Nat) : ceiling v positive x=ceiling v positive y ↔
      ∀ w, x ≤ pay v w ↔ y ≤ pay v w := by
    constructor
    · intro h w; rw [accept x,accept y,h]
    · intro same; obtain ⟨u,hu⟩ := (wit x).2; obtain ⟨v',hv⟩ := (wit y).2
      apply le_antisymm
      · rw [←hv]; apply least; exact (same _).2 (hv ▸ (wit y).1)
      · rw [←hu]; apply least; exact (same _).1 (hu ▸ (wit x).1)
  refine ⟨equiv ..,?_,?_⟩
  · intro lt; obtain ⟨w,hw⟩ := (wit d).2
    refine ⟨w,hw,hw ▸ (wit d).1,?_⟩; by_contra! h; have := least e w h; omega
  · intro a; apply (equiv ..).2; intro w; have t := accept d (a::w)
    simp only [pay,List.map_cons,List.sum_cons] at t ⊢; omega

end TollClasses
