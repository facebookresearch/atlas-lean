/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.LTL.OmegaWord
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith

/-!
# Discounted linear temporal logic

An infinite word has a satisfaction value in the real unit interval. An until formula
scores each candidate witness by the lower of its right-hand value and the minimum of the
left-hand values at strictly earlier positions. Discounted until discounts the witness and
each prefix position by its own delay before taking these minima. The empty prefix has score
one. The operator then takes the supremum over all possible witness delays.

See [Almagor, Boker and Kupferman, §§2 and 4.1](https://arxiv.org/abs/1406.4249v2).
We define the syntax with averaging, the fragment without averaging, and strict rational
threshold validity. No decision or undecidability theorem is proved here.
-/

@[expose] public section

namespace Cslib.LTL.Discounted

open Filter

universe u

/-- A strictly decreasing sequence of unit-interval weights converging to zero. -/
structure Discount where
  /-- The weight of a delay of `n` positions. -/
  weight : ℕ → unitInterval
  /-- Later positions receive strictly smaller weights. -/
  decreasing : StrictAnti weight
  /-- Arbitrarily late positions have weights arbitrarily close to zero. -/
  tendsto_zero : Tendsto (fun n => (weight n : ℝ)) atTop (nhds 0)

/-- Discounted LTL with averaging over atoms `A` and the permitted family of discounts `D`. -/
inductive Formula (A : Type u) (D : Set Discount) where
  /-- Truth has value one. -/
  | top : Formula A D
  /-- An atomic proposition is read in the current letter. -/
  | atom : A → Formula A D
  /-- Quantitative negation subtracts the value from one. -/
  | neg : Formula A D → Formula A D
  /-- Disjunction takes the larger of its two values. -/
  | disj : Formula A D → Formula A D → Formula A D
  /-- Next moves one letter forward. -/
  | next : Formula A D → Formula A D
  /-- Ordinary strong until. -/
  | until : Formula A D → Formula A D → Formula A D
  /-- Until in which the witness and every prefix value are discounted by their delays. -/
  | discountUntil : D → Formula A D → Formula A D → Formula A D
  /-- The average of two satisfaction values. -/
  | avg : Formula A D → Formula A D → Formula A D

variable {A : Type u} {D : Set Discount}

/-- The original discounted LTL fragment excludes the average operator at every depth. -/
def Formula.WithoutAverage : Formula A D → Prop
  | .top | .atom _ => True
  | .neg p | .next p => p.WithoutAverage
  | .disj p q | .until p q | .discountUntil _ p q => p.WithoutAverage ∧ q.WithoutAverage
  | .avg _ _ => False

/-- Ordinary LTL embeds in the fragment without discounting or averages. Conjunction is
represented by its De Morgan form because the quantitative syntax takes disjunction as primitive. -/
def Formula.ofLTL : Cslib.LTL.Formula A → Formula A D
  | .top => .top
  | .atom p => .atom p
  | .not p => .neg (ofLTL p)
  | .and p q => .neg (.disj (.neg (ofLTL p)) (.neg (ofLTL q)))
  | .next p => .next (ofLTL p)
  | .until p q => .until (ofLTL p) (ofLTL q)

/-- The ordinary LTL translation never uses an average operator. -/
theorem Formula.withoutAverage_ofLTL (p : Cslib.LTL.Formula A) :
    (ofLTL (D := D) p).WithoutAverage := by
  induction p with
  | top | atom => trivial
  | not _ ih | next _ ih => exact ih
  | and _ _ ihp ihq | «until» _ _ ihp ihq => exact ⟨ihp, ihq⟩

/-- The arithmetic mean of two satisfaction values remains in the unit interval. -/
noncomputable def average (x y : unitInterval) : unitInterval :=
  ⟨((x : ℝ) + (y : ℝ)) / 2, by
    constructor
    · linarith [x.property.1, y.property.1]
    · linarith [x.property.2, y.property.2]⟩

/-- The score of a candidate until witness of delay `n`, using `weight` at each delay.
The infimum over `Fin 0` is the top value one. -/
noncomputable def witnessScore (weight left right : ℕ → unitInterval) (n : ℕ) : unitInterval :=
  (weight n * right n) ⊓ (⨅ j : Fin n, weight j * left j)

/-- Until takes the supremum of the scores of all candidate witnesses. -/
noncomputable def untilScore (weight left right : ℕ → unitInterval) : unitInterval :=
  ⨆ n, witnessScore weight left right n

/-- Each individual witness score is a lower bound for the aggregate until score. -/
theorem witnessScore_le_untilScore (weight left right : ℕ → unitInterval) (n : ℕ) :
    witnessScore weight left right n ≤ untilScore weight left right :=
  le_iSup (witnessScore weight left right) n

/-- A bound on every witness score is a bound on the aggregate score. -/
theorem untilScore_le (weight left right : ℕ → unitInterval) {b : unitInterval}
    (h : ∀ n, witnessScore weight left right n ≤ b) : untilScore weight left right ≤ b :=
  iSup_le h

/-- With an immediate witness, only the right operand's weighted value matters. -/
theorem witnessScore_zero (weight left right : ℕ → unitInterval) :
    witnessScore weight left right 0 = weight 0 * right 0 := by
  simp [witnessScore]

/-- For a witness one step ahead, the only prefix value is the current left operand. -/
theorem witnessScore_one (weight left right : ℕ → unitInterval) :
    witnessScore weight left right 1 = (weight 1 * right 1) ⊓ (weight 0 * left 0) := by
  have h : (⨅ j : Fin 1, weight j * left j) = weight 0 * left 0 := by
    refine le_antisymm (iInf_le (fun j : Fin 1 => weight j * left j) 0) (le_iInf fun j => ?_)
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact le_rfl
  rw [witnessScore, h]

open Classical in
/-- Evaluate a formula at zero-based position `i` of an infinite word of atom sets. -/
noncomputable def Formula.value (w : ωSequence (Set A)) : Formula A D → ℕ → unitInterval
  | .top, _ => ⊤
  | .atom p, i => if p ∈ w i then ⊤ else ⊥
  | .neg p, i => unitInterval.symm (p.value w i)
  | .disj p q, i => p.value w i ⊔ q.value w i
  | .next p, i => p.value w (i + 1)
  | .until p q, i => untilScore (fun _ => 1) (fun j => p.value w (i + j))
      (fun j => q.value w (i + j))
  | .discountUntil η p q, i => untilScore η.val.weight (fun j => p.value w (i + j))
      (fun j => q.value w (i + j))
  | .avg p q, i => average (p.value w i) (q.value w i)

open Classical in
/-- Embed a Boolean truth value in the unit interval, as one for truth and zero for falsity. -/
noncomputable def truthValue (P : Prop) : unitInterval := if P then ⊤ else ⊥

/-- The unit-interval value of a true proposition is one. -/
theorem truthValue_true {p : Prop} (hp : p) : truthValue p = ⊤ := by
  simp [truthValue, hp]

/-- The unit-interval value of a false proposition is zero. -/
theorem truthValue_false {p : Prop} (hp : ¬p) : truthValue p = ⊥ := by
  simp [truthValue, hp]

/-- Complementing the embedded truth value gives the value of the negation. -/
theorem symm_truthValue (p : Prop) :
    unitInterval.symm (truthValue p) = truthValue (¬p) := by
  apply Subtype.ext
  by_cases hp : p <;> simp [truthValue, unitInterval.symm, hp]

/-- The maximum of two embedded truth values gives the value of the disjunction. -/
theorem sup_truthValue (p q : Prop) : truthValue p ⊔ truthValue q = truthValue (p ∨ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [truthValue, hp, hq]

/-- On embedded truth values, undiscounted until is the existence of a right-hand witness
preceded only by true left-hand propositions. -/
theorem untilScore_truthValue (l r : ℕ → Prop) :
    untilScore (fun _ => 1) (fun n => truthValue (l n)) (fun n => truthValue (r n)) =
      truthValue (∃ n, r n ∧ ∀ j : Fin n, l j) := by
  classical
  by_cases h : ∃ n, r n ∧ ∀ j : Fin n, l j
  · rw [truthValue_true h]
    refine le_antisymm le_top ?_
    obtain ⟨n, hr, hl⟩ := h
    have hs : witnessScore (fun _ => 1) (fun j => truthValue (l j))
        (fun j => truthValue (r j)) n = ⊤ := by
      rw [witnessScore, one_mul, truthValue_true hr, top_inf_eq]
      refine le_antisymm le_top (le_iInf fun j => ?_)
      rw [one_mul, truthValue_true (hl j)]
    rw [← hs]
    exact witnessScore_le_untilScore _ _ _ n
  · rw [truthValue_false h]
    refine le_antisymm (untilScore_le _ _ _ fun n => ?_) bot_le
    rw [witnessScore, one_mul]
    by_cases hr : r n
    · have hl : ¬∀ j : Fin n, l j := fun hall => h ⟨n, hr, hall⟩
      obtain ⟨j, hj⟩ := not_forall.mp hl
      refine inf_le_right.trans ((iInf_le _ j).trans ?_)
      rw [one_mul, truthValue_false hj]
    · exact inf_le_left.trans (truthValue_false hr).le

/-- The translation of stock LTL has value one precisely in the models that satisfy the
original formula at the given position, and zero in all other cases. -/
theorem Formula.value_ofLTL (w : ωSequence (Set A)) (p : Cslib.LTL.Formula A) (i : ℕ) :
    (ofLTL (D := D) p).value w i =
      truthValue (Cslib.LTL.Word.SatisfiesAt (fun M a => a ∈ M) w i p) := by
  induction p generalizing i with
  | top =>
    change ⊤ = truthValue True
    exact (truthValue_true trivial).symm
  | atom a =>
    change truthValue (a ∈ w i) = _
    apply congrArg truthValue
    apply propext
    change (a ∈ w i) ↔ Cslib.LTL.Word.Satisfies _ (w.drop i) (.atom a)
    rw [Cslib.LTL.Word.Satisfies.atom_iff, ωSequence.get_drop, Nat.add_zero]
  | not p ih =>
    simp only [ofLTL, value, ih, symm_truthValue, Cslib.LTL.Word.SatisfiesAt,
      Cslib.LTL.Word.Satisfies.not_iff]
  | and p q ihp ihq =>
    simp only [ofLTL, value, ihp, ihq, symm_truthValue, sup_truthValue,
      Cslib.LTL.Word.SatisfiesAt, Cslib.LTL.Word.Satisfies.and_iff]
    apply congrArg truthValue
    apply propext
    tauto
  | next p ih =>
    simp only [ofLTL, value, ih]
    change _ = truthValue (Cslib.LTL.Word.Satisfies _ (w.drop i) (.next p))
    rw [Cslib.LTL.Word.Satisfies.next_iff, Cslib.LTL.Word.satisfiesAt_drop]
  | «until» p q ihp ihq =>
    simp only [ofLTL, value, ihp, ihq, untilScore_truthValue]
    change _ = truthValue (Cslib.LTL.Word.Satisfies _ (w.drop i) (.until p q))
    rw [Cslib.LTL.Word.Satisfies.until_iff]
    simp only [Cslib.LTL.Word.satisfiesAt_drop]
    apply congrArg truthValue
    apply propext
    exact ⟨fun ⟨n, hr, hl⟩ => ⟨n, hr, fun j hj => hl ⟨j, hj⟩⟩,
      fun ⟨n, hr, hl⟩ => ⟨n, hr, fun j => hl j j.isLt⟩⟩

/-- A formula is valid above a rational threshold in the unit interval if its initial value
is strictly above that threshold on every computation. -/
def Formula.ValidAbove (p : Formula A D) (threshold : Set.Icc (0 : ℚ) 1) : Prop :=
  ∀ w : ωSequence (Set A), (threshold.val : ℝ) < (p.value w 0 : ℝ)

end Cslib.LTL.Discounted
