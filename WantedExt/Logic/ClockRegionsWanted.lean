/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Timed.ClockRegions
public import CSLibExt.Logics.Timed.TimedAutomaton
public import Mathlib.Order.Bounds.Defs

/-! # Clock regions of timed automata -/

@[expose] public section

namespace Cslib.Timed

/-- An integer constant occurring in a comparison with clock `x`, including inside
Boolean combinations. Strict comparisons are complements of non-strict comparisons. -/
def ClockConstraint.constantOccurs {C : Type*} (x : C) (k : ℤ) :
    ClockConstraint C → Prop
  | .tt => False
  | .ff => False
  | .le y n => x = y ∧ k = n
  | .lt y n => x = y ∧ k = n
  | .and g h => g.constantOccurs x k ∨ h.constantOccurs x k
  | .or g h => g.constantOccurs x k ∨ h.constantOccurs x k
  | .not g => g.constantOccurs x k

/-- Clock regions for diagonal-free clock constraints with nonnegative integer constants.
For a finite clock type, `hmax` says that each clock occurs and its ceiling is the largest
constant occurring in the given constraints. Region equivalence is exactly the three
conditions on bounded integral parts, fractional ordering, and zero fractional parts;
it is an equivalence relation whose classes are `Region C c`. Equivalent valuations
satisfy the same constraints, and there are at most
`(Fintype.card C).factorial * 2 ^ Fintype.card C * ∏ x, (2 * c x + 2)` regions.

Source: R. Alur and D. L. Dill, "A theory of timed automata", Theoretical Computer Science
126(2):183–235 (1994), Definition 4.3, the remark after Example 4.4, and Lemma 4.5.
The constraint syntax excludes diagonal comparisons, as in Definition 3.6. -/
public theorem_wanted clockRegions {C : Type*} [Fintype C]
    (constraints : Set (ClockConstraint C)) (c : C → ℕ)
    (hnonneg : ∀ g ∈ constraints, ∀ x k, g.constantOccurs x k → 0 ≤ k)
    (hmax : ∀ x, IsGreatest {k : ℤ | ∃ g ∈ constraints, g.constantOccurs x k} (c x : ℤ)) :
    (∀ v w : ClockInterp C, regionEquiv c v w ↔
      ((∀ x, ((c x : ℝ) < v.1 x ∧ (c x : ℝ) < w.1 x) ∨
        (v.1 x ≤ (c x : ℝ) ∧ w.1 x ≤ (c x : ℝ) ∧
          Int.floor (v.1 x) = Int.floor (w.1 x))) ∧
      (∀ x y, v.1 x ≤ (c x : ℝ) → v.1 y ≤ (c y : ℝ) →
        (Int.fract (v.1 x) ≤ Int.fract (v.1 y) ↔
          Int.fract (w.1 x) ≤ Int.fract (w.1 y))) ∧
      (∀ x, v.1 x ≤ (c x : ℝ) →
        (Int.fract (v.1 x) = 0 ↔ Int.fract (w.1 x) = 0)))) ∧
    Equivalence (regionEquiv c) ∧
    (∀ v w : ClockInterp C,
      (Quotient.mk (regionSetoid C c) v : Region C c) =
        (Quotient.mk (regionSetoid C c) w : Region C c) ↔ regionEquiv c v w) ∧
    (∀ v w : ClockInterp C, regionEquiv c v w →
      ∀ g ∈ constraints, g.Sat v ↔ g.Sat w) ∧
    Finite (Region C c) ∧
    Nat.card (Region C c) ≤
      (Fintype.card C).factorial * 2 ^ Fintype.card C * ∏ x, (2 * c x + 2)

end Cslib.Timed
