/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Timed.ClockRegions
public import CSLibExt.Logics.Timed.TimedAutomaton
public import Mathlib.Order.Bounds.Defs

/-!
# Clock regions of timed automata

`Cslib.Timed.ClockConstraint.constantOccurs` records constants in clock constraints.

## Main results

`Cslib.Timed.clockRegions` characterizes region equivalence, proves agreement on
constraints with nonnegative constants bounded by their greatest occurring constants,
and gives finiteness and the bound on the number of regions.

Source: R. Alur and D. L. Dill, "A theory of timed automata", Theoretical Computer Science
126(2):183–235 (1994), Definition 4.3, the remark after Example 4.4, and Lemma 4.5.
-/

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

private theorem regionEquiv_iff_conditions {C : Type*} (c : C → ℕ)
    (v w : ClockInterp C) : regionEquiv c v w ↔
    ((∀ x, ((c x : ℝ) < v.1 x ∧ (c x : ℝ) < w.1 x) ∨
      (v.1 x ≤ (c x : ℝ) ∧ w.1 x ≤ (c x : ℝ) ∧
        Int.floor (v.1 x) = Int.floor (w.1 x))) ∧
    (∀ x y, v.1 x ≤ (c x : ℝ) → v.1 y ≤ (c y : ℝ) →
      (Int.fract (v.1 x) ≤ Int.fract (v.1 y) ↔
        Int.fract (w.1 x) ≤ Int.fract (w.1 y))) ∧
    (∀ x, v.1 x ≤ (c x : ℝ) →
      (Int.fract (v.1 x) = 0 ↔ Int.fract (w.1 x) = 0))) := by
  constructor
  · intro h
    have hb (x : C) := (regionEquiv_cmp_nat x (c x) h le_rfl).1
    refine ⟨?_, fun x y hx hy => h.2.1 x y (Or.inl hx) (Or.inl hy),
      fun x hx => h.2.2 x (Or.inl hx)⟩
    intro x
    by_cases hx : v.1 x ≤ (c x : ℝ)
    · refine Or.inr ⟨hx, (hb x).mp hx, ?_⟩
      exact (h.1 x).resolve_right (fun ha => (not_lt_of_ge hx) ha.1)
    · exact Or.inl ⟨lt_of_not_ge hx,
        lt_of_not_ge (fun hw => hx ((hb x).mpr hw))⟩
  · intro h
    have hb (x : C) : v.1 x ≤ (c x : ℝ) ↔ w.1 x ≤ (c x : ℝ) := by
      rcases h.1 x with ha | hb
      · exact iff_of_false (not_le_of_gt ha.1) (not_le_of_gt ha.2)
      · exact iff_of_true hb.1 hb.2.1
    refine ⟨?_, fun x y hx hy => h.2.1 x y
      (hx.elim id (hb x).mpr) (hy.elim id (hb y).mpr),
      fun x hx => h.2.2 x (hx.elim id (hb x).mpr)⟩
    intro x
    rcases h.1 x with ha | hb
    · exact Or.inr ha
    · exact Or.inl hb.2.2

private theorem regionEquiv_sat {C : Type*} (c : C → ℕ)
    (v w : ClockInterp C) (h : regionEquiv c v w) (g : ClockConstraint C)
    (hb : ∀ x k, g.constantOccurs x k → 0 ≤ k ∧ k ≤ (c x : ℤ)) :
    g.Sat v ↔ g.Sat w := by
  induction g with
  | tt => exact Iff.rfl
  | ff => exact Iff.rfl
  | le x k =>
    obtain ⟨hk0, hkc⟩ := hb x k ⟨rfl, rfl⟩
    have hk : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
    have hkn : k.toNat ≤ c x := by omega
    have he : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast hk
    simpa only [ClockConstraint.Sat, he] using (regionEquiv_cmp_nat x k.toNat h hkn).1
  | lt x k =>
    obtain ⟨hk0, hkc⟩ := hb x k ⟨rfl, rfl⟩
    have hk : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
    have hkn : k.toNat ≤ c x := by omega
    have he : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast hk
    simpa only [ClockConstraint.Sat, he] using
      (regionEquiv_cmp_nat x k.toNat h hkn).2.2.1
  | and g g' ih ih' =>
    exact and_congr (ih (fun x k hk => hb x k (Or.inl hk)))
      (ih' (fun x k hk => hb x k (Or.inr hk)))
  | or g g' ih ih' =>
    exact or_congr (ih (fun x k hk => hb x k (Or.inl hk)))
      (ih' (fun x k hk => hb x k (Or.inr hk)))
  | not g ih => exact not_congr (ih hb)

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
public theorem clockRegions {C : Type*} [Fintype C]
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
    := by
  refine ⟨regionEquiv_iff_conditions c, regionEquiv_equivalence c, ?_, ?_,
    regions_finite_index C c⟩
  · intro v w
    exact ⟨Quotient.exact, @Quotient.sound _ (regionSetoid C c) v w⟩
  · intro v w h g hg
    apply regionEquiv_sat c v w h g
    intro x k hk
    exact ⟨hnonneg g hg x k hk, (hmax x).2 ⟨g, hg, hk⟩⟩

end Cslib.Timed
