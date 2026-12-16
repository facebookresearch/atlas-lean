/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Data.Finset.Basic

/-!
# Gaps of a set of positions on a circle

The positions `0..N-1` are arranged on a circle, position `N - 1` followed by position `0`. A
finite set `U` of positions cuts the circle into gaps. Two positions are in a common gap when one of
the two arcs between them contains no point of `U` (`Sg`). This is an equivalence relation on the
positions outside `U`.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

/-- The positions `x` and `z` are in a common gap of `U`: one of the two arcs between them contains
no point of `U`. -/
def Sg (U : Finset ℕ) (x z : ℕ) : Prop :=
  (∀ u ∈ U, ¬ (min x z < u ∧ u < max x z)) ∨ (∀ u ∈ U, ¬ (u < min x z ∨ max x z < u))

theorem Sg.refl (U : Finset ℕ) (x : ℕ) : Sg U x x := by
  left
  intro u _
  omega

theorem Sg.symm {U : Finset ℕ} {x z : ℕ} (h : Sg U x z) : Sg U z x := by
  unfold Sg at *
  rwa [min_comm, max_comm]

theorem Sg.trans {U : Finset ℕ} {x y z : ℕ} (hx : x ∉ U) (hy : y ∉ U) (hz : z ∉ U)
    (h1 : Sg U x y) (h2 : Sg U y z) : Sg U x z := by
  by_contra hne
  unfold Sg at hne
  push Not at hne
  obtain ⟨⟨u1, hu1, hb1⟩, ⟨u2, hu2, hb2⟩⟩ := hne
  have hu1x : u1 ≠ x := fun e => hx (e ▸ hu1)
  have hu1y : u1 ≠ y := fun e => hy (e ▸ hu1)
  have hu1z : u1 ≠ z := fun e => hz (e ▸ hu1)
  have hu2x : u2 ≠ x := fun e => hx (e ▸ hu2)
  have hu2y : u2 ≠ y := fun e => hy (e ▸ hu2)
  have hu2z : u2 ≠ z := fun e => hz (e ▸ hu2)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  all_goals
    have a1 := h1 u1 hu1
    have a2 := h1 u2 hu2
    have b1 := h2 u1 hu1
    have b2 := h2 u2 hu2
    omega

/-- The position `x` lies strictly between `a` and `b`: on the arc from `a` to `b` that does not
wrap around. -/
def In (a b x : ℕ) : Prop := min a b < x ∧ x < max a b

/-- The position `x` lies outside the interval between `a` and `b`: on the arc that wraps around. -/
def Out (a b x : ℕ) : Prop := x < min a b ∨ max a b < x

theorem sg_iff (U : Finset ℕ) (x z : ℕ) :
    Sg U x z ↔ (∀ u ∈ U, ¬ In x z u) ∨ (∀ u ∈ U, ¬ Out x z u) := Iff.rfl

/-- Two points of different gaps: both arcs between them contain a point of `U`. -/
theorem not_sg_iff (U : Finset ℕ) (x z : ℕ) :
    ¬ Sg U x z ↔ (∃ u ∈ U, In x z u) ∧ (∃ u ∈ U, Out x z u) := by
  rw [sg_iff]
  push Not
  rfl

/-- Of the two ends of an interval, exactly one lies between two further points when one of the
latter lies in the interval and one outside. -/
theorem in_out_dich {u1 u2 v z : ℕ} (a1 : In v z u1) (a2 : Out v z u2) (hv : v ≠ u2)
    (hz : z ≠ u2) : (In u1 u2 v ∧ ¬ In u1 u2 z) ∨ (In u1 u2 z ∧ ¬ In u1 u2 v) := by
  unfold In Out at *; omega

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
