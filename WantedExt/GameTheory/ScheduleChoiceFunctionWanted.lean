/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Set.Image
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace WantedExt.GameTheory.ScheduleChoiceFunctionWanted

open scoped BigOperators

structure Predicates (n : ℕ) (b : Fin n → ℝ) (hb : 0 ≤ b) (B : Set (Fin n → ℝ))
    (C : (Fin n → ℝ) → (Fin n → ℝ)) where
  box : Set (Fin n → ℝ)
  box_eq : box = Set.Icc 0 b
  IsDomain : Prop
  domain_iff : IsDomain ↔
    B ⊆ box ∧
      (∀ x y, x ∈ B → y ∈ B → x ⊔ y ∈ B) ∧
      (∀ x y, x ∈ B → y ∈ B → x ⊓ y ∈ B)
  IsChoiceFun : Prop
  choice_iff : IsChoiceFun ↔
    (∀ x, x ∈ B → C x ∈ B) ∧ (∀ x, x ∈ B → C x ≤ x)
  acceptable : Set (Fin n → ℝ)
  acceptable_eq : acceptable = C '' B
  IsConsistent : Prop
  consistent_iff : IsConsistent ↔
    ∀ x, x ∈ B → ∀ y, y ∈ B → C x ≤ y → y ≤ x → C y = C x
  IsPersistent : Prop
  persistent_iff : IsPersistent ↔
    ∀ x, x ∈ B → ∀ y, y ∈ B → y ≤ x → C x ⊓ y ≤ C y
  IsSubadditive : Prop
  subadditive_iff : IsSubadditive ↔
    ∀ x, x ∈ B → ∀ y, y ∈ B → C (x ⊔ y) ≤ C x ⊔ y
  IsStationary : Prop
  stationary_iff : IsStationary ↔
    ∀ x, x ∈ B → ∀ y, y ∈ B → C (x ⊔ y) = C (C x ⊔ y)
  RevealedPreferred : (Fin n → ℝ) → (Fin n → ℝ) → Prop
  preferred_iff : ∀ x y,
    RevealedPreferred x y ↔
      x ∈ acceptable ∧ y ∈ acceptable ∧ C (x ⊔ y) = x
  RevealedStrict : (Fin n → ℝ) → (Fin n → ℝ) → Prop
  strict_iff : ∀ x y,
    RevealedStrict x y ↔
      x ∈ acceptable ∧ y ∈ acceptable ∧ C (x ⊔ y) = x ∧ x ≠ y
  size : (Fin n → ℝ) → ℝ
  size_eq : ∀ x, size x = ∑ i, x i

/-- **Schedule choice functions and revealed preference.** Fix `n` items and an upper bound
`b : Fin n → ℝ` with `0 ≤ b`. The box `box = Set.Icc 0 b` is the set of schedules, ordered
componentwise with pointwise maximum `⊔` and minimum `⊓`. A domain `B` is a subset of the box
closed under `⊔` and `⊓`. A choice function `C` maps `B` to `B` with `C x ≤ x` on `B`; its range
`acceptable = C '' B` is the set of acceptable schedules. For `x, y ∈ B`: `C` is consistent if
`C x ≤ y` and `y ≤ x` imply `C y = C x`; persistent if `y ≤ x` implies `C x ⊓ y ≤ C y`;
subadditive if `C (x ⊔ y) ≤ C x ⊔ y`; stationary if `C (x ⊔ y) = C (C x ⊔ y)`. Revealed
preference and its strict part compare acceptable schedules via `C (x ⊔ y) = x`, the strict part
adding `x ≠ y`. The size of `x` is `∑ i, x i`.

Membership `x, y ∈ B` (respectively `∈ acceptable`) is made explicit in every quantifier.
`C` is a total function whose restriction to `B` is the choice map.

Source: Ahmet Alkan and David Gale, "Stable schedule matching under revealed preference",
Journal of Economic Theory 112 (2003), 289–306, Section 2, the choice functions and
Section 2.1, https://doi.org/10.1016/S0022-0531(03)00096-6. -/
def_wanted scheduleChoiceFunction (n : ℕ) (b : Fin n → ℝ) (hb : 0 ≤ b)
    (B : Set (Fin n → ℝ)) (C : (Fin n → ℝ) → (Fin n → ℝ)) :
    Predicates n b hb B C

end WantedExt.GameTheory.ScheduleChoiceFunctionWanted
