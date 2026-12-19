/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupKnapsack
import Mathlib.Algebra.Group.Hom.Basic

/-!
# Bounded exponents for group knapsack with periodic bases

If each base has a supplied positive period, reduce its exponent modulo that period.
This keeps the original bases and product order, even in a noncommutative or infinite group.
The resulting witness ranges over the finite product of the residue sets.
-/

public section

namespace GroupKnapsack

variable {G : Type*} [Group G] {n : ℕ}

/-- Reducing an integer exponent modulo a positive period gives a bounded natural power
of the same element. The period need not be the least positive one. -/
theorem zpow_eq_pow_residue {g : G} {d : ℕ} (hd : 0 < d) (hperiod : g ^ d = 1) (z : ℤ) :
    ∃ k : Fin d, g ^ z = g ^ k.val := by
  have hdInt : 0 < (d : ℤ) := Int.ofNat_lt.mpr hd
  let k := (z % (d : ℤ)).toNat
  have hk : (k : ℤ) = z % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z hdInt.ne')
  have hkLt : k < d := Int.ofNat_lt.mp (hk ▸ Int.emod_lt_of_pos z hdInt)
  refine ⟨⟨k, hkLt⟩, ?_⟩
  calc
    g ^ z = g ^ (z % (d : ℤ) + d * (z / d)) :=
      congrArg (fun a : ℤ => g ^ a) (Int.emod_add_mul_ediv z d).symm
    _ = g ^ (z % (d : ℤ)) := by
      rw [zpow_add, zpow_mul, zpow_natCast, hperiod, one_zpow, mul_one]
    _ = g ^ k := by rw [← hk, zpow_natCast]

/-- On bases with supplied positive periods, integer knapsack is equivalent to finding
one residue per original position, without changing the order or introducing inverse bases. -/
theorem intSolvable_iff_bounded_periods (bases : Fin n → G) (target : G)
    (period : Fin n → ℕ) (hpos : ∀ i, 0 < period i) (hpow : ∀ i, bases i ^ period i = 1) :
    IntSolvable bases target ↔ ∃ x : (i : Fin n) → Fin (period i),
      (List.ofFn fun i => bases i ^ (x i).val).prod = target := by
  constructor
  · rintro ⟨x, hx⟩
    have h (i : Fin n) := zpow_eq_pow_residue (hpos i) (hpow i) (x i)
    let y (i : Fin n) := (h i).choose
    have hp : (fun i => bases i ^ x i) = (fun i => bases i ^ (y i).val) :=
      funext fun i => (h i).choose_spec
    exact ⟨y, (congrArg (fun f : Fin n → G => (List.ofFn f).prod) hp).symm.trans hx⟩
  · rintro ⟨x, hx⟩
    refine ⟨fun i => ((x i).val : ℤ), ?_⟩
    simpa only [zpow_natCast] using hx

/-- Under the same positive-period hypotheses, integer and natural knapsack are equivalent
on the original bases. -/
theorem intSolvable_iff_natSolvable_of_periods (bases : Fin n → G) (target : G)
    (period : Fin n → ℕ) (hpos : ∀ i, 0 < period i) (hpow : ∀ i, bases i ^ period i = 1) :
    IntSolvable bases target ↔ NatSolvable bases target := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (intSolvable_iff_bounded_periods bases target period hpos hpow).mp h
    exact ⟨fun i => (x i).val, hx⟩
  · rintro ⟨x, hx⟩
    refine ⟨fun i => (x i : ℤ), ?_⟩
    simpa only [zpow_natCast] using hx

end GroupKnapsack
