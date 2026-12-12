/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.Basic
import MathlibExt.Combinatorics.Additive.WeightedDavenportPrimeAvoiding

open MetaMathlibExt

-- In `ZMod 6` the weight set is `{1, 3, 5}`. The sequence `[1]` has no allowed zero sum.
example : ∀ a : Fin 6,
    (a : ℕ) ∈ (Finset.Icc 1 5).filter (fun w => ¬ 2 ∣ w) → (a : ℕ) • (1 : ZMod 6) ≠ 0 :=
  by decide

-- Every pair in `ZMod 6` has a zero sum on one of its three nonempty supports.
example :
    let A := (Finset.Icc 1 5).filter (fun w => ¬ 2 ∣ w)
    ∀ x y : ZMod 6,
      (∃ a : Fin 6, (a : ℕ) ∈ A ∧ (a : ℕ) • x = 0) ∨
      (∃ a : Fin 6, (a : ℕ) ∈ A ∧ (a : ℕ) • y = 0) ∨
      (∃ a b : Fin 6, (a : ℕ) ∈ A ∧ (b : ℕ) ∈ A ∧ (a : ℕ) • x + (b : ℕ) • y = 0) :=
  by decide

-- With a higher valuation, neither singleton nor the full support of `[1, 2]` vanishes.
example :
    let A := (Finset.Icc 1 11).filter (fun w => ¬ 2 ∣ w)
    ∀ a b : Fin 12, (a : ℕ) ∈ A → (b : ℕ) ∈ A →
      (a : ℕ) • (1 : ZMod 12) ≠ 0 ∧ (b : ℕ) • (2 : ZMod 12) ≠ 0 ∧
      (a : ℕ) • (1 : ZMod 12) + (b : ℕ) • (2 : ZMod 12) ≠ 0 :=
  by decide

example : weightedDavenport ((Finset.Icc 1 5).filter (fun a => ¬ 2 ∣ a)) (ZMod 6) = 2 := by
  have hval : padicValNat 2 6 = 1 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  simpa [hval] using weightedDavenport_zmod_not_dvd_prime 6 2 Nat.prime_two (by decide) (by decide)
