/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PairingPrimaryKernel
public import Mathlib.Topology.Instances.AddCircle.Defs

@[expose] public section

/-- Consumer with the binders of the statement. -/
private theorem exactStatement {M N T : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup T] (P : M →+ N →+ T) (hM : IsAddTorsion M)
    (hp : ∀ p : ℕ, p.Prime → ∀ a : M, (∃ k : ℕ, p ^ k • a = 0) →
      (∀ a' : N, (∃ k : ℕ, p ^ k • a' = 0) → P a a' = 0) →
      ∀ n : ℕ, ∃ y : M, (∃ k : ℕ, p ^ k • y = 0) ∧ p ^ n • y = a) :
    ∀ a : M, (∀ a' : N, P a a' = 0) → ∀ n : ℕ, 0 < n → ∃ y : M, n • y = a :=
  AddMonoidHom.divisible_of_leftKernel_of_primary P hM hp

/-- The case of pairings with values in `ℚ/ℤ`, as for the Cassels–Tate pairing. -/
example {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : M →+ N →+ AddCircle (1 : ℚ)) (hM : IsAddTorsion M)
    (hp : ∀ p : ℕ, p.Prime → ∀ a : M, (∃ k : ℕ, p ^ k • a = 0) →
      (∀ a' : N, (∃ k : ℕ, p ^ k • a' = 0) → P a a' = 0) →
      ∀ n : ℕ, ∃ y : M, (∃ k : ℕ, p ^ k • y = 0) ∧ p ^ n • y = a)
    (a : M) (ha : ∀ a' : N, P a a' = 0) : ∃ y : M, 6 • y = a :=
  AddMonoidHom.divisible_of_leftKernel_of_primary P hM hp a ha 6 (by decide)

/-- The torsion hypothesis cannot be dropped: in `ℤ` the only primary element is `0`, so the
primary hypothesis holds for every pairing on `ℤ` (the zero pairing has all of `ℤ` as its left
kernel), yet `1` is not divisible by `2`. -/
example :
    (∀ p : ℕ, p.Prime → ∀ a : ℤ, (∃ k : ℕ, p ^ k • a = 0) →
      ∀ n : ℕ, ∃ y : ℤ, (∃ k : ℕ, p ^ k • y = 0) ∧ p ^ n • y = a) ∧
    ¬ ∃ y : ℤ, 2 • y = 1 := by
  refine ⟨fun p hp a ⟨k, hk⟩ n => ⟨0, ⟨0, by simp⟩, ?_⟩, ?_⟩
  · have ha : a = 0 := by simpa [hp.ne_zero] using hk
    simp [ha]
  · rintro ⟨y, hy⟩
    rw [two_nsmul] at hy
    omega
