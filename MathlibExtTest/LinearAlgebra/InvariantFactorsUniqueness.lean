/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.InvariantFactorsUniqueness
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.LinearAlgebra.InvariantFactors

open MathlibExt.LinearAlgebra.InvariantFactors

private def pair (a b : ℤ) (i : Fin 2) : ℤ := if i = 0 then a else b

private abbrev Presentation (r : ℕ) (a : Fin 2 → ℤ) :=
  (Fin r → ℤ) × (∀ i, ℤ ⧸ Ideal.span ({a i} : Set ℤ))

private theorem pair_chain {a b : ℤ} (h : a ∣ b) :
    ∀ i j : Fin 2, i ≤ j → pair a b i ∣ pair a b j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [pair]

private theorem pair_nonzero {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∀ i, pair a b i ≠ 0 := by
  intro i
  fin_cases i <;> simp_all [pair]

private theorem pair_nonunit {a b : ℤ} (ha : ¬IsUnit a) (hb : ¬IsUnit b) :
    ∀ i, ¬ IsUnit (pair a b i) := by
  intro i
  fin_cases i <;> simp_all [pair]

/-- The same two cyclic factors can be represented by negative generators of their ideals. -/
example : ∀ i : Fin 2, Associated (pair 2 8 i) (pair (-2) (-8) i) := by
  let e : Presentation 1 (pair 2 8) ≃ₗ[ℤ] Presentation 1 (pair (-2) (-8)) :=
    (LinearEquiv.refl ℤ _).prodCongr (LinearEquiv.piCongrRight fun i =>
      Submodule.quotEquivOfEq _ _ (by fin_cases i <;> simp [pair]))
  obtain ⟨_, h, ha⟩ := invariantFactors_unique (pair 2 8) (pair (-2) (-8))
    (pair_nonzero (by norm_num) (by norm_num)) (pair_nonzero (by norm_num) (by norm_num))
    (pair_nonunit (by norm_num [Int.isUnit_iff]) (by norm_num [Int.isUnit_iff]))
    (pair_nonunit (by norm_num [Int.isUnit_iff]) (by norm_num [Int.isUnit_iff]))
    (pair_chain (by norm_num)) (pair_chain (by norm_num)) (LinearEquiv.refl ℤ _) e
  cases h
  exact ha

/-- The two chains have the same product, but different powers of the prime `2`. -/
example : ¬ Nonempty (Presentation 0 (pair 2 8) ≃ₗ[ℤ] Presentation 0 (pair 4 4)) := by
  rintro ⟨e⟩
  obtain ⟨_, h, ha⟩ := invariantFactors_unique (pair 2 8) (pair 4 4)
    (pair_nonzero (by norm_num) (by norm_num)) (pair_nonzero (by norm_num) (by norm_num))
    (pair_nonunit (by norm_num [Int.isUnit_iff]) (by norm_num [Int.isUnit_iff]))
    (pair_nonunit (by norm_num [Int.isUnit_iff]) (by norm_num [Int.isUnit_iff]))
    (pair_chain (by norm_num)) (pair_chain dvd_rfl) (LinearEquiv.refl ℤ _) e
  cases h
  have hp := (ha 0).symm.dvd
  norm_num [pair] at hp

/-- With no cyclic factors over a field, changing the free rank is still impossible. -/
example : ¬ Nonempty ((Fin 1 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ)) := by
  rintro ⟨e⟩
  let a : Fin 0 → ℚ := Fin.elim0
  let withEmpty (n : ℕ) : (Fin n → ℚ) ≃ₗ[ℚ]
      ((Fin n → ℚ) × (∀ i, ℚ ⧸ Ideal.span ({a i} : Set ℚ))) :=
    let fst : ((Fin n → ℚ) × (∀ i, ℚ ⧸ Ideal.span ({a i} : Set ℚ))) →ₗ[ℚ] (Fin n → ℚ) :=
      LinearMap.fst ℚ _ _
    (LinearEquiv.ofBijective fst
      ⟨fun _ _ h => Prod.ext h (funext fun i => i.elim0), fun x => ⟨(x, 0), rfl⟩⟩).symm
  have h₀ (i : Fin 0) : a i ≠ 0 := i.elim0
  have h₁ (i : Fin 0) : ¬ IsUnit (a i) := i.elim0
  have hchain (i j : Fin 0) : i ≤ j → a i ∣ a j := i.elim0
  have h := (invariantFactors_unique a a h₀ h₀ h₁ h₁ hchain hchain (withEmpty 1)
    (e.trans (withEmpty 2))).1
  omega

end MathlibExtTest.LinearAlgebra.InvariantFactors
