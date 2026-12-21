/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.HopfAlgebra.PolynomialLattice.Reduction
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

/-!
# Interleaved prime-power choices and their tensor tables
-/

noncomputable section
open PolynomialLattice Polynomial AddSubgroup
open scoped TensorProduct
namespace PolynomialLatticeTest
private def mask (p : Nat.Primes) (j : ℕ) : Bool := decide (p.val = 2 ∧ j = 0 ∨ p.val = 3 ∧ j = 1)
local notation "D" => denominator mask
private abbrev two : Nat.Primes := ⟨2, Nat.prime_two⟩
private abbrev three : Nat.Primes := ⟨3, Nat.prime_three⟩

private lemma compute (n : ℕ) : D n = ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
    p ^ mass p (bit mask p) n := by
  unfold denominator; congr 1; ext p
  simp only [Nat.mem_primeFactors, Nat.factorial_ne_zero, ne_eq, not_false_eq_true, and_true,
    Finset.mem_filter, Finset.mem_range]
  by_cases hp : p.Prime
  · simp [hp, hp.dvd_factorial]
  · simp [hp]

example : D 0 = 1 ∧ D 1 = 1 ∧ D 8 = 16 ∧ D 9 = 48 := by
  simp only [compute]; decide
example : productCoeff D 1 1 = 2 ∧ coproductCoeff D 1 1 = 1 := by
  simp only [productCoeff, coproductCoeff, compute]; decide
example : productCoeff D 2 2 = 1 ∧ coproductCoeff D 2 2 = 6 := by
  simp only [productCoeff, coproductCoeff, compute]; decide
-- Carries at two levels can annihilate *both* entries.
example : (productCoeff D 1 3 : ZMod 2) = 0 ∧ (coproductCoeff D 1 3 : ZMod 2) = 0 := by
  simp only [productCoeff, coproductCoeff, compute]; decide
example : chosen 2 (mask two) 1 3 = {1} ∧ chosen 2 (fun k => !mask two k) 1 3 = {2} := by decide
example : (productCoeff D 6 3 : ZMod 3) = 0 ∧ (coproductCoeff D 6 3 : ZMod 3) ≠ 0 := by
  simp only [productCoeff, coproductCoeff, compute]; decide
example : delta X = X + C X := delta_X
example : (generator (reciprocal D) 1).val * (generator (reciprocal D) 3).val =
    (2 : ℤ) • (generator (reciprocal D) 4).val := by
  convert marked_product (admissible mask) 1 3 using 2
  simp only [productCoeff, compute]; decide
example (p : Nat.Primes) (j : ℕ) : selection D p j = mask p j :=
  congrFun (congrFun (select_denom _) _) _
example : unitPart three (D 9) ≠ 0 := unitPart_ne _ (denom_pos ..)

-- A sequence can make every product integral but still fail the coproduct test in degree two.
private def thirds (n : ℕ) := 3 ^ (n / 2)
example : ∀ i j, thirds i * thirds j ∣ thirds (i+j) := by
  intro i j; unfold thirds; rw [← pow_add]; exact pow_dvd_pow _ (by omega)
example : ¬ Closed (reciprocal thirds) := by
  intro h; have hd := (reciprocal_closed (d := thirds) (fun _ => by unfold thirds; positivity)
    rfl rfl).mp h
  exact (by decide : ¬ thirds (1+1) ∣ (1+1).choose 1 * (thirds 1 * thirds 1)) (hd.coproduct 1 1)

example (f : lattice (reciprocal D)) : ∃! w, tensorComparison (lattice (reciprocal D)) w =
    delta f.val := unique_lift mask f
example (w : lattice (reciprocal D) ⊗[ℤ] lattice (reciprocal D))
    (hw : tensorComparison (lattice (reciprocal D)) w = delta (generator (reciprocal D) 4).val) :
    let b := monomialBasis (reciprocal D) (selected_ne mask)
    ((b.tensorProduct b).baseChange (ZMod 2)).repr (1 ⊗ₜ[ℤ] w) (1,3) = 0 := by
  intro b; have h := (tensor_tables mask two 1 3 4 w hw).2
  exact h.trans (by simp only [coproductCoeff, compute]; decide)
example (s t : Nat.Primes → ℕ → Bool) (p : Nat.Primes) (he : s p ≠ t p) :
    ¬ ∀ i j, ((productCoeff (denominator s) i j : ZMod p.val) ≠ 0 ↔
      (productCoeff (denominator t) i j : ZMod p.val) ≠ 0) := mt (same_product_pattern p s t).mpr he
example (n : ℕ) : denominator (fun _ _ => true) n = n.factorial := all_levels n
example (n : ℕ) : denominator (fun _ _ => false) n = 1 := no_levels n

end PolynomialLatticeTest
