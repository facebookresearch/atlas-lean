/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.PolynomialLattice.Parameters
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Complementary carry coefficients and their reductions
-/

public section
open Finset
namespace PolynomialLattice

@[expose]
def productCoeff (d : ℕ → ℕ) (i j : ℕ) := d (i + j) / (d i * d j)
@[expose]
def coproductCoeff (d : ℕ → ℕ) (i j : ℕ) := (i + j).choose i * (d i * d j) / d (i + j)
variable {d : ℕ → ℕ} (h : Admissible d) (i j : ℕ)
include h
lemma product_spec : productCoeff d i j * (d i * d j) = d (i + j) :=
  Nat.div_mul_cancel (h.product i j)
lemma coproduct_spec : coproductCoeff d i j * d (i + j) = (i + j).choose i * (d i * d j) :=
  Nat.div_mul_cancel (h.coproduct i j)
lemma product_pos : 0 < productCoeff d i j :=
  Nat.div_pos (Nat.le_of_dvd (h.pos _) (h.product ..)) (mul_pos (h.pos i) (h.pos j))
lemma coproduct_pos : 0 < coproductCoeff d i j := Nat.div_pos
  (Nat.le_of_dvd (mul_pos (Nat.choose_pos (by omega)) (mul_pos (h.pos i) (h.pos j)))
    (h.coproduct ..))
  (h.pos _)
lemma coeff_pair : productCoeff d i j * coproductCoeff d i j = (i + j).choose i := by
  apply Nat.eq_of_mul_eq_mul_right (mul_pos (h.pos i) (h.pos j))
  rw [Nat.mul_comm (productCoeff ..), Nat.mul_assoc, product_spec h, coproduct_spec h]

omit h
variable (s : Nat.Primes → ℕ → Bool) (p : Nat.Primes)
local notation "D" => denominator s
lemma product_val : (productCoeff D i j).factorization p = (chosen p (s p) i j).card := by
  have e := congrArg (fun k : ℕ => k.factorization p) (product_spec (admissible s) i j)
  simp only [Nat.factorization_mul (product_pos (admissible s) ..).ne'
    (mul_pos (denom_pos s i) (denom_pos s j)).ne', Nat.factorization_mul (denom_pos s i).ne'
      (denom_pos s j).ne', Finsupp.coe_add, Pi.add_apply, valuation s p.property] at e
  change (productCoeff D i j).factorization p + (mass p (s p) i + mass p (s p) j) =
    mass p (s p) (i + j) at e
  rw [mass_add p.property (s p) i j] at e; omega

lemma coproduct_val : (coproductCoeff D i j).factorization p =
    (chosen p (fun k => !(s p k)) i j).card := by
  have e := congrArg (fun k : ℕ => k.factorization p) (coeff_pair (admissible s) i j)
  simp only [Nat.factorization_mul (product_pos (admissible s) ..).ne'
    (coproduct_pos (admissible s) ..).ne', Finsupp.coe_add, Pi.add_apply, product_val,
    ← count_carries p.property] at e
  have t := Finset.card_filter_add_card_filter_not (s := carries p i j)
    (p := fun k => s p (k - 1) = true)
  simp only [chosen, Bool.not_eq_true', Bool.not_eq_true] at *; omega

/-- **Multiplication and comultiplication modulo a prime have complementary carry tests.**
In the marked basis of the selected lattice, the product coefficient at $(i,j)$ is nonzero
modulo $p$ exactly when addition of $i,j$ has no selected $p$-carry. The coproduct coefficient
at the same split is nonzero exactly when it has no unselected $p$-carry.

Source: Derived here for the reduction question posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 16, printed p. 292. -/
lemma residue_tests : ((productCoeff D i j : ZMod p.val) ≠ 0 ↔ chosen p (s p) i j = ∅) ∧
    ((coproductCoeff D i j : ZMod p.val) ≠ 0 ↔ chosen p (fun k => !(s p k)) i j = ∅) := by
  have test (a : ℕ) (ha : 0 < a) (T : Finset ℕ) (he : a.factorization p = T.card) :
      (a : ZMod p.val) ≠ 0 ↔ T = ∅ := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff, p.property.dvd_iff_one_le_factorization ha.ne', he,
      ← Finset.card_eq_zero]; omega
  exact ⟨test _ (product_pos (admissible s) ..) _ (product_val i j s p),
    test _ (coproduct_pos (admissible s) ..) _ (coproduct_val i j s p)⟩

end PolynomialLattice
