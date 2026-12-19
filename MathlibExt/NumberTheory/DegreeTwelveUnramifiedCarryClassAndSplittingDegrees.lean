/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# A carry cocycle for the unramified extension of degree twelve
-/

namespace LocalReciprocity
private instance carryFivePrime : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

private abbrev K :=
  ℚ_[5]

private abbrev G :=
  ZMod 12

private def carry (x y : G) : ℕ :=
  (x.val + y.val) / 12

private lemma carryLaw :
    (∀ i : G, carry i 0 = 0 ∧ carry 0 i = 0) ∧
      (∀ i j k : G, carry i j + carry (i + j) k = carry j k + carry i (j + k)) ∧
        ∀ i : G, (∑ h : G, carry h i) = i.val :=
  by decide +kernel

private noncomputable def parameter (u : ℤ_[5]ˣ) : Kˣ :=
  Units.mk0 ((5 : K) ^ 8 * (u.val : K))
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (PadicInt.coe_ne_zero.mpr u.ne_zero))

private lemma value (u : ℤ_[5]ˣ) : Padic.valuation ((parameter u) : K) = 8 := by
  have n := PadicInt.isUnit_iff.mp u.isUnit; change ‖(u.val : K)‖ = 1 at n
  rw [Padic.norm_eq_zpow_neg_valuation (PadicInt.coe_ne_zero.mpr u.ne_zero), ←
    zpow_zero (5 : ℝ)] at n
  have v :=
    zpow_right_injective₀ (by norm_num : (0 : ℝ) < 5) (by norm_num : (5 : ℝ) ≠ 1) n
  have five : (5 : K).valuation = 1 := Padic.valuation_p
  change Padic.valuation ((5 : K) ^ 8 * (u.val : K)) = 8
  rw [Padic.valuation_mul (pow_ne_zero _ (by norm_num))
      (PadicInt.coe_ne_zero.mpr u.ne_zero),
    Padic.valuation_pow, five]
  omega

private lemma cochains {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (F : Multiplicative G ≃* (L ≃ₐ[K] L)) (a : Kˣ) :
    let σ (i : G) := F (Multiplicative.ofAdd i)
    let c (i j : G) : L := algebraMap K L ((a : K) ^ carry i j)
    (∀ i, c i 0 = 1 ∧ c 0 i = 1) ∧
      (∀ i j k, c i j * c (i + j) k = σ i (c j k) * c i (j + k)) ∧
        (∀ i : G, (∏ h : G, c h i) = algebraMap K L ((a : K) ^ i.val)) ∧
          ∀ (b : G → Lˣ) (i : G),
            (∏ h : G, (c h i * σ h ((b i) : L) * (b h : L) / (b (h + i) : L))) =
              algebraMap K L (((a : K) ^ i.val) * Algebra.norm K ((b i) : L)) := by
  intro σ c; have normed (i) : c i 0 = 1 ∧ c 0 i = 1 := by simp [c, carryLaw.1 i]
  have sums (i : G) : (∏ h : G, c h i) = algebraMap K L ((a : K) ^ i.val) := by
    simp only [c, ← map_prod, Finset.prod_pow_eq_pow_sum, carryLaw.2.2]
  refine ⟨normed, ?_, sums, ?_⟩
  · intro i j k; dsimp only [c]
    rw [(σ i).commutes, ← map_mul, ← map_mul, ← pow_add, ← pow_add, carryLaw.2.1]
  intro b i; let e : G ≃ (L ≃ₐ[K] L) := Multiplicative.ofAdd.trans F.toEquiv
  have norms : (∏ h : G, σ h ((b i) : L)) = algebraMap K L (Algebra.norm K (b i : L)) := by
    rw [Algebra.norm_eq_prod_automorphisms]
    exact e.prod_comp (fun h : L ≃ₐ[K] L => h (b i))
  have tele : (∏ h : G, (b (h + i) : L)) = ∏ h : G, (b h : L) :=
    Equiv.prod_comp (Equiv.addRight i) (fun h : G => (b h : L))
  have nz : (∏ h : G, (b h : L)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => Units.ne_zero _)
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, tele,
    sums, norms, map_mul, mul_div_cancel_right₀ _ nz]

private lemma normClasses (u : ℤ_[5]ˣ) (N : Subgroup Kˣ)
    (comp : ∀ x : Kˣ, x ∈ N ↔ (12 : ℤ) ∣ Padic.valuation (x : K)) :
    let a := parameter u
    orderOf (QuotientGroup.mk' N a) = 3 ∧
      (∀ n : ℕ, a ^ n ∈ N ↔ 3 ∣ n) ∧
        ∀ i : G, Padic.valuation ((a : K) ^ i.val) = 8 * (i.val : ℤ) := by
  intro a
  have powVal (n : ℕ) : Padic.valuation ((a : K) ^ n) = 8 * (n : ℤ) := by
    rw [Padic.valuation_pow, value, mul_comm]
  have test (n : ℕ) : a ^ n ∈ N ↔ 3 ∣ n := by
    rw [comp]
    change (12 : ℤ) ∣ Padic.valuation ((a : K) ^ n) ↔ _; rw [powVal]; omega
  have o (n : ℕ) : (QuotientGroup.mk' N a) ^ n = 1 ↔ 3 ∣ n := by
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact test n
  refine
    ⟨orderOf_eq_prime ((o 3).mpr (by decide)) (fun e => ?_), test, fun i => powVal i.val⟩
  have h : 3 ∣ 1 := (o 1).mp (by simp [e]); omega

private lemma invTest (d : ℕ) :
    ((↑((d : ℚ) * (8 / 12)) : AddCircle (1 : ℚ)) = 0) ↔ 3 ∣ d := by
  rw [AddCircle.coe_eq_zero_iff]; constructor
  · rintro ⟨n, h⟩; rw [zsmul_eq_mul, mul_one] at h
    have e : (3 : ℤ) * n = 2 * d := by
      exact_mod_cast (show (3 : ℚ) * n = 2 * d by linarith)
    have dv : (3 : ℤ) ∣ (d : ℤ) := ⟨(d : ℤ) - n, by omega⟩; exact_mod_cast dv
  · rintro ⟨m, rfl⟩; exact ⟨2 * (m : ℤ), by rw [zsmul_eq_mul, mul_one]; push_cast; ring⟩

/-- **A degree-twelve carry cocycle with splitting degree three.** In the unramified
cyclic extension of degree twelve of the five-adic field, index the automorphisms
by powers of arithmetic Frobenius. Take the crossed-product parameter to be five
to the eighth power times any integral unit. Use the normalized positive-carry
convention: a carry contributes the parameter, and no carry contributes one.
The cocycle identity holds. Multiplying down the column indexed by $i$ produces
the $i$-th power of the parameter, of valuation $8i$. Multiplying the cocycle by
a coboundary changes the column product by the norm of the cochain value at $i$:
the translated factors in the other argument cancel.

Assume the unramified norm criterion (norms have precisely the valuations divisible
by twelve), the positive invariant normalization (parameter valuation divided by
twelve modulo one), and the local base-change rule multiplying the invariant by
the extension degree. Then the parameter has order three modulo norms and invariant
$2/3$ modulo one. An unramified base change of degree $d$ splits the class exactly
when three divides $d$. For any local base change of ramification index $e$ and
residue degree $f$, the criterion is three dividing $ef$.

Source: Kiran S. Kedlaya, [*Notes on class field theory*](https://kskedlaya.org/cft/sec_explicit-rec.html#sec_explicit-rec-4),
§4.5, “An explicit cocycle via periodicity” and “From a cocycle to reciprocity”.
The parameter and its order and splitting computations are a specialization; the positive carry
fixes the sign convention. -/
public theorem degree_twelve_unramified_carry_class_and_splitting_degrees :
    let _carryUnramifiedPublicPrime : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∀ u : ℤ_[5]ˣ,
      ∃ a : ℚ_[5]ˣ,
        (a : ℚ_[5]) = 5 ^ 8 * (u.val : ℚ_[5]) ∧
          Padic.valuation (a : ℚ_[5]) = 8 ∧
            (∀ (L : Type) [Field L] [Algebra ℚ_[5] L] [FiniteDimensional ℚ_[5] L]
                [IsGalois ℚ_[5] L] (F : Multiplicative (ZMod 12) ≃* (L ≃ₐ[ℚ_[5]] L)),
                let σ (i : ZMod 12) := F (Multiplicative.ofAdd i)
                let c (i j : ZMod 12) : L :=
                  algebraMap ℚ_[5] L ((a : ℚ_[5]) ^ ((i.val + j.val) / 12))
                (∀ i, c i 0 = 1 ∧ c 0 i = 1) ∧
                  (∀ i j k, c i j * c (i + j) k = σ i (c j k) * c i (j + k)) ∧
                    (∀ i : ZMod 12,
                        (∏ h : ZMod 12, c h i) =
                          algebraMap ℚ_[5] L ((a : ℚ_[5]) ^ i.val)) ∧
                      ∀ (b : ZMod 12 → Lˣ) (i : ZMod 12),
                        (∏ h : ZMod 12,
                            c h i * σ h ((b i) : L) * (b h : L) / (b (h + i) : L)) =
                          algebraMap ℚ_[5] L
                            (((a : ℚ_[5]) ^ i.val) * Algebra.norm ℚ_[5] ((b i) : L))) ∧
              (∀ N : Subgroup ℚ_[5]ˣ,
                  (∀ x : ℚ_[5]ˣ, x ∈ N ↔ (12 : ℤ) ∣ Padic.valuation (x : ℚ_[5])) →
                    orderOf (QuotientGroup.mk' N a) = 3 ∧
                      (∀ n : ℕ, a ^ n ∈ N ↔ 3 ∣ n) ∧
                        ∀ i : ZMod 12,
                          Padic.valuation ((a : ℚ_[5]) ^ i.val) = 8 * (i.val : ℤ)) ∧
                let inv (d : ℕ) : AddCircle (1 : ℚ) :=
                  ↑((d : ℚ) * (Padic.valuation (a : ℚ_[5]) : ℚ) / 12)
                inv 1 = ↑(2 / 3 : ℚ) ∧
                  (∀ d : ℕ, inv d = 0 ↔ 3 ∣ d) ∧
                    (∀ e f : ℕ, inv (e * f) = 0 ↔ 3 ∣ e * f) := by
  intro _ u; let a := parameter u
  refine ⟨a, rfl, value u, fun _ _ _ _ _ F => cochains F a, normClasses u, ?_⟩; intro inv
  have eq (d : ℕ) : inv d = (↑((d : ℚ) * (8 / 12)) : AddCircle (1 : ℚ)) := by
    dsimp [inv, a]; rw [value]; congr 1; push_cast; ring
  refine ⟨?_, fun d => (eq d) ▸ invTest d, fun e f => (eq (e * f)) ▸ invTest (e * f)⟩
  rw [eq]; norm_num


end LocalReciprocity
