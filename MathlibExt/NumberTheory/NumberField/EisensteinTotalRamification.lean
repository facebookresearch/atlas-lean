/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-!
# Total ramification from a global Eisenstein generator

Saturation of the power order at the Eisenstein prime removes the local index obstruction
to Dedekind–Kummer. The reduced polynomial is a pure power of $X$; its sole factor has
degree one and occurs with multiplicity the degree of the field.

## References

* K. Conrad, *Totally ramified primes and Eisenstein polynomials*, Theorems 2.3 and 3.1,
  pp. 2 and 4, <https://kconrad.math.uconn.edu/blurbs/gradnumthy/totram.pdf>.
-/

namespace NumberField

open Polynomial _root_.Ideal KummerDedekind Module UniqueFactorizationMonoid
open scoped IntermediateField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

omit [NumberField K] in
private lemma coe_mem_order (θ z : 𝓞 K) : z ∈ Algebra.adjoin ℤ {θ} ↔
    (z : K) ∈ Algebra.adjoin ℤ {(θ : K)} := by
  let f := IsScalarTower.toAlgHom ℤ (𝓞 K) K
  have he := AlgHom.map_adjoin f ({θ} : Set (𝓞 K))
  rw [Set.image_singleton] at he
  change _ ↔ f z ∈ Algebra.adjoin ℤ {f θ}
  rw [← he, Subalgebra.mem_map]
  exact ⟨fun h ↦ ⟨z,h,rfl⟩, fun ⟨_,h,e⟩ ↦ (show _ = z from Subtype.ext e) ▸ h⟩

private lemma deg (θ : 𝓞 K) (b : PowerBasis ℚ K) (hb : b.gen = (θ : K)) :
    (minpoly ℤ θ).natDegree = finrank ℚ K := by
  have he := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ.isIntegral_coe
  rw [θ.minpoly_coe] at he
  rw [← (minpoly.monic (Algebra.IsIntegral.isIntegral θ)).natDegree_map (algebraMap ℤ ℚ),
    ← he]
  change (minpoly ℚ (θ : K)).natDegree = _
  rw [← hb, b.natDegree_minpoly, b.finrank]

private lemma coprime_exponent (θ : 𝓞 K) (b : PowerBasis ℚ K) (hb : b.gen = (θ : K))
    (hei : (minpoly ℤ θ).IsEisensteinAt (span {(p : ℤ)})) : ¬p ∣ RingOfIntegers.exponent θ := by
  let A := Algebra.adjoin ℤ {θ}
  let J := conductor ℤ θ
  let E := RingOfIntegers.exponent θ
  have hmem (d : ℕ) : (d : 𝓞 K) ∈ J ↔ E ∣ d := by
    simpa only [Int.cast_natCast, Int.natCast_dvd_natCast, J, E, RingOfIntegers.exponent] using
      (Int.cast_mem_ideal_iff (I := J) (d := (d : ℤ)))
  have hfin : A.toSubmodule.toAddSubgroup.FiniteIndex := by
    rw [AddSubgroup.finiteIndex_iff_finite_quotient]
    apply (Submodule.finiteQuotient_iff A.toSubmodule).mpr
    let c := Algebra.adjoin.powerBasis' (Algebra.IsIntegral.isIntegral (R := ℤ) θ)
    change finrank ℤ A = _
    rw [c.finrank, RingOfIntegers.rank]; exact deg θ b hb
  have hi : A.toSubmodule.toAddSubgroup.index ≠ 0 := AddSubgroup.finiteIndex_iff.mp hfin
  have hd : E ∣ A.toSubmodule.toAddSubgroup.index := by
    apply (hmem _).mp; apply mem_conductor_iff.mpr; intro x
    rw [← nsmul_eq_mul]; exact A.toSubmodule.toAddSubgroup.nsmul_index_mem x
  have hpos : 0 < E := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hi)
  have hp := (Fact.out : p.Prime)
  rintro ⟨d,hd⟩; change E = p*d at hd
  have hs : (E : 𝓞 K) ∈ J := (hmem E).mpr dvd_rfl
  have ht : (d : 𝓞 K) ∈ J := by
    apply mem_conductor_iff.mpr; intro z; apply (coe_mem_order θ _).mpr
    rw [← hb]; apply mem_adjoin_of_smul_prime_smul_of_minpoly_isEisensteinAt (B := b)
      (Nat.prime_iff_prime_int.mp hp) (hb ▸ θ.isIntegral_coe) ((d*z : 𝓞 K).isIntegral_coe)
    · have h := (coe_mem_order θ _).mp ((mem_conductor_iff.mp hs) z)
      rw [hb, hd] at *; simpa [zsmul_eq_mul, mul_assoc] using h
    · rwa [hb, θ.minpoly_coe]
  have hdpos : d ≠ 0 := by intro h; rw [h, mul_zero] at hd; omega
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hdpos) ((hmem d).mp ht)
  nlinarith [hp.two_le, Nat.pos_of_ne_zero hdpos]

/-- **Total ramification at a global Eisenstein prime.** If an algebraic integer $\theta$
generates the number field $K$ over $\mathbb Q$ and its minimal polynomial is Eisenstein at
$p$, there is a unique prime above $p$. Its ramification index is $[K:\mathbb Q]$ and its
residue degree is one. It is not necessary that $\theta$ generate the entire ring of integers.

Source: K. Conrad, *Totally ramified primes and Eisenstein polynomials*, Theorems 2.3 and 3.1,
pp. 2 and 4, <https://kconrad.math.uconn.edu/blurbs/gradnumthy/totram.pdf>. -/
public theorem total_ramification_of_eisenstein_generator (θ : 𝓞 K)
    (hg : ℚ⟮(θ : K)⟯ = ⊤) (hei : (minpoly ℤ θ).IsEisensteinAt (span {(p : ℤ)})) :
    ∃ P : (span {(p : ℤ)}).primesOver (𝓞 K), (∀ Q, Q = P) ∧
      P.val.ramificationIdx ℤ = finrank ℚ K ∧ P.val.inertiaDeg ℤ = 1 := by
  classical
  let b := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (R := ℚ) (θ : K))
    (IntermediateField.adjoin_eq_top_iff.mp hg)
  have hb : b.gen = (θ : K) := rfl
  have hd := deg θ b hb
  let n := (minpoly ℤ θ).natDegree
  have hn : n ≠ 0 := (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral θ)).ne'
  have hm : (minpoly ℤ θ).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral θ)
  have hred : (minpoly ℤ θ).map (Int.castRingHom (ZMod p)) = X^n := by
    ext i; rw [coeff_map, coeff_X_pow]
    rcases lt_trichotomy i n with hi | rfl | hi
    · rw [ite_eq_right hi.ne]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
        (mem_span_singleton.mp (hei.mem hi))
    · simp [n, coeff_natDegree, hm.leadingCoeff]
    · rw [coeff_eq_zero_of_natDegree_lt hi, map_zero, ite_eq_right hi.ne']
  have hfactor (Q : (ZMod p)[X]) : Q ∈ RingOfIntegers.monicFactorsMod θ p ↔ Q = X := by
    rw [RingOfIntegers.monicFactorsMod, hred, Multiset.mem_toFinset,
      (irreducible_X (R := ZMod p)).normalizedFactors_pow]
    simp [Multiset.mem_replicate, hn, monic_X.normalize_eq_self]
  let E := Ideal.primesOverSpanEquivMonicFactorsMod (coprime_exponent θ b hb hei)
  let Q : RingOfIntegers.monicFactorsMod θ p := ⟨X, (hfactor X).mpr rfl⟩
  refine ⟨E.symm Q, fun P ↦ E.injective ?_, ?_, ?_⟩
  · rw [E.apply_symm_apply]; exact Subtype.ext ((hfactor _).mp (E P).prop)
  · rw [Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply', hred]
    exact (multiplicity_pow_self_of_prime prime_X n).trans hd
  · rw [Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply']; exact natDegree_X

end NumberField
