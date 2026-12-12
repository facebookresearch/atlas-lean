/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

/-!
# Units of prime-power cyclotomic fields

## References

* J. S. Milne, *Algebraic Number Theory*, v3.08 (July 19, 2020), Proposition 6.7, p. 102
  (stated for prime powers greater than 2; its proof treats odd primes).
  https://www.jmilne.org/math/CourseNotes/ANT.pdf
-/

public section

open NumberField NumberField.Units NumberField.IsCMField Polynomial

namespace IsCyclotomicExtension.Rat

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {K : Type*} [Field K] [NumberField K]
  [hcycl : IsCyclotomicExtension {p ^ (k + 1)} ℚ K]

include hcycl

private theorem divides_sub_of_ratio [IsCMField K] {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (u : (𝓞 K)ˣ) : (hζ.toInteger - 1) * (hζ.toInteger + 1) ∣
      ((unitsMulComplexConjInv K u).val : 𝓞 K) - 1 := by
  let z := hζ.toInteger
  let η : (𝓞 K)ˣ := (hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne _)).unit
  have hη : η ∈ torsion K := (CommGroup.mem_torsion _).2 <| isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p ^ (k + 1), NeZero.pos _, by apply Units.ext; exact hζ.toInteger_isPrimitiveRoot.pow_eq_one⟩
  let c := (ringOfIntegersComplexConj K).toRingEquiv.toIntAlgEquiv
  have hz : c z = (↑(η⁻¹) : 𝓞 K) := congrArg Units.val (unitsComplexConj_torsion K ⟨η, hη⟩)
  have hprod : (z - c z) * z = (z - 1) * (z + 1) := by
    have h1 : c z * z = 1 := hz ▸ η.inv_val
    linear_combination -h1
  have hd : z - c z ∣ (u : 𝓞 K) - c u := by
    obtain ⟨f, hf⟩ := hζ.integralPowerBasis.exists_eq_aeval' (u : 𝓞 K)
    rw [hζ.integralPowerBasis_gen] at hf
    rw [hf, ← aeval_algHom_apply c]
    simpa only [eval_map_algebraMap] using sub_dvd_eval_sub z (c z) (f.map (algebraMap ℤ (𝓞 K)))
  have hdu : (z - 1) * (z + 1) ∣ (u : 𝓞 K) - c u := by
    rw [← hprod, (show IsUnit z from η.isUnit).mul_right_dvd]
    exact hd
  let v := unitsComplexConj K u
  let t := (unitsMulComplexConjInv K u).val
  have he : t * v = u := by simp [t, v, unitsMulComplexConjInv_apply]
  apply (v.isUnit.dvd_mul_right).mp
  change (z - 1) * (z + 1) ∣ ((t : 𝓞 K) - 1) * v
  rwa [sub_mul (↑t : 𝓞 K), one_mul, ← Units.val_mul, he]

private theorem index_eq_one [IsCMField K] : indexRealUnits K = 1 := by
  refine (indexRealUnits_eq_one_or_two K).resolve_right fun htwo ↦ ?_
  have hr := indexRealUnits_mul_eq K
  rw [htwo] at hr
  -- Index two would make the conjugation quotient surject onto all roots of unity.
  have hsurj : Function.Surjective (unitsMulComplexConjInv K) := by
    apply MonoidHom.range_eq_top.mp <| Subgroup.index_eq_one.mp ?_
    omega
  have hζ := zeta_spec (p ^ (k + 1)) ℚ K
  let z := hζ.toInteger
  have hprime : Prime (z - 1) := hζ.zeta_sub_one_prime
  by_cases hp : p = 2
  · let η : (𝓞 K)ˣ := (hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne _)).unit
    have hη : η ∈ torsion K := (CommGroup.mem_torsion _).2 <| isOfFinOrder_iff_pow_eq_one.mpr
      ⟨p ^ (k + 1), NeZero.pos _, by apply Units.ext; exact hζ.toInteger_isPrimitiveRoot.pow_eq_one⟩
    obtain ⟨u, hu⟩ := hsurj ⟨η, hη⟩
    have hd := divides_sub_of_ratio hζ u
    rw [hu] at hd
    change (z - 1) * (z + 1) ∣ z - 1 at hd
    have hunit : IsUnit (z + 1) := isUnit_iff_dvd_one.mpr
      ((mul_dvd_mul_iff_left hprime.ne_zero).mp (by simpa using hd))
    have h2 : z - 1 ∣ (2 : 𝓞 K) := by
      have h : z - 1 ∣ (p : 𝓞 K) := Ideal.mem_span_singleton.mp (p_mem_span_zeta_sub_one p k hζ)
      exact h.trans (by rw [hp]; rfl)
    exact hprime.not_isUnit (isUnit_of_dvd_unit (show z - 1 ∣ z + 1 by
      convert dvd_add (dvd_refl (z - 1)) h2 using 1; ring) hunit)
  · have hn : (-1 : (𝓞 K)ˣ) ∈ torsion K := (CommGroup.mem_torsion _).2 <|
      isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by simp⟩
    obtain ⟨u, hu⟩ := hsurj ⟨-1, hn⟩
    have hd := divides_sub_of_ratio hζ u
    rw [hu] at hd
    have h2 : z - 1 ∣ (-1 : 𝓞 K) - 1 := dvd_trans (dvd_mul_right _ _) hd
    apply hζ.toInteger_sub_one_not_dvd_two hp
    change z - 1 ∣ (2 : 𝓞 K)
    convert dvd_neg.mpr h2 using 1
    ring

/-- **Units of prime-power cyclotomic fields.** For a prime $p$ and $r\ge1$, every unit in the
ring of integers of $K=\mathbb Q(\zeta_{p^r})$ is a root of unity times the image of a unit of
the ring of integers of its maximal real subfield.

Source: J. S. Milne, *Algebraic Number Theory*, Proposition 6.7, p. 102 (states it for
$p^r > 2$); the source does not cover $p^r = 2$. -/
theorem exists_torsion_mul_realUnit (u : (𝓞 K)ˣ) :
    ∃ (ξ : torsion K) (v : (𝓞 (maximalRealSubfield K))ˣ),
      (u : 𝓞 K) = (ξ.val : 𝓞 K) * algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K) v := by
  by_cases h : 2 < p ^ (k + 1)
  · have : IsCMField K := isCMField K (S := {p ^ (k + 1)}) ⟨_, rfl, h⟩
    have ht := Subgroup.index_eq_one.mp (index_eq_one (p := p) (k := k) (K := K))
    obtain ⟨v, hv, ξ, hξ, he⟩ := Subgroup.mem_sup.mp (ht.ge (Subgroup.mem_top u))
    obtain ⟨w, hw⟩ := (mem_realUnits_iff K v).mp hv
    exact ⟨⟨ξ, hξ⟩, w, by rw [← he, Units.val_mul, hw, mul_comm]⟩
  · have hp := (Fact.out : p.Prime).two_le
    have h₂ : p ^ (k + 1) = 2 := by
      have hle : p ≤ p ^ (k + 1) := Nat.le_pow (by omega)
      omega
    have hr : Module.finrank ℤ (𝓞 K) = 1 := by
      rw [RingOfIntegers.rank, finrank (p ^ (k + 1)) K, h₂, Nat.totient_prime Nat.prime_two]
    let e := RingEquiv.ofBijective (algebraMap ℤ (𝓞 K))
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hr)
    have : Finite (𝓞 K)ˣ := Finite.of_injective (Units.mapEquiv e.symm.toMulEquiv)
      (Units.mapEquiv e.symm.toMulEquiv).injective
    exact ⟨⟨u, (CommGroup.mem_torsion _).2 (isOfFinOrder_of_finite _)⟩, 1, by simp⟩

end IsCyclotomicExtension.Rat
