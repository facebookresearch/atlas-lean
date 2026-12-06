/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`MathlibExt/NumberTheory/ModularForms/ModularPolynomial/Symmetry.lean` (this repository), the
proof of `ModularCurve.exists_phiIrreducible_evalSymm`: the opening of the proof of the private
`ModularCurve.map_evOver_Zζ`, from the cyclotomic field and its primitive `p`-th root of unity to
the modular polynomial data with descended coefficients, follows it closely. That proof is in
turn adapted from
`Theorems/Thm_ModularCurve_exists_phiIrreducible_evalSymm.lean` and
`P2M/Sol/S_ModularCurve_exists_phiIrreducible_evalSymm.lean`
(https://github.com/anthropics/fermats-last-theorem), compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, whose notice reads:

Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.

Adaptations copyright (c) Meta Platforms, Inc. and affiliates, under the
license in the root LICENSE file.
-/

module

public import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.Symmetry
public import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.Integrality
public import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.CosetProduct
public import MathlibExt.NumberTheory.ModularForms.JCoefficientBound
public import MathlibExt.RingTheory.LaurentSeries.PowExpChar

/-!
# The Kronecker congruence on `q`-expansions

For a prime `p`, let `j̄ ∈ 𝔽_p((q))` be the reduction modulo `p` of the integral `q`-expansion
`ModularCurve.jqInt` of `j`. Then `Φ_p(j̄, Y) = (Y - j̄^p)(Y^p - j̄)` in `𝔽_p((q))[Y]`
(`ModularCurve.ModularPolynomialData.map_eval₂_jqInt_zmod`).

With `t = q^{1/p}`, `Φ_p(j(t^p), Y) = (Y - j(t^{p²})) ∏_b (Y - j(ζ^b t))` holds over
`ℤ[ζ_p] = ℤ[x]/(1 + x + ⋯ + x^{p-1})`, transferred from the coset product over `ℚ(ζ_p)`
(`ModularCurve.PhiGen.splits_of_coeff_evalAtJ_eq`). Reducing along `x ↦ 1` sends every
`j(ζ^b t)` to `j̄(t)`, and Frobenius on Laurent series over `𝔽_p`
(`LaurentSeries.coeff_pow_expChar`) gives `j̄(t)^p = j̄(t^p)` and `j̄(t^{p²}) = j̄(t^p)^p`.

## References

* J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (22 March 2017), Theorem 6.1,
  p. 88, and the last paragraph of its proof, p. 90:
  `F(j(z), Y) ≡ (Y - j(z)^p)(Y^p - j(z)) (mod p)`.
-/

@[expose] public section

open Polynomial

namespace ModularCurve

/-- The Laurent expansion of the modular invariant `j` at infinity, with coefficients in `ℤ`. -/
noncomputable def jqInt : LaurentSeries ℤ :=
  HahnSeries.single (-1) 1 * HahnSeries.ofPowerSeries ℤ ℤ jNum

/-- Applying the inclusion `ℤ → ℚ` coefficientwise to the integral Laurent expansion of `j` gives
its rational Laurent expansion `jq`. -/
theorem coeffMap_jqInt : coeffMap (Int.castRingHom ℚ) jqInt = jq := by
  ext k
  rw [coeffMap_coeff, jqInt]
  have h := HahnSeries.coeff_single_mul_add (r := (1 : ℤ))
    (x := HahnSeries.ofPowerSeries ℤ ℤ jNum) (a := k + 1) (b := -1)
  rw [add_neg_cancel_right, one_mul] at h
  rw [h]
  by_cases hk : 0 ≤ k + 1
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hk
    rw [hn, HahnSeries.ofPowerSeries_apply_coeff]
    have : k = (n : ℤ) - 1 := by omega
    rw [this, coeff_jq_eq_coeff_jNum]
    rfl
  · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range,
      coeff_jq_of_lt (by omega)]
    · rfl
    · rintro ⟨m, hm⟩
      simp only [Nat.castOrderEmbedding_apply] at hm
      omega

/-- `ℤ[ζ_p]`, as `ℤ[x]/(1 + x + ⋯ + x^{p-1})`. -/
private abbrev Zζ (p : ℕ) := AdjoinRoot (cyclotomic p ℤ)

/-- The ring homomorphism `ℤ[ζ_p] → K` sending `x` to a primitive `p`-th root of unity `ζ`. -/
private noncomputable def toK {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) : Zζ p →+* K :=
  AdjoinRoot.lift (algebraMap ℤ K) ζ (by
    rw [eval₂_eq_eval_map, map_cyclotomic]; exact hζ.isRoot_cyclotomic hp.out.pos)

/-- In characteristic zero, the ring homomorphism `ℤ[ζ_p] → K` is injective. -/
private theorem toK_injective {K : Type*} [Field K] [CharZero K] (p : ℕ) [hp : Fact p.Prime]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) : Function.Injective (toK p hζ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using AdjoinRoot.induction_on with
  | ih g =>
    rw [toK, AdjoinRoot.lift_mk, ← aeval_def] at hx
    rw [AdjoinRoot.mk_eq_zero, cyclotomic_eq_minpoly hζ hp.out.pos]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hp.out.pos) hx

/-- The reduction `ℤ[ζ_p] → 𝔽_p` modulo `1 - ζ_p`, sending `x` to `1`. -/
private noncomputable def toZMod (p : ℕ) [hp : Fact p.Prime] : Zζ p →+* ZMod p :=
  AdjoinRoot.lift (Int.castRingHom (ZMod p)) 1 (by
    rw [eval₂_eq_eval_map, map_cyclotomic, eval_one_cyclotomic_prime, ZMod.natCast_self])

/-- The root `x` of `Φ_p` in `ℤ[ζ_p]`, as a unit. -/
private noncomputable def rootUnit (p : ℕ) [hp : Fact p.Prime] : (Zζ p)ˣ :=
  Units.mkOfMulEqOne (AdjoinRoot.root _) (AdjoinRoot.root _ ^ (p - 1)) (by
    rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
    have h := AdjoinRoot.mk_eq_zero.mpr (cyclotomic.dvd_X_pow_sub_one p ℤ)
    rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h
    exact h)

/-- The integral `q`-expansion of `j` over a ring `S`. -/
private noncomputable abbrev jqOver (S : Type*) [CommRing S] : LaurentSeries S :=
  coeffMap (Int.castRingHom S) jqInt

/-- Evaluation of integer polynomials at `j(t^p)` over `S`. -/
private noncomputable abbrev evOver (S : Type*) [CommRing S] (p : ℕ) [NeZero p] :
    ℤ[X] →+* LaurentSeries S :=
  eval₂RingHom (Int.castRingHom _) (qExpand S p (jqOver S))

/-- Over `ℤ[ζ_p]`: `Φ_p(j(t^p), Y) = (Y - j(t^{p²})) ∏_b (Y - j(ζ^b t))`. -/
private theorem map_evOver_Zζ (p : ℕ) [hp : Fact p.Prime] (data : ModularPolynomialData p) :
    data.Φ.map (evOver (Zζ p) p) = (X - C (qExpand (Zζ p) (p * p) (jqOver (Zζ p)))) *
      ∏ b : Fin p, (X - C (qTwist (rootUnit p ^ (b : ℕ)) (jqOver (Zζ p)))) := by
  have : NeZero ((p : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr hp.out.ne_zero⟩
  have hcyc : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension (n := p) (K := ℚ)
  have : FiniteDimensional ℚ (CyclotomicField p ℚ) :=
    IsCyclotomicExtension.finiteDimensional {p} ℚ (CyclotomicField p ℚ)
  have : IsGalois ℚ (CyclotomicField p ℚ) :=
    IsCyclotomicExtension.isGalois (S := {p}) (K := ℚ) (L := CyclotomicField p ℚ)
  obtain ⟨z, hz⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (CyclotomicField p ℚ)
    (Set.mem_singleton p) hp.out.ne_zero
  have hzu : IsUnit z := hz.isUnit hp.out.ne_zero
  have hζ : IsPrimitiveRoot ((hzu.unit : (CyclotomicField p ℚ)ˣ) : CyclotomicField p ℚ) p := by
    rw [hzu.unit_spec]; exact hz
  have hζ1 : hzu.unit ^ p = 1 := by
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, hζ.pow_eq_one, Units.val_one]
  obtain ⟨c, hc⟩ := PhiGen.exists_phiGenDescends p hzu.unit hζ
  have hint : ∀ k, PhiGen.IntCoeffs (c k) := fun k => hc.intCoeffs hζ1 k
  have hmem : ∀ k, c k ∈ Algebra.adjoin ℚ {jq} :=
    fun k => PhiGen.mem_adjoin_jq_of_phiGenDescends p hzu.unit hζ c hc k
  obtain ⟨data', hd'⟩ := PhiGen.exists_modularPolynomialData_coeff_eq hc hint hmem
  obtain rfl : data = data' := ModularPolynomialData.eq_of_prime p data data'
  have hsplit := PhiGen.splits_of_coeff_evalAtJ_eq hzu.unit hc data hd'
  set K := CyclotomicField p ℚ
  set ι := toK p hζ
  have hinj : Function.Injective (Polynomial.map (coeffMap ι)) :=
    Polynomial.map_injective _ (coeffMap_injective (toK_injective p hζ))
  have hjq : coeffMap ι (jqOver (Zζ p)) = coeffEmb K jq := by
    rw [coeffMap_coeffMap, ← coeffMap_jqInt, coeffEmb, coeffMap_coeffMap]
    rw [RingHom.ext_int (ι.comp (Int.castRingHom (Zζ p)))
      ((algebraMap ℚ K).comp (Int.castRingHom ℚ))]
  have hroot : Units.map ι.toMonoidHom (rootUnit p) = hzu.unit := by
    refine Units.ext ?_
    simp [rootUnit, ι, toK]
  apply hinj
  rw [Polynomial.map_map]
  have hev : (coeffMap ι).comp (evOver (Zζ p) p) =
      ((coeffEmb K).comp (qExpand ℚ p)).comp evalAtJ := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · exact RingHom.congr_fun (RingHom.ext_int (((coeffMap ι).comp (evOver (Zζ p) p)).comp C)
        ((((coeffEmb K).comp (qExpand ℚ p)).comp evalAtJ).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_X, evOver,
        coeffMap_qExpand, hjq, evalAtJ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X,
        coeffEmb_qExpand]
      rfl
  have htw : ∀ b : Fin p, coeffMap ι (qTwist (rootUnit p ^ (b : ℕ)) (jqOver (Zζ p))) =
      qTwist (hzu.unit ^ (b : ℕ)) (coeffEmb K jq) := fun b => by
    rw [coeffMap_qTwist ι _ (hzu.unit ^ (b : ℕ)) (by
      rw [← hroot, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow, Units.coe_map]
      rfl), hjq]
  rw [hev, hsplit, PhiGen.phiProd, Fin.prod_univ_succ, Polynomial.map_mul, Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, PhiGen.conj_zero,
    PhiGen.conj_succ, coeffMap_qExpand, hjq, htw]
  rfl

/-- Over `𝔽_p`, `j̄^p = j̄(q^p)`. -/
private theorem jqOver_ZMod_pow (p : ℕ) [hp : Fact p.Prime] :
    jqOver (ZMod p) ^ p = qExpand (ZMod p) p (jqOver (ZMod p)) := by
  ext n
  rw [LaurentSeries.coeff_pow_expChar, ZMod.frobenius_zmod, RingHom.id_apply]
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  by_cases hn : (p : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hn
    simp only [dvd_mul_right, ↓reduceIte, Int.mul_ediv_cancel_left _ hpz, qExpand_coeff_mul]
  · simp only [hn, ↓reduceIte, qExpand_coeff_of_not_dvd p _ hn]

/-- **The Kronecker congruence on `q`-expansions.** Let `p` be a prime, `Φ_p ∈ ℤ[X][Y]`,
monic in `Y` of degree `p + 1` with `Φ_p(j, j(q^p)) = 0` (the polynomial of
`ModularPolynomialData p`, unique for prime `p` by `ModularPolynomialData.eq_of_prime`), and
`j̄ ∈ 𝔽_p((q))` the reduction modulo `p` of the integral `q`-expansion of `j`. Then, in
`𝔽_p((q))[Y]`, `Φ_p(j̄, Y) = (Y - j̄^p)(Y^p - j̄)`.

Source: J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (22 March 2017),
Theorem 6.1, p. 88, and the last paragraph of its proof, p. 90. -/
theorem ModularPolynomialData.map_eval₂_jqInt_zmod (p : ℕ) [hp : Fact p.Prime]
    (data : ModularPolynomialData p) :
    data.Φ.map (eval₂RingHom (Int.castRingHom _) (coeffMap (Int.castRingHom (ZMod p)) jqInt)) =
      (X - C (coeffMap (Int.castRingHom (ZMod p)) jqInt ^ p)) *
        (X ^ p - C (coeffMap (Int.castRingHom (ZMod p)) jqInt)) := by
  set jF := jqOver (ZMod p)
  set ρ := toZMod p
  have hjF : coeffMap ρ (jqOver (Zζ p)) = jF := by
    rw [coeffMap_coeffMap, RingHom.ext_int (ρ.comp (Int.castRingHom (Zζ p)))
      (Int.castRingHom (ZMod p))]
  have htw : ∀ b : Fin p, coeffMap ρ (qTwist (rootUnit p ^ (b : ℕ)) (jqOver (Zζ p))) = jF :=
    fun b => by
      have hρ : ρ (rootUnit p : Zζ p) = 1 := by simp [rootUnit, ρ, toZMod]
      rw [coeffMap_qTwist ρ _ 1 (by
        rw [Units.val_pow_eq_pow_val, map_pow, hρ, one_pow, Units.val_one]), qTwist_one_apply,
        hjF]
  have h := congrArg (Polynomial.map (coeffMap ρ)) (map_evOver_Zζ p data)
  rw [Polynomial.map_map, Polynomial.map_mul, Polynomial.map_prod] at h
  have hev : (coeffMap ρ).comp (evOver (Zζ p) p) = (qExpand (ZMod p) p).comp
      (eval₂RingHom (Int.castRingHom _) jF) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · exact RingHom.congr_fun (RingHom.ext_int (((coeffMap ρ).comp (evOver (Zζ p) p)).comp C)
        (((qExpand (ZMod p) p).comp (eval₂RingHom (Int.castRingHom _) jF)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_X, evOver,
        coeffMap_qExpand, hjF]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, coeffMap_qExpand, hjF,
    htw, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hev] at h
  have : CharP (LaurentSeries (ZMod p)) p :=
    charP_of_injective_algebraMap (R := ZMod p) (A := LaurentSeries (ZMod p))
      (algebraMap (ZMod p) (LaurentSeries (ZMod p))).injective p
  rw [sub_pow_char, ← C_pow, jqOver_ZMod_pow, ← qExpand_qExpand, ← jqOver_ZMod_pow] at h
  rw [← Polynomial.map_map] at h
  apply Polynomial.map_injective _ (qExpand_injective (R := ZMod p) (N := p))
  rw [h]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_pow, jqOver_ZMod_pow]

end ModularCurve
