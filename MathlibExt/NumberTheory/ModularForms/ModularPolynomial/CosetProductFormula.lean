/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`MathlibExt/NumberTheory/ModularForms/ModularPolynomial/SlashInvariant.lean` (this repository),
the private lemma `realL_aeval_jq`, which it uses for
`ModularCurve.mem_adjoin_jq_of_hasSum_of_slash_invariant`: the private lemma `realL_evalAtJ`
here is that lemma with integer instead of rational coefficients. `SlashInvariant.lean` is in turn
adapted from
`Theorems/Thm_ModularCurve_coeff_eq_zero_of_hasSum_of_slash_invariant.lean`,
`P2M/Sol/S_ModularCurve_coeff_eq_zero_of_hasSum_of_slash_invariant.lean`,
`Theorems/Thm_ModularCurve_exists_aeval_jq_sub_holomorphicAtInfty.lean`,
`P2M/Sol/S_ModularCurve_exists_aeval_jq_sub_holomorphicAtInfty.lean`,
`Theorems/Thm_ModularCurve_mem_adjoin_jq_of_hasSum_of_slash_invariant.lean`,
and
`P2M/Sol/S_ModularCurve_mem_adjoin_jq_of_hasSum_of_slash_invariant.lean`
(https://github.com/anthropics/fermats-last-theorem), compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.

`MathlibExt/NumberTheory/ModularForms/ModularPolynomial/Symmetry.lean` (this repository), the
proof of `ModularCurve.exists_phiIrreducible_evalSymm`: the opening of the proof of
`ModularCurve.ModularPolynomialData.map_eval₂_jFunction_eq_prod`, from the cyclotomic field and
its primitive `ℓ`-th root of unity to the modular polynomial data with descended coefficients,
repeats that proof's opening line for line. That proof is in turn adapted from
`Theorems/Thm_ModularCurve_exists_phiIrreducible_evalSymm.lean` and
`P2M/Sol/S_ModularCurve_exists_phiIrreducible_evalSymm.lean`
(https://github.com/anthropics/fermats-last-theorem), compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.

The upstream notice, as it appears in the headers of both `SlashInvariant.lean` and
`Symmetry.lean`, reads:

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

/-!
# The modular polynomial of prime level as a product over cosets

`ModularCurve.ModularPolynomialData.map_eval₂_jFunction_eq_prod`: for a prime `ℓ` and the
polynomial `Φ_ℓ` of modular polynomial data of level `ℓ` (defined on `q`-series),
`Φ_ℓ(j(τ), Y) = (Y − j(ℓτ)) ∏_{0 ≤ b < ℓ} (Y − j((τ + b)/ℓ))` for every `τ` in the upper
half-plane, for the analytic `j = E₄³/Δ`.

The proof takes the descended coefficients `c_k` of the coset product
(`ModularCurve.PhiGen.exists_phiGenDescends`), which are the coefficients of `Φ_ℓ(j_q, Y)`
(`ModularCurve.PhiGen.exists_modularPolynomialData_coeff_eq` and
`ModularCurve.ModularPolynomialData.eq_of_prime`) and the `q`-expansions of the coefficients of
the analytic coset product (`ModularCurve.PhiGen.PhiGenDescends.hasSum_cosetPoly_coeff`); an
integer polynomial in `j(τ)` has the `q`-expansion of the same polynomial in `j_q`, so the
coefficients agree.

## References

* A. V. Sutherland, *18.783 Elliptic Curves*, MIT OpenCourseWare, Fall 2025, Lecture 19, proof
  of Theorem 19.17, pp. 8–9 (cited as stated).
-/

@[expose] public section

open UpperHalfPlane Polynomial

namespace ModularCurve

/-- `P(j(τ))` has the `q`-expansion `P(j_q)`, for `P` an integer polynomial. -/
private theorem realL_evalAtJ (Q : Polynomial ℤ) :
    RealL 1 (coeffMap (Rat.castHom ℂ) (evalAtJ Q))
      (fun τ => (Q.map (Int.castRingHom ℂ)).eval (WLight.jFunction τ)) := by
  induction Q using Polynomial.induction_on with
  | C a =>
    refine (RealL.C 1 (a : ℂ)).congr ?_ fun τ => ?_
    · ext m
      simp [evalAtJ]
    · simp
  | add P Q hP hQ =>
    refine (hP.add hQ).congr ?_ fun τ => ?_
    · rw [map_add, map_add]
    · simp
  | monomial n a ih =>
    refine (ih.mul one_pos realL_jqC).congr ?_ fun τ => ?_
    · unfold jqC
      rw [← map_mul]
      congr 1
      simp [evalAtJ, pow_succ, mul_assoc]
    · simp [pow_succ, mul_assoc]

/-- **The modular polynomial of prime level as a product over cosets.** Let `ℓ` be a prime and
`Φ_ℓ ∈ ℤ[X][Y]` the polynomial of modular polynomial data of level `ℓ`
(`ModularCurve.ModularPolynomialData`: monic of degree `ℓ + 1` in `Y`, with
`Φ_ℓ(j_q(q), j_q(q^ℓ)) = 0` for the `q`-expansion `j_q` of `j`; unique for prime `ℓ` by
`ModularCurve.ModularPolynomialData.eq_of_prime`). Then for every `τ` in the upper half-plane,
with `j = E₄³/Δ` (`WLight.jFunction`),

`Φ_ℓ(j(τ), Y) = (Y − j(ℓτ)) ∏_{0 ≤ b < ℓ} (Y − j((τ + b)/ℓ))`

as polynomials in `Y` over `ℂ`, where `ℓτ` is `ModularForm.heckeDiagMatrix ℓ • τ` and
`(τ + b)/ℓ` is `ModularForm.heckeUpperMatrix ℓ b • τ`.

Source: A. V. Sutherland, *18.783 Elliptic Curves*, MIT OpenCourseWare, Fall 2025, Lecture 19,
proof of Theorem 19.17, pp. 8–9 (cited as stated). -/
theorem ModularPolynomialData.map_eval₂_jFunction_eq_prod (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (data : ModularPolynomialData ℓ) (τ : ℍ) :
    data.Φ.map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (WLight.jFunction τ)) =
      (X - C (WLight.jFunction (ModularForm.heckeDiagMatrix ℓ • τ))) *
        ∏ b : Fin ℓ, (X - C (WLight.jFunction (ModularForm.heckeUpperMatrix ℓ (b : ℕ) • τ))) := by
  have : NeZero ((ℓ : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr hℓ.out.ne_zero⟩
  have hcyc : IsCyclotomicExtension {ℓ} ℚ (CyclotomicField ℓ ℚ) :=
    CyclotomicField.isCyclotomicExtension (n := ℓ) (K := ℚ)
  have : FiniteDimensional ℚ (CyclotomicField ℓ ℚ) :=
    IsCyclotomicExtension.finiteDimensional {ℓ} ℚ (CyclotomicField ℓ ℚ)
  have : IsGalois ℚ (CyclotomicField ℓ ℚ) :=
    IsCyclotomicExtension.isGalois (S := {ℓ}) (K := ℚ) (L := CyclotomicField ℓ ℚ)
  obtain ⟨z, hz⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (CyclotomicField ℓ ℚ)
    (Set.mem_singleton ℓ) hℓ.out.ne_zero
  have hzu : IsUnit z := hz.isUnit hℓ.out.ne_zero
  have hζ : IsPrimitiveRoot ((hzu.unit : (CyclotomicField ℓ ℚ)ˣ) : CyclotomicField ℓ ℚ) ℓ := by
    rw [hzu.unit_spec]; exact hz
  have hζ1 : hzu.unit ^ ℓ = 1 := by
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, hζ.pow_eq_one, Units.val_one]
  obtain ⟨c, hc⟩ := PhiGen.exists_phiGenDescends ℓ hzu.unit hζ
  have hint : ∀ k, PhiGen.IntCoeffs (c k) := fun k => hc.intCoeffs hζ1 k
  have hmem : ∀ k, c k ∈ Algebra.adjoin ℚ {jq} :=
    fun k => PhiGen.mem_adjoin_jq_of_phiGenDescends ℓ hzu.unit hζ c hc k
  obtain ⟨data', hd'⟩ := PhiGen.exists_modularPolynomialData_coeff_eq hc hint hmem
  obtain rfl : data = data' := ModularPolynomialData.eq_of_prime ℓ data data'
  ext1
  refine DFunLike.ext _ _ fun k => ?_
  rw [Polynomial.coeff_map, Polynomial.coe_eval₂RingHom, ← Polynomial.eval_map]
  have h1 := PhiGen.PhiGenDescends.hasSum_cosetPoly_coeff ℓ hzu.unit hζ c hc k τ
  have h2 := realL_evalAtJ (data.Φ.coeff k) τ
  rw [hd' k] at h2
  refine h2.unique (h1.congr_fun fun m => ?_) |>.trans ?_
  · simp
  · simp [WLight.jFunction_apply]

end ModularCurve
