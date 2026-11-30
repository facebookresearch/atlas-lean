/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`MathlibExt/NumberTheory/ModularForms/ModularPolynomial/Symmetry.lean` (this repository), the
proof of `ModularCurve.exists_phiIrreducible_evalSymm`: the opening of the proof of
`ModularCurve.ModularPolynomialData.natDegree_eval_X_and_leadingCoeff`, from the cyclotomic field
and its primitive `p`-th root of unity to the modular polynomial data with descended coefficients,
follows it closely. That proof is in turn adapted from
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

/-!
# Leading term of the modular polynomial on the diagonal

For a prime `p`, `Φ_p(X, X)` has degree `2p` and leading coefficient `-1`
(`ModularCurve.ModularPolynomialData.natDegree_eval_X_and_leadingCoeff`).

With `t = q^{1/p}`, the coefficients of `Φ_p` map to `K((t))` so that `Φ_p` becomes the coset
product `∏ᵢ (Y - jᵢ)` (`ModularCurve.PhiGen.splits_of_coeff_evalAtJ_eq`), where `j₀ = j(t^{p²})` has
order `-p²` and `j_{b+1} = j(ζ^b t)` has order `-1`. At `Y = j(t^p)`, of order `-p`, the factor
`j(t^p) - j₀` has order `-p²` and leading coefficient `-1`, and each `j(t^p) - j_{b+1}` has order
`-p` and leading coefficient `1`, so `Φ_p(j, j)` has order `-2p²` in `t`, that is `-2p` in `q`,
with leading coefficient `-1`. Since `P(j) = P_d q^{-d} + ⋯` for `P ∈ ℤ[X]` of degree `d`
(`ModularCurve.coeff_aeval_jq_neg`), `Φ_p(X, X)` has degree `2p` and leading coefficient `-1`.

## References

* A. V. Sutherland, *18.783 Elliptic Curves*, MIT OpenCourseWare, Fall 2025, Lecture 20,
  Lemma 20.9 and its proof, p. 5 (cited as stated).
-/

@[expose] public section

open Polynomial

namespace ModularCurve

/-- A Laurent series whose coefficients vanish below `n` and equal `a ≠ 0` at `n` has order `n`
and leading coefficient `a`. -/
private theorem order_leadingCoeff_of_coeff {K : Type*} [Field K] {f : LaurentSeries K} {n : ℤ}
    {a : K} (ha : a ≠ 0) (hn : f.coeff n = a) (hlt : ∀ k < n, f.coeff k = 0) :
    f ≠ 0 ∧ f.order = n ∧ f.leadingCoeff = a := by
  have hf : f ≠ 0 := by rintro rfl; exact ha (by rw [← hn]; rfl)
  have hord : f.order = n := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (hn ▸ ha)) (not_lt.mp fun h => ?_)
    have := hlt _ h
    rw [← HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq_zero] at this
    exact hf this
  exact ⟨hf, hord, by rw [HahnSeries.leadingCoeff_eq, hord, hn]⟩

/-- Orders and leading coefficients of a finite product of nonzero Laurent series. -/
private theorem order_leadingCoeff_prod {K : Type*} [Field K] {ι : Type*} (s : Finset ι)
    (g : ι → LaurentSeries K) (hg : ∀ i ∈ s, g i ≠ 0) :
    (∏ i ∈ s, g i) ≠ 0 ∧ (∏ i ∈ s, g i).order = ∑ i ∈ s, (g i).order ∧
      (∏ i ∈ s, g i).leadingCoeff = ∏ i ∈ s, (g i).leadingCoeff := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨h0, h1, h2⟩ := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hgi := hg i (Finset.mem_insert_self i s)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨mul_ne_zero hgi h0, by rw [HahnSeries.order_mul hgi h0, h1],
      by rw [HahnSeries.leadingCoeff_mul, h2]⟩

/-- The lowest term of `qExpand N f` is the lowest term of `f`, at `N` times the exponent. -/
private theorem qExpand_coeff_low {K : Type*} [Field K] (N : ℕ) [NeZero N] {f : LaurentSeries K}
    {n : ℤ} (hlt : ∀ k < n, f.coeff k = 0) :
    (qExpand K N f).coeff (N * n) = f.coeff n ∧ ∀ k < N * n, (qExpand K N f).coeff k = 0 := by
  refine ⟨qExpand_coeff_mul N f n, fun k hk => ?_⟩
  by_cases hd : (N : ℤ) ∣ k
  · obtain ⟨m, rfl⟩ := hd
    rw [qExpand_coeff_mul]
    have hN : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    exact hlt m (lt_of_mul_lt_mul_left hk hN.le)
  · exact qExpand_coeff_of_not_dvd N f hd

/-- `j` in `K((q))`: coefficient `1` at `q⁻¹`, none below. -/
private theorem coeffEmb_jq_low (K : Type*) [Field K] [Algebra ℚ K] :
    (coeffEmb K jq).coeff (-1) = 1 ∧ ∀ k < -1, (coeffEmb K jq).coeff k = 0 :=
  ⟨PhiGen.coeff_coeffEmb_jq_neg_one K, fun k hk => by rw [coeffEmb_coeff, coeff_jq_of_lt hk,
    map_zero]⟩

/-- The value of `Φ_p(X, X)` in `K((t))`, `t = q^{1/p}`, has order `-2p²` and leading coefficient
`-1`. -/
private theorem order_psi_eval_X {K : Type*} [Field K] [Algebra ℚ K] (p : ℕ) [hp : Fact p.Prime]
    (ζ : Kˣ) (data : ModularPolynomialData p)
    (hsplit : data.Φ.map (((coeffEmb K).comp (qExpand ℚ p)).comp evalAtJ) =
      PhiGen.phiProd p (PhiGen.conj p ζ)) :
    let ψ := ((coeffEmb K).comp (qExpand ℚ p)).comp evalAtJ
    (ψ (data.Φ.eval X)).coeff (-(2 * (p : ℤ) * p)) = -1 ∧
      ∀ k < -(2 * (p : ℤ) * p), (ψ (data.Φ.eval X)).coeff k = 0 := by
  intro ψ
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
  set E := coeffEmb K jq
  obtain ⟨hE1, hElt⟩ := coeffEmb_jq_low K
  set J := qExpand K p E
  have hψX : ψ X = J := by
    simp only [ψ, RingHom.coe_comp, Function.comp_apply, evalAtJ, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, aeval_X, coeffEmb_qExpand, J, E]
  obtain ⟨hJ1, hJlt⟩ := qExpand_coeff_low (K := K) p hElt
  rw [hE1, mul_neg_one] at hJ1
  rw [mul_neg_one] at hJlt
  have hval : ψ (data.Φ.eval X) = ∏ i, (J - PhiGen.conj p ζ i) := by
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, hsplit, hψX, PhiGen.phiProd,
      Polynomial.eval_prod]
    simp
  -- the factor `i = 0`
  have hf0 : J - PhiGen.conj p ζ 0 ≠ 0 ∧ (J - PhiGen.conj p ζ 0).order = -((p : ℤ) * p) ∧
      (J - PhiGen.conj p ζ 0).leadingCoeff = -1 := by
    rw [PhiGen.conj_zero]
    obtain ⟨hC1, hClt⟩ := qExpand_coeff_low (K := K) (p * p) hElt
    push_cast at hC1 hClt
    rw [hE1, mul_neg_one] at hC1
    rw [mul_neg_one] at hClt
    have hlt : -((p : ℤ) * p) < -p := by nlinarith
    refine order_leadingCoeff_of_coeff (neg_ne_zero.mpr one_ne_zero) ?_ fun k hk => ?_
    · rw [HahnSeries.coeff_sub, hJlt _ hlt, hC1, zero_sub]
    · rw [HahnSeries.coeff_sub, hJlt _ (hk.trans hlt), hClt _ hk, sub_zero]
  -- the factors `i = b + 1`
  have hfs : ∀ b : Fin p, J - PhiGen.conj p ζ b.succ ≠ 0 ∧
      (J - PhiGen.conj p ζ b.succ).order = -p ∧ (J - PhiGen.conj p ζ b.succ).leadingCoeff = 1 := by
    intro b
    rw [PhiGen.conj_succ]
    have hlt : -(p : ℤ) < -1 := by omega
    refine order_leadingCoeff_of_coeff one_ne_zero ?_ fun k hk => ?_
    · rw [HahnSeries.coeff_sub, hJ1, qTwist_coeff, hElt _ hlt, mul_zero, sub_zero]
    · rw [HahnSeries.coeff_sub, hJlt _ hk, qTwist_coeff, hElt _ (hk.trans hlt), mul_zero,
        sub_zero]
  obtain ⟨hP0, hPo, hPl⟩ := order_leadingCoeff_prod Finset.univ
    (fun b : Fin p => J - PhiGen.conj p ζ b.succ) fun b _ => (hfs b).1
  simp only [fun b => (hfs b).2.1, fun b => (hfs b).2.2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_const_one, nsmul_eq_mul] at hPo hPl
  rw [hval, Fin.prod_univ_succ]
  have hord := HahnSeries.order_mul hf0.1 hP0
  have hlead := HahnSeries.leadingCoeff_mul (J - PhiGen.conj p ζ 0)
    (∏ b : Fin p, (J - PhiGen.conj p ζ b.succ))
  rw [hf0.2.1, hPo] at hord
  rw [hf0.2.2, hPl, mul_one] at hlead
  have htot : -((p : ℤ) * p) + (p : ℤ) * -p = -(2 * (p : ℤ) * p) := by ring
  rw [htot] at hord
  refine ⟨?_, fun k hk => HahnSeries.coeff_eq_zero_of_lt_order (hord ▸ hk)⟩
  rw [← hord, ← HahnSeries.leadingCoeff_eq, hlead]

/-- **Leading term of the modular polynomial on the diagonal.** Let `p` be a prime and
`Φ_p ∈ ℤ[X][Y]` the polynomial of modular polynomial data of level `p`
(`ModularCurve.ModularPolynomialData`, unique for prime `p`). Then `Φ_p(X, X) ∈ ℤ[X]` has degree
`2p` and leading coefficient `-1`, so `-Φ_p(X, X)` is monic.

Source: A. V. Sutherland, *18.783 Elliptic Curves*, MIT OpenCourseWare, Fall 2025, Lecture 20,
Lemma 20.9 and its proof, p. 5 (cited as stated). -/
theorem ModularPolynomialData.natDegree_eval_X_and_leadingCoeff (p : ℕ) [hp : Fact p.Prime]
    (data : ModularPolynomialData p) :
    (data.Φ.eval X).natDegree = 2 * p ∧ (data.Φ.eval X).leadingCoeff = -1 := by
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
  obtain ⟨hA, hB⟩ := order_psi_eval_X p hzu.unit data hsplit
  set P := data.Φ.eval X
  set K := CyclotomicField p ℚ
  -- the coefficients of `ψ P` at `t^{-pm}` for `m ≥ deg P`
  have hcoef : ∀ m : ℕ, P.natDegree ≤ m →
      ((((coeffEmb K).comp (qExpand ℚ p)).comp evalAtJ) P).coeff ((p : ℤ) * -(m : ℤ)) =
        algebraMap ℚ K (P.coeff m : ℚ) := by
    intro m hm
    simp only [RingHom.coe_comp, Function.comp_apply, coeffEmb_coeff, qExpand_coeff_mul]
    congr 1
    have : evalAtJ P = Polynomial.aeval jq (P.map (Int.castRingHom ℚ)) := by
      simp only [evalAtJ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_def, eval₂_map]
      congr 1
      exact RingHom.ext_int _ _
    rw [this, coeff_aeval_jq_neg _ ((natDegree_map_le).trans hm), coeff_map]
    simp
  have hinj : Function.Injective (fun n : ℤ => algebraMap ℚ K (n : ℚ)) :=
    (algebraMap ℚ K).injective.comp Int.cast_injective
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hd : P.natDegree ≤ 2 * p := by
    by_contra h
    rw [not_le] at h
    have hP : P ≠ 0 := by rintro hP; rw [hP, natDegree_zero] at h; omega
    have h1 := hcoef _ le_rfl
    have hlt : (p : ℤ) * -(P.natDegree : ℤ) < -(2 * (p : ℤ) * p) := by
      have : (2 * p : ℤ) < P.natDegree := by exact_mod_cast h
      nlinarith
    rw [hB _ hlt] at h1
    have : (P.coeff P.natDegree : ℤ) = 0 := hinj (by simpa using h1.symm)
    exact hP (leadingCoeff_eq_zero.mp this)
  have h2p : P.coeff (2 * p) = -1 := by
    have h1 := hcoef _ hd
    have he : (p : ℤ) * -((2 * p : ℕ) : ℤ) = -(2 * (p : ℤ) * p) := by push_cast; ring
    rw [he, hA] at h1
    exact hinj (by simpa using h1.symm)
  have hnat : P.natDegree = 2 * p :=
    le_antisymm hd (le_natDegree_of_ne_zero (by rw [h2p]; norm_num))
  exact ⟨hnat, by rw [leadingCoeff, hnat, h2p]⟩

end ModularCurve
