/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.UniformBoundModL
public import MathlibExt.NumberTheory.PrimeCounting.DirichletDensityArithmeticProgression
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Infinitely many primes with a place of degree one in a number field

* `MetaMathlibExt.DegreeOnePrimes.infinite_primes_surjective`: assuming Chebotarev, a number field
  has places of degree one above infinitely many primes.
* `MetaMathlibExt.DegreeOnePrimes.exists_roots_of_unity`: adjoining the `n`-th roots of unity.
-/

@[expose] public section

open NumberField Polynomial Filter Topology
open MetaMathlibExt.UniformBoundModL MetaMathlibExt.NumberTheory.PrimeCounting

namespace MetaMathlibExt.DegreeOnePrimes

local notation "GQ" => AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

/-- In a field `F` of characteristic `p`, with `p` prime, every `y` with `y ^ p = y` lies in the
image of `ZMod p → F`. -/
theorem mem_range_castHom_of_pow_eq {p : ℕ} [hp : Fact p.Prime] {F : Type*} [Field F] [CharP F p]
    {y : F} (h : y ^ p = y) : y ∈ Set.range (ZMod.castHom (dvd_refl p) F) := by
  classical
  by_contra hy
  set P : F[X] := X ^ p - X
  have hdeg : P.natDegree = p := natDegree_X_pow_sub_X hp.out.one_lt
  have hP0 : P ≠ 0 := fun h0 ↦ by
    rw [h0, natDegree_zero] at hdeg; exact hp.out.ne_zero hdeg.symm
  have hroot : ∀ z : F, z ^ p = z → z ∈ P.roots.toFinset := fun z hz ↦ by
    rw [Multiset.mem_toFinset, mem_roots hP0]; simp [P, hz]
  set R := insert y (Finset.univ.image (ZMod.castHom (dvd_refl p) F))
  have hR : R ⊆ P.roots.toFinset := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hroot _ h
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hz
      exact hroot _ (by rw [← map_pow, ZMod.pow_card])
  have hcard : R.card = p + 1 := by
    rw [Finset.card_insert_of_notMem (fun hmem ↦ hy (by
      obtain ⟨w, -, hw⟩ := Finset.mem_image.1 hmem; exact ⟨w, hw⟩)),
      Finset.card_image_of_injective _ (ZMod.castHom _ F).injective, Finset.card_univ, ZMod.card]
  have := (Finset.card_le_card hR).trans ((Multiset.toFinset_card_le _).trans (card_roots' P))
  omega

/-- Let `K` be a field over `ℚ` with `τ : K →ₐ[ℚ] ℚ̄`, `p` a prime, `𝔭` a maximal ideal of `ℤ̄` (the
integral closure of `ℤ` in `ℚ̄`) with `𝔭 ∩ ℤ = pℤ`, and `σ` an arithmetic Frobenius element at `𝔭`
with `σ (τ x) = τ x` for every `x ∈ K`. Then there is a surjective ring homomorphism
`𝓞 K → ℤ/pℤ`. -/
theorem exists_surjective_of_frob {K : Type*} [Field K] [Algebra ℚ K]
    (τ : K →ₐ[ℚ] AlgebraicClosure ℚ) {p : ℕ} (hp : p.Prime)
    (𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) (h𝔭 : 𝔭.IsMaximal)
    (hp𝔭 : 𝔭.under ℤ = Ideal.span {(p : ℤ)}) (σ : GQ) (hσ : IsArithFrobAt ℤ σ 𝔭)
    (hfix : ∀ x : K, σ (τ x) = τ x) : ∃ r : 𝓞 K →+* ZMod p, Function.Surjective r := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have := h𝔭
  let : Field (integralClosure ℤ (AlgebraicClosure ℚ) ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  let g : 𝓞 K →+* integralClosure ℤ (AlgebraicClosure ℚ) :=
    { toFun := fun x ↦ ⟨τ (x : K), x.2.map (τ.restrictScalars ℤ)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y ↦ Subtype.ext (by simp) }
  have hpF : (p : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ 𝔭 := by
    have h1 : (p : ℤ) ∈ 𝔭.under ℤ := hp𝔭 ▸ Ideal.mem_span_singleton_self _
    rw [Ideal.under, Ideal.mem_comap] at h1
    simpa using h1
  have : CharP (integralClosure ℤ (AlgebraicClosure ℚ) ⧸ 𝔭) p :=
    (CharP.charP_iff_prime_eq_zero hp).2 (by
      rw [← map_natCast (Ideal.Quotient.mk 𝔭), Ideal.Quotient.eq_zero_iff_mem]; exact hpF)
  set h : 𝓞 K →+* integralClosure ℤ (AlgebraicClosure ℚ) ⧸ 𝔭 := (Ideal.Quotient.mk 𝔭).comp g
  have hcard : Nat.card (ℤ ⧸ 𝔭.under ℤ) = p := by
    rw [hp𝔭, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  have hpow : ∀ x, h x ^ p = h x := fun x ↦ by
    have h1 := hσ (g x)
    have h2 : (MulSemiringAction.toAlgHom ℤ (integralClosure ℤ (AlgebraicClosure ℚ)) σ) (g x) =
        g x := Subtype.ext (hfix x)
    rw [h2, hcard] at h1
    change (Ideal.Quotient.mk 𝔭 (g x)) ^ p = Ideal.Quotient.mk 𝔭 (g x)
    rw [← map_pow]
    exact (Ideal.Quotient.eq.2 h1).symm
  have hmem : ∀ x, h x ∈
      (ZMod.castHom (dvd_refl p) (integralClosure ℤ (AlgebraicClosure ℚ) ⧸ 𝔭)).range := fun x ↦ by
    obtain ⟨z, hz⟩ := mem_range_castHom_of_pow_eq (y := h x) (by exact hpow x)
    exact ⟨z, hz⟩
  let e : ZMod p ≃+*
      (ZMod.castHom (dvd_refl p) (integralClosure ℤ (AlgebraicClosure ℚ) ⧸ 𝔭)).range :=
    RingEquiv.ofBijective (ZMod.castHom (dvd_refl p) _).rangeRestrict
      ⟨fun a b hab ↦ (ZMod.castHom (dvd_refl p) _).injective (congrArg Subtype.val hab),
        RingHom.rangeRestrict_surjective _⟩
  refine ⟨e.symm.toRingHom.comp (h.codRestrict _ hmem), fun z ↦ ⟨(z.val : 𝓞 K), ?_⟩⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- **Infinitely many primes have a place of degree one in a number field**, assuming the
Chebotarev density theorem in the form `UniformBoundModL.ChebotarevDensity`: for every
`φ : Gal(ℚ̄/ℚ) →* G` with open kernel, every subset `C ⊆ G` stable under conjugation and every
finite set `S` of natural numbers, `primeRatio (frobPrimes φ C S) s` tends to
`|C ∩ φ(Gal(ℚ̄/ℚ))| / |φ(Gal(ℚ̄/ℚ))|` as `s → 1⁺`, where `frobPrimes φ C S` is the set of `p ∉ S`
having an arithmetic Frobenius element `σ` at a maximal ideal of `ℤ̄` over `p` with `φ σ ∈ C`.
Under this hypothesis, for every number field `K` there are infinitely many primes `p` with a
surjective ring homomorphism `𝓞 K → ℤ/pℤ`, that is, with a place of `K` of degree one above `p`.

The proof is worked out here. Fix an embedding `τ : K → ℚ̄` and let `M` be the normal closure of
`τ(K)` in `ℚ̄`. Applied to the quotient map onto `Gal(ℚ̄/ℚ)` modulo the fixing subgroup of `M` and
to `C = {1}`, the hypothesis gives a positive limit for the primes with an arithmetic Frobenius
element fixing `M`, while for a finite set of primes the ratio tends to `0` because
`∑_p p^{-s} → ∞` as `s → 1⁺`; at such a prime the Frobenius condition `τ(x)^p ≡ τ(x)` makes the
residue map of `𝓞 K` land in `ℤ/pℤ` (`exists_surjective_of_frob`). The theorem does not say
that these primes split completely in `K`. -/
theorem infinite_primes_surjective (hCheb : ChebotarevDensity) (K : Type*) [Field K]
    [NumberField K] :
    {p : ℕ | p.Prime ∧ ∃ r : 𝓞 K →+* ZMod p, Function.Surjective r}.Infinite := by
  classical
  let τ : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  set E := τ.fieldRange
  have : FiniteDimensional ℚ E :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField τ).toLinearEquiv
  set Mx := IntermediateField.normalClosure ℚ E (AlgebraicClosure ℚ)
  have : FiniteDimensional ℚ Mx := normalClosure.is_finiteDimensional ℚ E _
  have : IsGalois ℚ Mx := { to_normal := normalClosure.normal ℚ E _ }
  have : IsGalois ℚ (AlgebraicClosure ℚ) := {}
  set N := Mx.fixingSubgroup
  have : N.Normal := IsGalois.fixingSubgroup_normal_of_isGalois Mx
  set φ := QuotientGroup.mk' N
  have hopen : IsOpen (φ.ker : Set GQ) := by
    rw [QuotientGroup.ker_mk']; exact Mx.fixingSubgroup_isOpen
  have hlim := hCheb φ hopen {1} (fun c hc g ↦ by simp_all) ∅
  have hfin : Finite (GQ ⧸ N) := Subgroup.quotient_finite_of_isOpen N Mx.fixingSubgroup_isOpen
  have hpos : (0 : ℝ) < (Nat.card ({1} ∩ Set.range φ : Set (GQ ⧸ N)) : ℝ) / Nat.card φ.range := by
    have h1 : ({1} ∩ Set.range φ : Set (GQ ⧸ N)) = {1} :=
      Set.inter_eq_left.2 (Set.singleton_subset_iff.2 ⟨1, map_one φ⟩)
    rw [h1, Nat.card_unique, Nat.cast_one]
    exact div_pos one_pos (by exact_mod_cast Nat.card_pos)
  -- every prime of `frobPrimes φ {1} ∅` has a place of degree one
  have hsub : frobPrimes φ {1} ∅ ⊆
      {p : ℕ | p.Prime ∧ ∃ r : 𝓞 K →+* ZMod p, Function.Surjective r} := by
    rintro p ⟨-, 𝔭, h𝔭, hp𝔭, σ, hσ, hφ⟩
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := hp𝔭 ▸ Ideal.IsMaximal.under ℤ 𝔭
    have hp0 : (p : ℤ) ≠ 0 := fun h0 ↦ by
      rw [h0, Ideal.span_singleton_eq_bot.2 rfl] at hmax
      exact Ring.ne_bot_of_isMaximal_of_not_isField hmax Int.not_isField rfl
    have hp : p.Prime := Nat.prime_iff_prime_int.2 ((Ideal.span_singleton_prime hp0).1 hmax.isPrime)
    have hσN : σ ∈ N := by
      rw [Set.mem_singleton_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hφ
      exact hφ
    refine ⟨hp, exists_surjective_of_frob τ hp 𝔭 h𝔭 hp𝔭 σ hσ fun x ↦ ?_⟩
    exact hσN ⟨τ x, IntermediateField.le_normalClosure E ⟨x, rfl⟩⟩
  -- a finite set of primes has density zero
  by_contra hD
  have hT : (frobPrimes φ {1} ∅).Finite := (Set.not_infinite.1 hD).subset hsub
  have : Finite (frobPrimes φ {1} ∅) := hT.to_subtype
  have : Finite {p : ℕ // p.Prime ∧ p ∈ frobPrimes φ {1} ∅} :=
    Finite.of_injective (fun p ↦ (⟨p.1, p.2.2⟩ : frobPrimes φ {1} ∅))
      fun a b hab ↦ Subtype.ext (congrArg (Subtype.val : frobPrimes φ {1} ∅ → ℕ) hab)
  have : Fintype {p : ℕ // p.Prime ∧ p ∈ frobPrimes φ {1} ∅} := Fintype.ofFinite _
  set B : ℝ := (Fintype.card {p : ℕ // p.Prime ∧ p ∈ frobPrimes φ {1} ∅} : ℝ)
  -- the denominator tends to infinity
  obtain ⟨hS, -⟩ := prime_sums_near_one
  obtain ⟨C, hC⟩ := hS.bound
  have h0 : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := ((continuous_sub_right (1 : ℝ)).tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 1))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_pos.2 (show (1 : ℝ) < x from hx)
  have hlog : Tendsto (fun s : ℝ ↦ Real.log (1 / (s - 1))) (𝓝[>] 1) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h0)
  have hden : Tendsto (fun s : ℝ ↦ ∑' p : {p : ℕ // p.Prime}, ((p : ℕ) : ℝ) ^ (-s)) (𝓝[>] 1)
      atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-C) hlog)
    filter_upwards [hC] with s hs
    rw [Real.norm_eq_abs, norm_one, mul_one] at hs
    linarith [(abs_le.1 hs).1]
  have hzero : Tendsto (primeRatio (frobPrimes φ {1} ∅)) (𝓝[>] 1) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := B)).div_atTop hden) ?_ ?_
    · filter_upwards [hden.eventually (eventually_gt_atTop 0)] with s hs
      exact div_nonneg (tsum_nonneg fun p ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hs.le
    · filter_upwards [hden.eventually (eventually_gt_atTop 0), self_mem_nhdsWithin] with s hs hs1
      have hs1 : (1 : ℝ) < s := hs1
      refine div_le_div_of_nonneg_right ?_ hs.le
      rw [tsum_fintype]
      calc ∑ p : {p : ℕ // p.Prime ∧ p ∈ frobPrimes φ {1} ∅}, ((p : ℕ) : ℝ) ^ (-s)
          ≤ ∑ _p : {p : ℕ // p.Prime ∧ p ∈ frobPrimes φ {1} ∅}, (1 : ℝ) :=
            Finset.sum_le_sum fun p _ ↦ Real.rpow_le_one_of_one_le_of_nonpos
              (by exact_mod_cast p.2.1.one_lt.le) (by linarith)
        _ = B := by simp [B]
  exact hpos.ne' (tendsto_nhds_unique hlim hzero)

/-- For a finite extension `K₀` of `ℚ` inside `ℂ` and `n > 0`, there is a finite extension `K` of
`ℚ` inside `ℂ` with `K₀ ≤ K` such that `X^n - 1` is a product of linear factors `X - ζ` over
`𝓞 K`. -/
theorem exists_roots_of_unity (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀] {n : ℕ}
    (hn : 0 < n) : ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ K₀ ≤ K ∧
      ∃ s : Multiset (𝓞 K), (X ^ n - 1 : (𝓞 K)[X]) = (s.map fun ζ ↦ X - C ζ).prod := by
  classical
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hζQ : IsIntegral ℚ ζ := ⟨X ^ n - 1, monic_X_pow_sub_C 1 hn.ne', by
    simp [eval₂_sub, hζ.pow_eq_one]⟩
  have := IntermediateField.adjoin.finiteDimensional hζQ
  refine ⟨K₀ ⊔ IntermediateField.adjoin ℚ {ζ}, IntermediateField.finiteDimensional_sup _ _,
    le_sup_left, ?_⟩
  set K := K₀ ⊔ IntermediateField.adjoin ℚ {ζ}
  have hmem : ζ ∈ K := le_sup_right (a := K₀) (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  have hint : IsIntegral ℤ (⟨ζ, hmem⟩ : K) := ⟨X ^ n - 1, monic_X_pow_sub_C 1 hn.ne', by
    apply Subtype.ext
    simp [eval₂_sub, hζ.pow_eq_one]⟩
  set ζK : 𝓞 K := ⟨⟨ζ, hmem⟩, hint⟩
  set f : 𝓞 K →+* ℂ := K.val.toRingHom.comp (algebraMap (𝓞 K) K)
  have hf : Function.Injective f := K.val.toRingHom.injective.comp
    (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hζK : IsPrimitiveRoot ζK n := IsPrimitiveRoot.of_map_of_injective (f := f) hζ hf
  refine ⟨(nthRootsFinset n (1 : 𝓞 K)).val, ?_⟩
  rw [X_pow_sub_one_eq_prod hn hζK, Finset.prod_eq_multiset_prod]

end MetaMathlibExt.DegreeOnePrimes
