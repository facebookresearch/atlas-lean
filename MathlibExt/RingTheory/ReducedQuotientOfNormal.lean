/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SerreCriterionReduced
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Localization.Submodule
import MathlibExt.RingTheory.Depth.FiniteLocalHom
import MathlibExt.RingTheory.Depth.QuotSMulTop
import MathlibExt.RingTheory.SerreNormalityCriterion

/-!
# Reducedness of a principal quotient of a normal domain

Let `A` be a noetherian domain and `ϖ ∈ A` nonzero, such that `A` is normal at every prime
containing `ϖ` and `ϖ` generates the maximal ideal of `A_P` at every minimal prime `P` over `ϖ`.
Then `A ⧸ (ϖ)` is reduced.

By Serre's criterion for reducedness it suffices to check `(R₀)` and `(S₁)` on `A ⧸ (ϖ)`. At a
prime over `P`, the localization is `A_P ⧸ ϖ A_P`, of depth `depth A_P - 1 ≥ min 2 (dim A_P) - 1`
as `A_P` is normal, and of dimension at most `dim A_P - 1`; this gives `(S₁)`. At a minimal prime
it is `A_P` modulo its maximal ideal, a field, which gives `(R₀)`.

## Main results

* `isReduced_quotient_span_singleton_of_isIntegrallyClosed`
-/

@[expose] public section

open IsLocalRing Pointwise

universe u

variable {A : Type u} [CommRing A]

-- The ideal `x • ⊤` of `A` is the principal ideal of `x`.
private theorem smul_top_eq_span_singleton (x : A) :
    (x • (⊤ : Submodule A A)) = Ideal.span {x} := by
  rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]

-- The localization of `A ⧸ (ϖ)` at a prime `q` is `A_P ⧸ ϖ A_P`, for `P` the preimage of `q`.
private noncomputable def localizationQuotientEquiv (ϖ : A) (q : Ideal (A ⧸ Ideal.span {ϖ}))
    [q.IsPrime] :
    Localization.AtPrime q ≃+*
      Localization.AtPrime (q.comap (Ideal.Quotient.mk (Ideal.span {ϖ}))) ⧸
        Ideal.span {(algebraMap A
          (Localization.AtPrime (q.comap (Ideal.Quotient.mk (Ideal.span {ϖ})))) ϖ)} := by
  set P := q.comap (Ideal.Quotient.mk (Ideal.span {ϖ}))
  have hsub : Algebra.algebraMapSubmonoid (A ⧸ Ideal.span {ϖ}) P.primeCompl = q.primeCompl := by
    ext b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    constructor
    · rintro ⟨a', ha', h⟩
      rw [← h]
      exact ha'
    · intro hb
      exact ⟨a, hb, rfl⟩
  have : IsLocalization q.primeCompl
      (Localization.AtPrime P ⧸ Ideal.map (algebraMap A (Localization.AtPrime P))
        (Ideal.span {ϖ})) := by
    rw [← hsub]
    infer_instance
  have hmap : Ideal.map (algebraMap A (Localization.AtPrime P)) (Ideal.span {ϖ}) =
      Ideal.span {(algebraMap A (Localization.AtPrime P) ϖ)} := by
    rw [Ideal.map_span, Set.image_singleton]
  exact (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) _).toRingEquiv.trans
    (Ideal.quotEquivOfEq hmap)

-- `(S₁)` from `(S₂)` and the drop in dimension.
private theorem min_one_le_sub_one {d : ℕ∞} {D dq : WithBot ℕ∞} (hS2 : min 2 D ≤ (d : WithBot ℕ∞))
    (hdim : dq + 1 ≤ D) : min 1 dq ≤ ((d - 1 : ℕ∞) : WithBot ℕ∞) := by
  by_cases h : dq ≤ 0
  · exact (min_le_right _ _).trans (h.trans (WithBot.coe_le_coe.mpr (by simp)))
  · have h1 : 1 ≤ dq := by
      induction dq using WithBot.recBotCoe with
      | bot => exact absurd bot_le h
      | coe n =>
        have hn : n ≠ 0 := fun hn => h (by simp [hn])
        exact WithBot.coe_le_coe.mpr (Order.one_le_iff_ne_zero.mpr hn)
    have h2 : (2 : WithBot ℕ∞) ≤ D := by
      calc (2 : WithBot ℕ∞) = 1 + 1 := one_add_one_eq_two.symm
        _ ≤ dq + 1 := by gcongr
        _ ≤ D := hdim
    have hd : (2 : ℕ∞) ≤ d := by
      have := (min_eq_left h2) ▸ hS2
      exact WithBot.coe_le_coe.mp this
    have : (1 : ℕ∞) ≤ d - 1 := by
      induction d using ENat.recTopCoe with
      | top => simp
      | coe n =>
        have : 2 ≤ n := by exact_mod_cast hd
        exact_mod_cast (by omega : 1 ≤ n - 1)
    exact (min_le_left _ _).trans (WithBot.coe_le_coe.mpr this)

variable [IsDomain A] [IsNoetherianRing A]

omit [IsNoetherianRing A] in
-- The image of `ϖ` in `A_P` is nonzero.
private theorem algebraMap_ne_zero {ϖ : A} (hϖ : ϖ ≠ 0) (P : Ideal A) [P.IsPrime] :
    algebraMap A (Localization.AtPrime P) ϖ ≠ 0 := fun h =>
  hϖ (IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
    (h.trans (map_zero _).symm))

omit [IsDomain A] [IsNoetherianRing A] in
-- A prime of `A ⧸ (ϖ)` pulls back to a prime containing `ϖ`.
private theorem mem_comap_mk (ϖ : A) (q : Ideal (A ⧸ Ideal.span {ϖ})) :
    ϖ ∈ q.comap (Ideal.Quotient.mk (Ideal.span {ϖ})) := by
  rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self ϖ)]
  exact q.zero_mem

omit [IsDomain A] [IsNoetherianRing A] in
-- `A_P ⧸ ϖ A_P` is a local ring.
private theorem isLocalRing_quotient (ϖ : A) (q : Ideal (A ⧸ Ideal.span {ϖ})) [q.IsPrime] :
    IsLocalRing (Localization.AtPrime (q.comap (Ideal.Quotient.mk (Ideal.span {ϖ}))) ⧸
      Ideal.span {(algebraMap A
        (Localization.AtPrime (q.comap (Ideal.Quotient.mk (Ideal.span {ϖ})))) ϖ)}) :=
  have : Nontrivial (Localization.AtPrime (q.comap (Ideal.Quotient.mk (Ideal.span {ϖ}))) ⧸
      Ideal.span {(algebraMap A
        (Localization.AtPrime (q.comap (Ideal.Quotient.mk (Ideal.span {ϖ})))) ϖ)}) :=
    (localizationQuotientEquiv ϖ q).symm.toEquiv.nontrivial
  IsLocalRing.of_surjective' (localizationQuotientEquiv ϖ q).toRingHom
    (localizationQuotientEquiv ϖ q).surjective

omit [IsDomain A] [IsNoetherianRing A] in
-- `(R₀)`: at a minimal prime of `A ⧸ (ϖ)` the localization is a field.
private theorem isRegularLocalRing_of_height_eq_zero {ϖ : A}
    (hunif : ∀ (P : Ideal A) [P.IsPrime], P ∈ (Ideal.span {ϖ}).minimalPrimes →
      maximalIdeal (Localization.AtPrime P) =
        Ideal.span {algebraMap A (Localization.AtPrime P) ϖ})
    (q : Ideal (A ⧸ Ideal.span {ϖ})) [q.IsPrime] (hq : q.height = 0) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  set P := q.comap (Ideal.Quotient.mk (Ideal.span {ϖ}))
  have := isLocalRing_quotient ϖ q
  have hmin : P ∈ (Ideal.span {ϖ}).minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_comap]
    exact ⟨q, Ideal.height_eq_zero_iff.mp hq, rfl⟩
  have hmax : (Ideal.span {algebraMap A (Localization.AtPrime P) ϖ}).IsMaximal := by
    rw [← hunif P hmin]
    exact maximalIdeal.isMaximal _
  let := Ideal.Quotient.field (Ideal.span {algebraMap A (Localization.AtPrime P) ϖ})
  exact IsRegularLocalRing.of_ringEquiv (localizationQuotientEquiv ϖ q).symm

-- `(S₁)`: the depth of `A_P ⧸ ϖ A_P` is `depth A_P - 1`, and `A_P` has `(S₂)`.
private theorem min_one_le_depth_localization {ϖ : A} (hϖ : ϖ ≠ 0)
    (hnormal : ∀ (P : Ideal A) [P.IsPrime], ϖ ∈ P →
      IsIntegrallyClosed (Localization.AtPrime P))
    (q : Ideal (A ⧸ Ideal.span {ϖ})) [q.IsPrime] :
    min 1 (ringKrullDim (Localization.AtPrime q)) ≤
      (depth (ModuleCat.of (Localization.AtPrime q) (Localization.AtPrime q)) : WithBot ℕ∞) := by
  set P := q.comap (Ideal.Quotient.mk (Ideal.span {ϖ}))
  have hϖP : ϖ ∈ P := mem_comap_mk ϖ q
  have := isLocalRing_quotient ϖ q
  have : IsIntegrallyClosed (Localization.AtPrime P) := hnormal P hϖP
  have hϖ'0 := algebraMap_ne_zero hϖ P
  have hmem : algebraMap A (Localization.AtPrime P) ϖ ∈ maximalIdeal (Localization.AtPrime P) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P ϖ).mpr hϖP
  have : IsLocalHom (algebraMap (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ Ideal.span {(algebraMap A (Localization.AtPrime P) ϖ)})) :=
    Function.Surjective.isLocalHom _ Ideal.Quotient.mk_surjective
  have hdepth : depth (ModuleCat.of
        (Localization.AtPrime P ⧸ Ideal.span {algebraMap A (Localization.AtPrime P) ϖ})
        (Localization.AtPrime P ⧸ Ideal.span {algebraMap A (Localization.AtPrime P) ϖ})) =
      depth (ModuleCat.of (Localization.AtPrime P) (Localization.AtPrime P)) - 1 := by
    rw [← IsLocalRing.depth_eq_depth_of_finite_of_isLocalHom (R := Localization.AtPrime P),
      ← IsLocalRing.depth_quotSMulTop hmem (IsSMulRegular.of_ne_zero hϖ'0)]
    exact IsLocalRing.depth_eq_of_linearEquiv
      (Submodule.quotEquivOfEq _ _ (smul_top_eq_span_singleton _).symm)
  rw [(localizationQuotientEquiv ϖ q).ringKrullDim,
    IsLocalRing.depth_self_eq_of_ringEquiv (localizationQuotientEquiv ϖ q), hdepth]
  exact min_one_le_sub_one (IsLocalRing.min_two_le_depth_of_isIntegrallyClosed)
    (ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hϖ'0))

/-- **Reducedness of a principal quotient of a normal domain.** Let `A` be a noetherian domain and
`ϖ ∈ A` nonzero. Suppose that the localization `A_P` is integrally closed for every prime `P`
containing `ϖ`, and that the image of `ϖ` generates the maximal ideal of `A_P` for every minimal
prime `P` over `(ϖ)`. Then `A ⧸ (ϖ)` is reduced.

This is the input to item 1 of the reducedness of the special fibre of an abstract integral
Weierstrass model in B. Conrad, *Minimal models for elliptic curves* (21 November 2015), proof of
Theorem 2.8, p. 3, first paragraph, where it is deduced from Serre's criteria for normality and
reducedness. -/
theorem isReduced_quotient_span_singleton_of_isIntegrallyClosed {ϖ : A} (hϖ : ϖ ≠ 0)
    (hnormal : ∀ (P : Ideal A) [P.IsPrime], ϖ ∈ P →
      IsIntegrallyClosed (Localization.AtPrime P))
    (hunif : ∀ (P : Ideal A) [P.IsPrime], P ∈ (Ideal.span {ϖ}).minimalPrimes →
      maximalIdeal (Localization.AtPrime P) =
        Ideal.span {algebraMap A (Localization.AtPrime P) ϖ}) :
    IsReduced (A ⧸ Ideal.span {ϖ}) := by
  rw [isReduced_iff_forall_isRegularLocalRing_and_min_one_le_depth]
  exact ⟨fun q _ hq => isRegularLocalRing_of_height_eq_zero hunif q hq,
    fun q _ => min_one_le_depth_localization hϖ hnormal q⟩

