/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.WeightOneLiftComparison
public import MathlibExt.RingTheory.DedekindDomain.AdicCompletionResidueField
public import MathlibExt.RingTheory.DedekindDomain.AdicCompletionIntegers
public import MathlibExt.RingTheory.DedekindDomain.FrobeniusPolynomialRootsOfUnity
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-!
# Lifting the representation modulo `ℓ` over the completion

Deligne–Serre's §8.6: for `ℓ` larger than the order of the image, the representation modulo `ℓ`
lifts to the completion `𝒪̂_v` of the ring of integers at a place `v` of residue field `𝔽_ℓ`, given
the lifting step for finite groups as the explicit hypothesis `FiniteGroupRepLift`; and the lift has
the Frobenius polynomials `1 - a_p T + e_p T²` themselves, once these are products
`(1 - α T)(1 - β T)` of roots of unity that stay distinct modulo `v`
(`exists_lift_adicCompletionIntegers`).
-/

@[expose] public section

set_option autoImplicit false

open Polynomial

namespace MetaMathlibExt.WeightOneLiftOverCompletion

local notation "GQ" => AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

-- The lifting step of Deligne–Serre's §8.6, as an explicit hypothesis: a representation of a
-- finite group `H` over the residue field of a complete discrete valuation ring `R`, with `|H|` a
-- unit of `R`, lifts to `R`.
def FiniteGroupRepLift : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (H : Type) [Group H] [Fintype H] (n : ℕ),
    IsUnit (Fintype.card H : R) → ∀ ρbar : H →* GL (Fin n) (IsLocalRing.ResidueField R),
      ∃ ρ : H →* GL (Fin n) R, ∀ h,
        (ρ h : Matrix (Fin n) (Fin n) R).map (IsLocalRing.residue R) = ρbar h

-- The reversed characteristic polynomial of a `2 × 2` matrix commutes with ring maps.
theorem charpolyRev_map_fin_two {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin 2) (Fin 2) R) : (M.map f).charpolyRev = M.charpolyRev.map f := by
  rw [Matrix.charpolyRev_fin_two, Matrix.charpolyRev_fin_two]
  have ht : (M.map f).trace = f M.trace := by simp [Matrix.trace]
  have hd : (M.map f).det = f M.det := by rw [RingHom.map_det]; rfl
  rw [ht, hd]
  simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul]

-- A representation over a field `k` identified with the residue field of a complete discrete
-- valuation ring `R`, with finite image of order a unit of `R`, lifts to `R`, through its image.
theorem exists_lift (hLift : FiniteGroupRepLift) {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] {k : Type}
    [Field k] (e : IsLocalRing.ResidueField R ≃+* k) {G : Type*} [Group G] {n : ℕ}
    (ρbar : G →* GL (Fin n) k) [Finite ρbar.range]
    (hunit : IsUnit (Nat.card ρbar.range : R)) :
    ∃ ρ : G →* GL (Fin n) R, ρbar.ker ≤ ρ.ker ∧ ∀ g,
      (ρ g : Matrix (Fin n) (Fin n) R).map (e.toRingHom.comp (IsLocalRing.residue R)) =
        ρbar g := by
  classical
  let _ : Fintype ρbar.range := Fintype.ofFinite _
  let ρH : ρbar.range →* GL (Fin n) (IsLocalRing.ResidueField R) :=
    (Matrix.GeneralLinearGroup.map e.symm.toRingHom).comp ρbar.range.subtype
  obtain ⟨ρ', hρ'⟩ := hLift R ρbar.range n (by rwa [← Nat.card_eq_fintype_card]) ρH
  refine ⟨ρ'.comp ρbar.rangeRestrict, fun g hg => ?_, fun g => ?_⟩
  · rw [MonoidHom.mem_ker] at hg ⊢
    have : ρbar.rangeRestrict g = 1 := Subtype.ext hg
    simp [this]
  · have h := hρ' (ρbar.rangeRestrict g)
    ext i j
    have := congrFun (congrFun h i) j
    simp only [Matrix.map_apply] at this
    simp only [MonoidHom.comp_apply, Matrix.map_apply, RingHom.comp_apply, this, ρH,
      Subgroup.coe_subtype, Matrix.GeneralLinearGroup.map_apply, MonoidHom.coe_rangeRestrict]
    simp

open IsDedekindDomain in
-- The residue field of the completion at `v` of a Dedekind domain `A`, identified with a ring `k`
-- through a surjection `r : A → k` with kernel `v`.
noncomputable def residueEquivOfKer {A : Type*} [CommRing A] [IsDedekindDomain A] {K : Type*}
    [Field K] [Algebra A K] [IsFractionRing A K] (v : HeightOneSpectrum A) {k : Type*}
    [CommRing k] (r : A →+* k) (hr : Function.Surjective r) (hker : RingHom.ker r = v.asIdeal) :
    IsLocalRing.ResidueField (v.adicCompletionIntegers K) ≃+* k :=
  (v.completionResidueFieldEquiv (K := K)).trans
    ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hr))

open IsDedekindDomain in
theorem residueEquivOfKer_residue {A : Type*} [CommRing A] [IsDedekindDomain A] {K : Type*}
    [Field K] [Algebra A K] [IsFractionRing A K] (v : HeightOneSpectrum A) {k : Type*}
    [CommRing k] (r : A →+* k) (hr : Function.Surjective r) (hker : RingHom.ker r = v.asIdeal)
    (a : A) :
    residueEquivOfKer v r hr hker
      (IsLocalRing.residue _ (algebraMap A (v.adicCompletionIntegers K) a)) = r a := by
  have h2 : (RingHom.quotientKerEquivOfSurjective
      (v.surjective_completionResidueMap (K := K))).symm
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))
          (algebraMap A (v.adicCompletionIntegers K) a)) =
        Ideal.Quotient.mk (RingHom.ker (v.completionResidueMap (K := K))) a := by
    apply (RingHom.quotientKerEquivOfSurjective
      (v.surjective_completionResidueMap (K := K))).injective
    rw [RingEquiv.apply_symm_apply, RingHom.quotientKerEquivOfSurjective_apply_mk]
    rfl
  change ((v.completionResidueFieldEquiv (K := K)).trans
    ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hr)))
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))
        (algebraMap A (v.adicCompletionIntegers K) a)) = r a
  simp only [HeightOneSpectrum.completionResidueFieldEquiv, RingEquiv.trans_apply]
  rw [h2, Ideal.quotEquivOfEq_mk, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

-- Over a domain `R` with ring maps `ι : O → R` and `red : R → 𝔽_ℓ`, `red ∘ ι = r`, over which
-- `X ^ m - 1` splits through the roots `s` in `O`: a matrix `M` with `M ^ m = 1` whose reduction
-- has reversed characteristic polynomial `P mod r`, for `P = (1 - α T)(1 - β T)` with `α, β ∈ s`,
-- has reversed characteristic polynomial `P`, if such products stay distinct modulo `r`.
theorem charpolyRev_eq_map_of_reduction {O R k : Type*} [CommRing O] [CommRing R] [IsDomain R]
    [CommRing k] (ι : O →+* R) (red : R →+* k) (r : O →+* k) (hred : red.comp ι = r) {m : ℕ}
    (hm : 0 < m) {s : Multiset O} (hs : (X ^ m - 1 : O[X]) = (s.map fun ζ => X - C ζ).prod)
    (hY : ∀ α ∈ s, ∀ β ∈ s, ∀ α' ∈ s, ∀ β' ∈ s,
      ((1 - C α * X) * (1 - C β * X)).map r = ((1 - C α' * X) * (1 - C β' * X)).map r →
        (1 - C α * X) * (1 - C β * X) = (1 - C α' * X) * (1 - C β' * X))
    {P : O[X]} (hPY : ∃ α ∈ s, ∃ β ∈ s, P = (1 - C α * X) * (1 - C β * X))
    {M : Matrix (Fin 2) (Fin 2) R} (hM : M ^ m = 1)
    (hMred : (M.map red).charpolyRev = P.map r) : M.charpolyRev = P.map ι := by
  have hsR : (X ^ m - 1 : R[X]) = ((s.map ι).map fun ζ => X - C ζ).prod := by
    have := congrArg (Polynomial.map ι) hs
    simpa [Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def] using this
  have hroots : (X ^ m - 1 : R[X]).roots = s.map ι := by
    rw [hsR, roots_multiset_prod_X_sub_C]
  have hcard : (s.map ι).card = m := by
    have := congrArg natDegree hsR
    rw [natDegree_multiset_prod_X_sub_C_eq_card, ← C_1, natDegree_X_pow_sub_C] at this
    exact this.symm
  obtain ⟨t, ht, hchar⟩ :=
    Matrix.exists_charpoly_eq_prod_of_pow_eq_one hm hM (by rw [hroots, hcard])
  have htcard : Multiset.card t = 2 := by
    have := congrArg natDegree hchar
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      natDegree_multiset_prod_X_sub_C_eq_card] at this
    exact this.symm
  obtain ⟨α, β, rfl⟩ := Multiset.card_eq_two.mp htcard
  have hne : (X ^ m - 1 : R[X]) ≠ 0 := by
    rw [← C_1]
    exact X_pow_sub_C_ne_zero hm 1
  have hlift : ∀ γ : R, γ ^ m = 1 → ∃ ζ ∈ s, ι ζ = γ := by
    intro γ hγ
    have : γ ∈ (X ^ m - 1 : R[X]).roots := by
      rw [mem_roots hne]
      simp [hγ]
    rw [hroots] at this
    exact Multiset.mem_map.mp this
  obtain ⟨ζ, hζ, rfl⟩ := hlift α (ht α (by simp))
  obtain ⟨ζ', hζ', rfl⟩ := hlift β (ht β (by simp))
  have hrev : M.charpolyRev = ((1 - C ζ * X) * (1 - C ζ' * X)).map ι := by
    rw [Matrix.charpolyRev_eq_of_charpoly_eq (α := ι ζ) (β := ι ζ')]
    · simp [Polynomial.map_mul, Polynomial.map_sub]
    · rw [hchar]
      simp
  obtain ⟨α, hα, β, hβ, rfl⟩ := hPY
  rw [hrev]
  congr 1
  refine hY ζ hζ ζ' hζ' α hα β hβ ?_
  rw [← hMred, charpolyRev_map_fin_two, hrev, Polynomial.map_map, hred]

open IsDedekindDomain NumberField UniformBoundModL in
/-- **The representation modulo `ℓ` lifts over the completion, with the same Frobenius
polynomials.** Assume the lifting step `FiniteGroupRepLift`. Let `K` be a number field, `v` a
finite place of `K` with a surjection `r : 𝒪_K → 𝔽_ℓ` of kernel `v`, and `ρ̄ : Gal(ℚ̄/ℚ) → GL₂(𝔽_ℓ)`
a representation with open kernel and image of order at most `A < ℓ`, unramified outside `Nℓ`,
with `det (1 - ρ̄(σ) T) ≡ 1 - a_p T + e_p T²` modulo `r` at the arithmetic Frobenius elements `σ`
at the primes `p ∤ Nℓ`. Suppose that `X ^ A! - 1` splits over `𝒪_K` with roots `s`, that the
products `(1 - α T)(1 - β T)`, `α, β ∈ s`, stay distinct modulo `r`, and that each
`1 - a_p T + e_p T²` (for `p ∤ Nℓ` with a Frobenius element) is such a product. Then there is a
representation `ρ̃ : Gal(ℚ̄/ℚ) → GL₂(𝒪̂_v)` over the completion of `𝒪_K` at `v`, with open
kernel, unramified outside `Nℓ`, with `det (1 - ρ̃(σ) T) = 1 - a_p T + e_p T²` at the arithmetic
Frobenius elements at the primes `p ∤ Nℓ`, and reducing to `ρ̄`: for every `g`, the entrywise image
of `ρ̃(g)` in the residue field, identified with `𝔽_ℓ` by `residueEquivOfKer`, is `ρ̄(g)`.

A step of Deligne–Serre's §8.6, in the proof of the page *Galois representation of a weight-one
cuspidal eigenform*.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §8.6, p. 526. -/
theorem exists_lift_adicCompletionIntegers (hLift : FiniteGroupRepLift) {K : Type} [Field K]
    [NumberField K] (v : HeightOneSpectrum (𝓞 K)) {ℓ : ℕ} [Fact ℓ.Prime] (r : 𝓞 K →+* ZMod ℓ)
    (hker : RingHom.ker r = v.asIdeal) {N : ℕ} (a e : ℕ → 𝓞 K) (ρbar : GQ →* GL (Fin 2) (ZMod ℓ))
    (hopen : IsOpen (ρbar.ker : Set GQ)) {A : ℕ} (hA : Nat.card ρbar.range ≤ A) (hAℓ : A < ℓ)
    {s : Multiset (𝓞 K)} (hs : (X ^ A.factorial - 1 : (𝓞 K)[X]) = (s.map fun ζ => X - C ζ).prod)
    (hY : ∀ α ∈ s, ∀ β ∈ s, ∀ α' ∈ s, ∀ β' ∈ s,
      ((1 - C α * X) * (1 - C β * X)).map r = ((1 - C α' * X) * (1 - C β' * X)).map r →
        (1 - C α * X) * (1 - C β * X) = (1 - C α' * X) * (1 - C β' * X))
    (hunr : ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
      ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
        𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ ∈ 𝔭.inertia GQ, ρbar σ = 1)
    (hfrob : ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
      ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
        𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
          (ρbar σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev = (frobPoly (a p) (e p)).map r)
    (hPY : ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
      ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
        𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
          ∃ α ∈ s, ∃ β ∈ s, frobPoly (a p) (e p) = (1 - C α * X) * (1 - C β * X)) :
    ∃ ρ : GQ →* GL (Fin 2) (v.adicCompletionIntegers K), IsOpen (ρ.ker : Set GQ) ∧
      (∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
        ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
          𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ ∈ 𝔭.inertia GQ, ρ σ = 1) ∧
      (∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
        ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
          𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
            (ρ σ : Matrix (Fin 2) (Fin 2) (v.adicCompletionIntegers K)).charpolyRev =
              (frobPoly (a p) (e p)).map (algebraMap (𝓞 K) (v.adicCompletionIntegers K))) ∧
      ∀ g : GQ, (ρ g : Matrix (Fin 2) (Fin 2) (v.adicCompletionIntegers K)).map
          ((residueEquivOfKer (K := K) v r (ZMod.ringHom_surjective r) hker).toRingHom.comp
            (IsLocalRing.residue _)) = (ρbar g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) := by
  classical
  have := v.adicCompletionIntegers_isAdicComplete (K := K)
  let eq := residueEquivOfKer (K := K) v r (ZMod.ringHom_surjective r) hker
  let red : v.adicCompletionIntegers K →+* ZMod ℓ :=
    eq.toRingHom.comp (IsLocalRing.residue _)
  have hred : red.comp (algebraMap (𝓞 K) (v.adicCompletionIntegers K)) = r := by
    ext x
    exact residueEquivOfKer_residue v r (ZMod.ringHom_surjective r) hker x
  have hcard0 : 0 < Nat.card ρbar.range := Nat.card_pos
  have hunit : IsUnit (Nat.card ρbar.range : v.adicCompletionIntegers K) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    intro h0
    have : red (Nat.card ρbar.range) = 0 := by
      change eq (IsLocalRing.residue _ _) = 0
      rw [h0, map_zero]
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd hcard0 this) (by omega)
  obtain ⟨ρ, hker', hρ⟩ := exists_lift hLift eq ρbar hunit
  have hpow : ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) (v.adicCompletionIntegers K)) ^ A.factorial =
      1 := by
    intro g
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hcard0 hA
    have h1 : (⟨ρbar g, g, rfl⟩ : ρbar.range) ^ Nat.card ρbar.range = 1 := pow_card_eq_one'
    have h2 : g ^ Nat.card ρbar.range ∈ ρbar.ker := by
      rw [MonoidHom.mem_ker, map_pow]
      exact congrArg Subtype.val h1
    have h3 := hker' h2
    rw [MonoidHom.mem_ker, map_pow] at h3
    rw [← Units.val_pow_eq_pow_val, hc, pow_mul, h3, one_pow, Units.val_one]
  refine ⟨ρ, Subgroup.isOpen_mono hker' hopen, fun p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ => ?_,
    fun p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ => ?_, hρ⟩
  · exact hker' (hunr p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ)
  · refine charpolyRev_eq_map_of_reduction _ red r hred A.factorial_pos hs hY
      (hPY p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ) (hpow σ) ?_
    rw [hρ σ]
    exact hfrob p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ

end MetaMathlibExt.WeightOneLiftOverCompletion
