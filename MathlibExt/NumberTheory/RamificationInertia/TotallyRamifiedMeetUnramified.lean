/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DiscreteValuationRing.TotallyRamified
public import MathlibExt.RingTheory.DiscreteValuationRing.RamificationFiltration
public import MathlibExt.NumberTheory.RamificationInertia.MaximalUnramified

/-!
# A totally ramified and an unramified extension meet in the base

Let `A` be a discrete valuation ring with fraction field `K`, and `Ω / K` a field extension in
which the integral closure `𝒪_E` of `A` in every finite intermediate field `E` is a discrete
valuation ring, finite over `A`, as for `K` complete and `Ω` algebraic over `K`. If `L` is a finite
intermediate field that is totally ramified, `e(L / K) = [L : K]`, and `M` is finite unramified
relative to `A` (`IntermediateField.IsFiniteUnramified`), then `L ⊓ M = K`
(`IntermediateField.inf_eq_bot_of_ramificationIdx_eq_finrank_of_isFiniteUnramified`).

For `N = L ⊓ M`:

* the maximal ideal of `A` generates that of `𝒪_M`, by
  `Algebra.FormallyUnramified.iff_map_maximalIdeal_eq`, hence also that of `𝒪_N`, so
  `e(N / K) = 1` (`IsDiscreteValuationRing.map_maximalIdeal_eq_pow_ramificationIdx`);
* `[L : K] = e(L / K) f(L / K)` and `e(L / K) = [L : K]` give `f(L / K) = 1`, and the residue field
  of `𝒪_N` embeds in that of `𝒪_L`, so `f(N / K) ≤ 1`
  (`IsDiscreteValuationRing.finrank_eq_ramificationIdx_mul_finrank_residueField`);
* hence `[N : K] = e(N / K) f(N / K) = 1`.

## Main results

* `IntermediateField.inf_eq_bot_of_ramificationIdx_eq_finrank_of_isFiniteUnramified`.

## References

* J. S. Milne, *Algebraic Number Theory* (v3.08), Corollary 7.42.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §1.4.1,
  proof of Lemma 1.84, p. 33.
-/

@[expose] public section

namespace IntermediateField

open IsLocalRing

variable {A K Ω : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K]
  [Field Ω] [Algebra A K] [IsFractionRing A K] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

omit [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A K] in
private theorem isIntegral_coe_iff {E : IntermediateField K Ω} (x : E) :
    IsIntegral A (x : Ω) ↔ IsIntegral A x :=
  isIntegral_algHom_iff (E.val.restrictScalars A) Subtype.val_injective

omit [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A K] in
private theorem coe_algebraMap' (E : IntermediateField K Ω) (a : A) :
    ((algebraMap A E a : E) : Ω) = algebraMap A Ω a := by
  rw [IsScalarTower.algebraMap_apply A K E, IsScalarTower.algebraMap_apply A K Ω]
  rfl

omit [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A K] in
private theorem coe_algebraMap (E : IntermediateField K Ω) (a : A) :
    (((algebraMap A (integralClosure A E) a : E)) : Ω) = algebraMap A Ω a :=
  coe_algebraMap' E a

omit [IsDomain A] [IsDiscreteValuationRing A] in
private theorem faithfulSMul_integralClosure (E : IntermediateField K Ω) :
    FaithfulSMul A (integralClosure A E) := by
  rw [faithfulSMul_iff_algebraMap_injective]
  intro a b hab
  have h := congrArg (fun y : integralClosure A E ↦ ((y : E) : Ω)) hab
  simp only [coe_algebraMap, IsScalarTower.algebraMap_apply A K Ω] at h
  exact IsFractionRing.injective A K ((algebraMap K Ω).injective h)

/-- The inclusion of integral closures along `E ≤ F`. -/
private noncomputable def incl {E F : IntermediateField K Ω} (h : E ≤ F) :
    integralClosure A E →ₐ[A] integralClosure A F :=
  ((IntermediateField.inclusion h).restrictScalars A).mapIntegralClosure

omit [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A K] in
private theorem coe_incl {E F : IntermediateField K Ω} (h : E ≤ F) (x : integralClosure A E) :
    (((incl h x : F)) : Ω) = ((x : E) : Ω) :=
  rfl

omit [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A K] in
/-- The inclusion of integral closures is a local homomorphism: an inverse in `𝒪_F` of an
element of `𝒪_E` is its inverse in `E`, integral over `A`. -/
private theorem isLocalHom_incl {E F : IntermediateField K Ω} (h : E ≤ F) :
    IsLocalHom (incl (A := A) h) := by
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨u, hu⟩ := hx.exists_right_inv
  have hΩ : ((x : E) : Ω) * ((u : F) : Ω) = 1 := by
    have := congrArg (fun y : integralClosure A F ↦ ((y : F) : Ω)) hu
    simpa [coe_incl] using this
  have hx0 : (x : E) ≠ 0 := by
    intro h0
    simp [h0] at hΩ
  have hinv : IsIntegral A ((x : E)⁻¹) := by
    rw [← isIntegral_coe_iff, IntermediateField.coe_inv, ← eq_inv_of_mul_eq_one_right hΩ]
    exact (isIntegral_coe_iff (u : F)).mpr u.2
  refine isUnit_iff_exists_inv.mpr ⟨⟨(x : E)⁻¹, hinv⟩, Subtype.ext ?_⟩
  simp [hx0]

/-- **A totally ramified and an unramified extension meet in the base.** Let `A` be a discrete
valuation ring with fraction field `K` and `Ω / K` a field extension such that for every finite
intermediate field `E` the integral closure of `A` in `E` is a discrete valuation ring and a
finite `A`-module. Let `L` and `M` be intermediate fields with `L / K` finite and totally
ramified, the ramification index of the maximal ideal of the integral closure of `A` in `L` over
`A` being `[L : K]`, and `M` finite unramified relative to `A`. Then `L ⊓ M = ⊥`. -/
theorem inf_eq_bot_of_ramificationIdx_eq_finrank_of_isFiniteUnramified
    (hD : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E],
      IsDiscreteValuationRing (integralClosure A E))
    (hF : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E],
      Module.Finite A (integralClosure A E))
    {L M : IntermediateField K Ω} [FiniteDimensional K L]
    (hL : (maximalIdeal (integralClosure A L)).ramificationIdx A = Module.finrank K L)
    (hM : IsFiniteUnramified A M) : L ⊓ M = ⊥ := by
  set N := L ⊓ M
  have hNL : N ≤ L := inf_le_left
  have hNM : N ≤ M := inf_le_right
  have : FiniteDimensional K M := hM.1
  have : FiniteDimensional K N :=
    Module.Finite.of_injective (IntermediateField.inclusion hNL).toLinearMap
      (IntermediateField.inclusion hNL).injective
  have : IsDiscreteValuationRing (integralClosure A L) := hD L
  have : IsDiscreteValuationRing (integralClosure A M) := hD M
  have : IsDiscreteValuationRing (integralClosure A N) := hD N
  have : Module.Finite A (integralClosure A L) := hF L
  have : Module.Finite A (integralClosure A M) := hF M
  have : Module.Finite A (integralClosure A N) := hF N
  have hfs : ∀ E : IntermediateField K Ω, FaithfulSMul A (integralClosure A E) :=
    faithfulSMul_integralClosure
  have _ : ∀ E : IntermediateField K Ω, IsLocalHom (algebraMap A (integralClosure A E)) :=
    fun E ↦ Algebra.IsIntegral.isLocalHom A _
  have : Algebra.EssFiniteType A (integralClosure A M) :=
    have := Module.Finite.finiteType (R := A) (integralClosure A M)
    Algebra.EssFiniteType.of_finiteType A _
  have : IsFractionRing (integralClosure A L) L :=
    integralClosure.isFractionRing_of_finite_extension K L
  have : IsFractionRing (integralClosure A N) N :=
    integralClosure.isFractionRing_of_finite_extension K N
  -- The maximal ideal of `A` generates that of `𝒪_M`.
  have hmapM : Ideal.map (algebraMap A (integralClosure A M)) (maximalIdeal A) =
      maximalIdeal (integralClosure A M) :=
    (Algebra.FormallyUnramified.iff_map_maximalIdeal_eq.mp hM.2).2
  -- Hence it generates that of `𝒪_N`: `x ∈ 𝔪_N` is `π z` with `z ∈ 𝒪_M ∩ N = 𝒪_N`.
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hmapN : Ideal.map (algebraMap A (integralClosure A N)) (maximalIdeal A) =
      maximalIdeal (integralClosure A N) := by
    rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton] at hmapM ⊢
    apply le_antisymm
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_maximalIdeal,
        mem_nonunits_iff]
      exact fun h ↦ hπ.not_isUnit (IsUnit.of_map _ _ h)
    · intro x hx
      have := isLocalHom_incl (A := A) hNM
      have hxM : incl hNM x ∈ maximalIdeal (integralClosure A M) := by
        rw [mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
        exact fun h ↦ hx (IsUnit.of_map _ _ h)
      rw [← hmapM, Ideal.mem_span_singleton'] at hxM
      obtain ⟨z, hz⟩ := hxM
      have hzΩ : ((z : M) : Ω) * algebraMap A Ω π = ((x : N) : Ω) := by
        have := congrArg (fun y : integralClosure A M ↦ ((y : M) : Ω)) hz
        simpa [coe_incl, coe_algebraMap'] using this
      have hπ0 : algebraMap A Ω π ≠ 0 := by
        rw [IsScalarTower.algebraMap_apply A K Ω]
        exact (map_ne_zero _).mpr (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero))
      have hwN : ((x : N) : Ω) / algebraMap A Ω π ∈ N := by
        refine N.div_mem (x : N).2 ?_
        rw [IsScalarTower.algebraMap_apply A K Ω]
        exact N.algebraMap_mem _
      have hwInt : IsIntegral A (⟨_, hwN⟩ : N) := by
        have hw : ((x : N) : Ω) / algebraMap A Ω π = ((z : M) : Ω) := by
          rw [← hzΩ, mul_div_cancel_right₀ _ hπ0]
        have : IsIntegral A (((x : N) : Ω) / algebraMap A Ω π) :=
          hw ▸ (isIntegral_coe_iff (z : M)).mpr z.2
        exact (isIntegral_coe_iff (⟨_, hwN⟩ : N)).mp this
      rw [Ideal.mem_span_singleton']
      refine ⟨⟨⟨_, hwN⟩, hwInt⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      change ((x : N) : Ω) / algebraMap A Ω π *
        (((algebraMap A (integralClosure A N) π : N)) : Ω) = ((x : N) : Ω)
      rw [coe_algebraMap, div_mul_cancel₀ _ hπ0]
  -- So `e(N / K) = 1`.
  have heN : (maximalIdeal (integralClosure A N)).ramificationIdx A = 1 := by
    have : Module.IsTorsionFree A (integralClosure A N) :=
      Module.isTorsionFree_iff_faithfulSMul.mpr (hfs N)
    have hpow := IsDiscreteValuationRing.map_maximalIdeal_eq_pow_ramificationIdx (A := A)
      (B := integralClosure A N)
    rw [hmapN] at hpow
    have hne : maximalIdeal (integralClosure A N) ≠ ⊥ :=
      IsDiscreteValuationRing.not_a_field _
    have hnu : ¬ IsUnit (maximalIdeal (integralClosure A N)) :=
      (Ideal.prime_of_isPrime hne inferInstance).not_isUnit
    have h1 := multiplicity_pow_self hne hnu 1
    have he := multiplicity_pow_self hne hnu
      ((maximalIdeal (integralClosure A N)).ramificationIdx A)
    rw [← hpow] at he
    rw [pow_one] at h1
    omega
  -- `f(L / K) = 1`, as `L / K` is totally ramified.
  have hfundL := IsDiscreteValuationRing.finrank_eq_ramificationIdx_mul_finrank_residueField
    (A := A) (B := integralClosure A L) (K := K) (L := L)
  have hfL : Module.finrank (ResidueField A) (ResidueField (integralClosure A L)) = 1 := by
    rw [hL] at hfundL
    exact (Nat.mul_eq_left Module.finrank_pos.ne').mp hfundL.symm
  -- `f(N / K) ≤ f(L / K)`, through the embedding of residue fields.
  have := isLocalHom_incl (A := A) hNL
  let ψ := ResidueField.mapAlgHom (incl (A := A) hNL)
  let ψk : ResidueField (integralClosure A N) →ₗ[ResidueField A]
      ResidueField (integralClosure A L) :=
    { toFun := ψ
      map_add' := ψ.map_add
      map_smul' := by
        intro c y
        obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
        simp only [RingHom.id_apply]
        rw [← ResidueField.algebraMap_eq, algebraMap_smul, algebraMap_smul]
        exact map_smul ψ a y }
  have : Module.Finite (ResidueField A) (ResidueField (integralClosure A L)) :=
    Module.finite_of_finrank_pos (by rw [hfL]; exact one_pos)
  have hfN : Module.finrank (ResidueField A) (ResidueField (integralClosure A N)) ≤ 1 :=
    hfL ▸ LinearMap.finrank_le_finrank_of_injective (f := ψk) ψ.toRingHom.injective
  -- So `[N : K] = e(N / K) f(N / K) = 1`.
  have hfundN := IsDiscreteValuationRing.finrank_eq_ramificationIdx_mul_finrank_residueField
    (A := A) (B := integralClosure A N) (K := K) (L := N)
  rw [heN, one_mul] at hfundN
  have hpos : 0 < Module.finrank K N := Module.finrank_pos
  exact IntermediateField.finrank_eq_one_iff.mp (by omega)

end IntermediateField
