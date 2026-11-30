/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Polynomial.Eisenstein.AdjoinRoot
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Roots of Eisenstein polynomials over a discrete valuation ring

Let `R` be a discrete valuation ring with fraction field `F`, `f` a monic polynomial over `R`
that is Eisenstein at the maximal ideal, and `y` a root of `f` in a field extension `E` of `F`.
Then `f` is the minimal polynomial of `y` over `R`, its image is the minimal polynomial of `y`
over `F`, so `[F(y) : F] = deg f`; the ring `R[y]` is a discrete valuation ring with uniformizer
`y`, and it is the integral closure of `R` in `F(y)`
(`IsDiscreteValuationRing.adjoin_root_of_isEisensteinAt_properties`).

The proof identifies `R[y]` with `AdjoinRoot f` (Mathlib's `minpoly.equivAdjoin`), a discrete
valuation ring with uniformizer the root
(`AdjoinRoot.isDiscreteValuationRing_of_isEisensteinAt`,
`AdjoinRoot.irreducible_root_of_isEisensteinAt`). An element `z` of `F(y)` integral over `R`
has `ϖ ^ n • z ∈ R[y]` for a uniformizer `ϖ` of `R` (clearing the denominators of its
coordinates in the power basis), so `z ∈ R[y]` by Mathlib's
`mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt`.

The module also shows that an Eisenstein polynomial stays Eisenstein along a local homomorphism
of discrete valuation rings sending a uniformizer to a uniformizer
(`Polynomial.IsEisensteinAt.map_of_irreducible`).

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §1.4.1,
  proof of Lemma 1.84, p. 33.
-/

@[expose] public section

open Polynomial IsLocalRing

namespace Polynomial

-- An Eisenstein polynomial at the maximal ideal of a discrete valuation ring stays Eisenstein
-- along a local homomorphism of discrete valuation rings sending a uniformizer to a uniformizer.
theorem IsEisensteinAt.map_of_irreducible {R R' : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    (φ : R →+* R') [IsLocalHom φ] {ϖ : R} (hϖ : Irreducible ϖ) (hφϖ : Irreducible (φ ϖ))
    {f : R[X]} (hf : f.IsEisensteinAt (maximalIdeal R)) (hdeg : 0 < f.natDegree) :
    (f.map φ).IsEisensteinAt (maximalIdeal R') := by
  have hlc : IsUnit f.leadingCoeff := notMem_maximalIdeal.mp hf.leading
  have hlc' : φ f.leadingCoeff ≠ 0 := (hlc.map φ).ne_zero
  have hnu : ∀ {a : R}, a ∈ maximalIdeal R → φ a ∈ maximalIdeal R' := fun ha =>
    (mem_maximalIdeal _).mpr fun hu => (mem_maximalIdeal _).mp ha (isUnit_of_map_unit φ _ hu)
  have h0 : Irreducible (f.coeff 0) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
      (IsEisensteinAt.maximalIdeal_eq_span_coeff_zero f hf hdeg)
  have h0' : Irreducible (φ (f.coeff 0)) :=
    ((IsDiscreteValuationRing.associated_of_irreducible R hϖ h0).map φ).irreducible hφϖ
  refine ⟨?_, fun hn => ?_, ?_⟩
  · rw [leadingCoeff_map_of_leadingCoeff_ne_zero φ hlc']
    exact notMem_maximalIdeal.mpr (hlc.map φ)
  · rw [natDegree_map_of_leadingCoeff_ne_zero φ hlc'] at hn
    rw [coeff_map]
    exact hnu (hf.mem hn)
  · rw [coeff_map, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp h0',
      Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_two]
    intro hdvd
    obtain ⟨c, hc⟩ := hdvd
    have hne : φ (f.coeff 0) ≠ 0 := h0'.ne_zero
    rw [mul_assoc] at hc
    exact h0'.not_isUnit (isUnit_iff_exists_inv.mpr ⟨c, (mul_eq_left₀ hne).mp hc.symm⟩)

end Polynomial

namespace IsDiscreteValuationRing

open IntermediateField

variable {R F E : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field F]
  [Algebra R F] [IsFractionRing R F] [Field E] [Algebra F E] [Algebra R E] [IsScalarTower R F E]

/-- **Roots of Eisenstein polynomials over a discrete valuation ring.** Let $R$ be a discrete
valuation ring with fraction field $F$, $f$ a monic polynomial over $R$ of positive degree,
Eisenstein at the maximal ideal of $R$, and $y$ a root of $f$ in a field extension $E$ of $F$.
Then $f$ is the minimal polynomial of $y$ over $R$, and its image the minimal polynomial of $y$
over $F$, so that $[F(y) : F] = \deg f$; the ring $R[y]$ is a discrete valuation ring with
uniformizer $y$; and the elements of $F(y)$ integral over $R$ are exactly those of $R[y]$, so
that $R[y]$ is the integral closure of $R$ in $F(y)$. -/
theorem adjoin_root_of_isEisensteinAt_properties {f : R[X]}
    (hf : f.IsEisensteinAt (maximalIdeal R)) (hmo : f.Monic) (hdeg : 0 < f.natDegree) {y : E}
    (hy : aeval y f = 0) :
    minpoly R y = f ∧ f.map (algebraMap R F) = minpoly F y ∧
      Module.finrank F F⟮y⟯ = f.natDegree ∧
      ∃ (_ : IsDiscreteValuationRing (Algebra.adjoin R {y})),
        Irreducible (⟨y, Algebra.self_mem_adjoin_singleton R y⟩ : Algebra.adjoin R {y}) ∧
        ∀ z ∈ F⟮y⟯, IsIntegral R z ↔ z ∈ Algebra.adjoin R {y} := by
  have hyR : IsIntegral R y := ⟨f, hmo, by rwa [← aeval_def]⟩
  have hyF : IsIntegral F y := hyR.tower_top
  have hirr : Irreducible f :=
    hf.irreducible (maximalIdeal.isMaximal R).isPrime hmo.isPrimitive hdeg
  have hirrF : Irreducible (f.map (algebraMap R F)) :=
    (hmo.irreducible_iff_irreducible_map_fraction_map (K := F)).mp hirr
  have hminF : f.map (algebraMap R F) = minpoly F y :=
    minpoly.eq_of_irreducible_of_monic hirrF (by rw [aeval_map_algebraMap]; exact hy)
      (hmo.map _)
  have hminR : minpoly R y = f := by
    refine Polynomial.map_injective (algebraMap R F) (IsFractionRing.injective R F) ?_
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' F hyR, hminF]
  have hfin : Module.finrank F F⟮y⟯ = f.natDegree := by
    rw [IntermediateField.adjoin.finrank hyF, ← hminF, hmo.natDegree_map]
  -- `R[y]` is `AdjoinRoot f`, a discrete valuation ring with uniformizer the root.
  have heis : (minpoly R y).IsEisensteinAt (maximalIdeal R) := hminR ▸ hf
  have hmo' : (minpoly R y).Monic := minpoly.monic hyR
  have hdeg' : 0 < (minpoly R y).natDegree := hminR ▸ hdeg
  have : FaithfulSMul R E := (faithfulSMul_iff_algebraMap_injective R E).mpr (by
    rw [IsScalarTower.algebraMap_eq R F E]
    exact (algebraMap F E).injective.comp (IsFractionRing.injective R F))
  have he : minpoly.equivAdjoin hyR (AdjoinRoot.root (minpoly R y)) =
      ⟨y, Algebra.self_mem_adjoin_singleton R y⟩ := by
    change (minpoly.equivAdjoin hyR : AdjoinRoot (minpoly R y) →ₐ[R] Algebra.adjoin R {y}) _ = _
    rw [minpoly.equivAdjoin_toAlgHom]
    simp [AdjoinRoot.Minpoly.toAdjoin]
  have hroot := AdjoinRoot.irreducible_root_of_isEisensteinAt _ heis hmo' hdeg'
  have hirry : Irreducible (⟨y, Algebra.self_mem_adjoin_singleton R y⟩ : Algebra.adjoin R {y}) :=
    he ▸ (MulEquiv.irreducible_iff (minpoly.equivAdjoin hyR)).mpr hroot
  have hDVR : IsDiscreteValuationRing (Algebra.adjoin R {y}) := by
    have := AdjoinRoot.isDiscreteValuationRing_of_isEisensteinAt _ heis hmo' hdeg'
    have : IsPrincipalIdealRing (Algebra.adjoin R {y}) :=
      IsPrincipalIdealRing.of_surjective (minpoly.equivAdjoin hyR).toRingEquiv.toRingHom
        (minpoly.equivAdjoin hyR).surjective
    have : IsLocalRing (Algebra.adjoin R {y}) :=
      IsLocalRing.of_surjective' (minpoly.equivAdjoin hyR).toRingEquiv.toRingHom
        (minpoly.equivAdjoin hyR).surjective
    refine { not_a_field' := fun h => hirry.ne_zero ?_ }
    have hmem : (⟨y, Algebra.self_mem_adjoin_singleton R y⟩ : Algebra.adjoin R {y}) ∈
        maximalIdeal (Algebra.adjoin R {y}) := (mem_maximalIdeal _).mpr hirry.not_isUnit
    rw [h] at hmem
    exact hmem
  refine ⟨hminR, hminF, hfin, hDVR, hirry, fun z hz => ⟨fun hzR => ?_,
    fun hzA => adjoin_le_integralClosure hyR hzA⟩⟩
  -- Work in the field `L = F⟮y⟯` with the power basis of `y`.
  set B := IntermediateField.adjoin.powerBasis hyF
  have hgen : B.gen = IntermediateField.AdjoinSimple.gen F y :=
    IntermediateField.adjoin.powerBasis_gen hyF
  let ι : F⟮y⟯ →ₐ[R] E := (IntermediateField.val F⟮y⟯).restrictScalars R
  have hι : Function.Injective ι := Subtype.val_injective
  have hιgen : ι B.gen = y := by rw [hgen]; rfl
  have hgenR : IsIntegral R B.gen := by
    rw [← isIntegral_algHom_iff ι hι, hιgen]
    exact hyR
  let z' : F⟮y⟯ := ⟨z, hz⟩
  have hz'R : IsIntegral R z' := by
    rw [← isIntegral_algHom_iff ι hι]
    exact hzR
  -- Clear the denominators of the coordinates of `z'`.
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) Finset.univ
    fun i => B.basis.repr z' i
  have hbz : (b : R) • z' ∈ Algebra.adjoin R {B.gen} := by
    rw [← B.basis.sum_repr z', Finset.smul_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    obtain ⟨r, hr⟩ := hb i (Finset.mem_univ i)
    rw [← smul_assoc, ← hr, algebraMap_smul, PowerBasis.coe_basis]
    exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton R _) _) _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.ne_zero b.2) hϖ
  have hpz : ϖ ^ n • z' ∈ Algebra.adjoin R {B.gen} := by
    have : ϖ ^ n = (↑u⁻¹ : R) * (b : R) := by rw [hu, ← mul_assoc, Units.inv_mul, one_mul]
    rw [this, mul_smul]
    exact Subalgebra.smul_mem _ hbz _
  have heisB : (minpoly R B.gen).IsEisensteinAt (Submodule.span R {ϖ}) := by
    rw [← minpoly.algHom_eq ι hι, hιgen, hminR]
    change f.IsEisensteinAt (Ideal.span {ϖ})
    rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ]
    exact hf
  have hz'mem := mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt hϖ.prime hgenR
    hz'R hpz heisB
  have hadj : Algebra.adjoin R {y} = (Algebra.adjoin R {B.gen}).map ι := by
    rw [← Algebra.adjoin_image, Set.image_singleton, hιgen]
  have : ι z' ∈ Algebra.adjoin R {y} := by
    rw [hadj]
    exact ⟨z', hz'mem, rfl⟩
  exact this

end IsDiscreteValuationRing
