/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmoothComponents
public import MathlibExt.RingTheory.RegularLocalRing.SmoothSpecialFibre

/-!
# Local rings of smooth schemes at the generic points of the special fibre

Let `R` be a discrete valuation ring and `f : X ⟶ Spec R` a smooth morphism. Let `η` be a point of
`X` over the closed point that is a generic point of the special fibre: no other point over the
closed point specializes to it.

* `AlgebraicGeometry.isDiscreteValuationRing_stalk_of_smooth_of_generic_specialFiber`: the local
  ring of `X` at `η` is a discrete valuation ring;
* `AlgebraicGeometry.maximalIdeal_stalk_eq_span_of_smooth_of_generic_specialFiber`: the image of a
  uniformizer of `R` generates its maximal ideal.

On an affine open `U ∋ η`, the point `η` is a prime of `Γ(X, U)` minimal over `m_R Γ(X, U)`
(`apply_fromSpec_eq_comap` identifies the image of a point), and the stalk is the localization
there, so this is `Algebra.Smooth.isDiscreteValuationRing_localization_of_mem_minimalPrimes` and
`Algebra.Smooth.maximalIdeal_localization_eq_span_of_mem_minimalPrimes`.
-/

@[expose] public section

open IsLocalRing


namespace AlgebraicGeometry

open CategoryTheory

universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsDomain R] [IsDiscreteValuationRing R]
  (f : X ⟶ Spec R) [Smooth f]

omit [IsDomain R] [IsDiscreteValuationRing R] [Smooth f] in
/-- For an affine open `U` of `X` and `x : Spec Γ(X, U)`, the morphism `f : X ⟶ Spec R` sends the
point corresponding to `x` to the contraction of `x` along `R → Γ(X, U)`. -/
lemma apply_fromSpec_eq_comap {U : X.Opens} (hU : IsAffineOpen U) (x : Spec Γ(X, U)) :
    f (hU.fromSpec x) =
      PrimeSpectrum.comap ((Scheme.ΓSpecIso R).inv ≫ f.appLE ⊤ U le_top).hom x := by
  change _ = Spec.map ((Scheme.ΓSpecIso R).inv ≫ f.appLE ⊤ U le_top) x
  rw [← Scheme.Hom.comp_apply, ← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top (Spec R))
    hU le_top, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, Spec.map_comp,
    Scheme.Hom.comp_apply]

omit [IsDomain R] [IsDiscreteValuationRing R] [Smooth f] in
/-- Let `U` be an affine open of `X` and `η ∈ U` a generic point of its fibre: every point `y ⤳ η`
with `f y = f η` is `η`. Then the prime of `Γ(X, U)` corresponding to `η` is minimal over the image
of the prime `f η` of `R` along `R → Γ(X, U)`. -/
lemma primeIdealOf_mem_minimalPrimes_map {U : X.Opens} (hU : IsAffineOpen U) {η : X} (hηU : η ∈ U)
    (hgen : ∀ y, y ⤳ η → f y = f η → y = η) :
    (hU.primeIdealOf ⟨η, hηU⟩).asIdeal ∈
      (Ideal.map ((Scheme.ΓSpecIso R).inv ≫ f.appLE ⊤ U le_top).hom
        (f η).asIdeal).minimalPrimes := by
  set x' : U := ⟨η, hηU⟩
  set φ := ((Scheme.ΓSpecIso R).inv ≫ f.appLE ⊤ U le_top).hom
  have hfrom : hU.fromSpec (hU.primeIdealOf x') = η := hU.fromSpec_primeIdealOf x'
  have hcomap : (f η).asIdeal = (hU.primeIdealOf x').asIdeal.comap φ :=
    congrArg PrimeSpectrum.asIdeal (hfrom ▸ apply_fromSpec_eq_comap f hU (hU.primeIdealOf x'))
  refine ⟨⟨inferInstance, Ideal.map_le_iff_le_comap.mpr hcomap.le⟩, fun p hp hpq ↦ ?_⟩
  have := hp.1
  let P : Spec Γ(X, U) := ⟨p, hp.1⟩
  have hsp : hU.fromSpec P ⤳ η := hfrom ▸
    ((PrimeSpectrum.le_iff_specializes P (hU.primeIdealOf x')).mp hpq).map hU.fromSpec.continuous
  have hfP : f (hU.fromSpec P) = f η := by
    rw [apply_fromSpec_eq_comap f hU P]
    refine PrimeSpectrum.ext (le_antisymm ?_ (Ideal.map_le_iff_le_comap.mp hp.2))
    exact hcomap ▸ Ideal.comap_mono hpq
  have hPη := hgen _ hsp hfP
  rw [← hfrom] at hPη
  have := hU.fromSpec.isOpenEmbedding.injective hPη
  exact (congrArg PrimeSpectrum.asIdeal this).ge

private theorem isDiscreteValuationRing_stalk_aux {η : X} (hη : f η = IsLocalRing.closedPoint R)
    (hgen : ∀ y, y ⤳ η → f y = IsLocalRing.closedPoint R → y = η) :
    haveI := isDomain_stalk_of_smooth f η
    IsDiscreteValuationRing (X.presheaf.stalk η) ∧ ∀ ϖ : R, Irreducible ϖ →
      maximalIdeal (X.presheaf.stalk η) =
        Ideal.span {((Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ η trivial) ϖ} := by
  have := isDomain_stalk_of_smooth f η
  obtain ⟨_, ⟨U, hU, rfl⟩, hηU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ η) isOpen_univ
  have hU : IsAffineOpen U := hU
  let φB : R ⟶ Γ(X, U) := (Scheme.ΓSpecIso R).inv ≫ f.appLE ⊤ U le_top
  let _ : Algebra R Γ(X, U) := φB.hom.toAlgebra
  have : Algebra.Smooth R Γ(X, U) := RingHom.Smooth.comp
    (RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv))
    (f.smooth_appLE (isAffineOpen_top (Spec R)) hU le_top)
  let x' : U := ⟨η, hηU⟩
  set q := (hU.primeIdealOf x').asIdeal with hq_def
  have hq : q ∈ (Ideal.map (algebraMap R Γ(X, U)) (maximalIdeal R)).minimalPrimes := by
    have h := primeIdealOf_mem_minimalPrimes_map f hU hηU
      (fun y hy hfy ↦ hgen y hy (hfy.trans hη))
    rw [hη] at h
    exact h
  let _ := X.presheaf.algebra_section_stalk x'
  have := hU.isLocalization_stalk x'
  have hdvr := Algebra.Smooth.isDiscreteValuationRing_localization_of_mem_minimalPrimes hq
    (X.presheaf.stalk η)
  have hϖ (ϖ : R) (h : Irreducible ϖ) :=
    Algebra.Smooth.maximalIdeal_localization_eq_span_of_mem_minimalPrimes hq (X.presheaf.stalk η) h
  have heq : (algebraMap Γ(X, U) (X.presheaf.stalk η)).comp (algebraMap R Γ(X, U)) =
      ((Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ η trivial).hom := by
    change (φB ≫ X.presheaf.germ U η hηU).hom = _
    simp only [φB, Category.assoc, Scheme.Hom.appLE, TopCat.Presheaf.germ_res]
    rfl
  rw [heq] at hϖ
  exact ⟨hdvr, hϖ⟩

/-- **The local ring of a smooth scheme at a generic point of the special fibre is a DVR.** Let
`f : X ⟶ Spec R` be smooth over a discrete valuation ring `R`, and `η` a point of `X` over the
closed point which is a generic point of the special fibre: no other point over the closed point
specializes to `η`. Then the stalk of `X` at `η` is a discrete valuation ring. -/
theorem isDiscreteValuationRing_stalk_of_smooth_of_generic_specialFiber {η : X}
    (hη : f η = IsLocalRing.closedPoint R)
    (hgen : ∀ y, y ⤳ η → f y = IsLocalRing.closedPoint R → y = η) :
    haveI := isDomain_stalk_of_smooth f η
    IsDiscreteValuationRing (X.presheaf.stalk η) :=
  (isDiscreteValuationRing_stalk_aux f hη hgen).1

/-- Let `f : X ⟶ Spec R` be smooth over a discrete valuation ring `R`, and `η` a point of `X` over
the closed point which is a generic point of the special fibre: no other point over the closed
point specializes to `η`. Then the image of a uniformizer `ϖ` of `R` (through
`R ≅ Γ(Spec R, ⊤) → Γ(X, ⊤) → 𝒪_{X,η}`) generates the maximal ideal of the stalk of `X` at `η`. -/
theorem maximalIdeal_stalk_eq_span_of_smooth_of_generic_specialFiber {η : X}
    (hη : f η = IsLocalRing.closedPoint R)
    (hgen : ∀ y, y ⤳ η → f y = IsLocalRing.closedPoint R → y = η) {ϖ : R} (hϖ : Irreducible ϖ) :
    maximalIdeal (X.presheaf.stalk η) =
      Ideal.span {((Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ η trivial) ϖ} :=
  (isDiscreteValuationRing_stalk_aux f hη hgen).2 ϖ hϖ

end AlgebraicGeometry
