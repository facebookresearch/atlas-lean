/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ReductionPresheaf

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.FormallyEtaleRepresentableShape

/-!
# Affine shape of finitely presented formally étale algebras

A map from a finitely presented formally smooth algebra lifts across the quotient by a nil ideal:
only the values of finitely many relations must first be killed. For uniqueness, formal
unramifiedness and finitely many generators suffice. In either argument the finite data lie in
a finitely generated nilpotent subideal, without requiring the original ideal to be nilpotent.
Applied to nilradical quotients, these results make the actual affine shape unit invertible.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite CommAlgCat

namespace SyntheticDifferentialGeometry.Affine

section NilIdeal

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]

/-- Lifting from a finitely presented formally smooth algebra across a nil ideal is possible:
first impose the finitely many relations modulo their nilpotent ideal of errors. -/
theorem exists_lift_quotient_of_le_nilradical [Algebra.FinitePresentation R S]
    [Algebra.FormallySmooth R S] (I : Ideal T) (hI : I ≤ nilradical T) (g : S →ₐ[R] T ⧸ I) :
    ∃ f : S →ₐ[R] T, (Ideal.Quotient.mkₐ R I).comp f = g := by
  obtain ⟨n, π, hπ, hker⟩ := Algebra.FinitePresentation.out (R := R) (A := S)
  obtain ⟨m, rel, hrel⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hker
  choose x hx using fun i : Fin n ↦
    Ideal.Quotient.mkₐ_surjective R I (g (π (MvPolynomial.X i)))
  let v : MvPolynomial (Fin n) R →ₐ[R] T := MvPolynomial.aeval x
  have hv : (Ideal.Quotient.mkₐ R I).comp v = g.comp π := by
    apply MvPolynomial.algHom_ext
    intro i
    change Ideal.Quotient.mkₐ R I (MvPolynomial.aeval x (MvPolynomial.X i)) = _
    rw [MvPolynomial.aeval_X]
    exact hx i
  let J : Ideal T := Ideal.span (Set.range (v ∘ rel))
  have hJI : J ≤ I := by
    apply Ideal.span_le.2
    rintro _ ⟨j, rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change ((Ideal.Quotient.mkₐ R I).comp v) (rel j) = 0
    rw [hv]
    have hj : rel j ∈ RingHom.ker π.toRingHom :=
      hrel ▸ Submodule.subset_span (Set.mem_range_self j)
    change π (rel j) = 0 at hj
    rw [AlgHom.comp_apply, hj, map_zero]
  have hJ : IsNilpotent J := (Ideal.FG.isNilpotent_iff_le_nilradical
    (Submodule.fg_span (Set.finite_range (v ∘ rel)) : J.FG)).2 (hJI.trans hI)
  have hvker : RingHom.ker π.toRingHom ≤
      RingHom.ker ((Ideal.Quotient.mkₐ R J).comp v).toRingHom := by
    rw [← hrel]
    apply Ideal.span_le.2
    rintro _ ⟨j, rfl⟩
    change Ideal.Quotient.mk J (v (rel j)) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))
  let G := AlgHom.liftOfSurjective π hπ ((Ideal.Quotient.mkₐ R J).comp v) hvker
  have hG : (Ideal.Quotient.factorₐ R hJI).comp G = g := by
    apply AlgHom.ext
    intro a
    obtain ⟨p, rfl⟩ := hπ a
    change Ideal.Quotient.factorₐ R hJI (G (π p)) = g (π p)
    rw [AlgHom.liftOfSurjective_apply]
    exact AlgHom.congr_fun hv p
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_lift J hJ G
  refine ⟨f, ?_⟩
  rw [← hG, ← hf, ← AlgHom.comp_assoc, Ideal.Quotient.factorₐ_comp_mk]

/-- Uniqueness across a nil quotient needs only finite generation of the source:
kill the differences of the chosen generators in one nilpotent ideal. -/
theorem injective_quotient_comp_of_le_nilradical [Algebra.FiniteType R S]
    [Algebra.FormallyUnramified R S] (I : Ideal T) (hI : I ≤ nilradical T) :
    Function.Injective ((Ideal.Quotient.mkₐ R I).comp : (S →ₐ[R] T) → S →ₐ[R] T ⧸ I) := by
  intro f g h
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R S)
  let delta (i : Fin n) := f (π (MvPolynomial.X i)) - g (π (MvPolynomial.X i))
  let J : Ideal T := Ideal.span (Set.range delta)
  have hJI : J ≤ I := by
    apply Ideal.span_le.2
    rintro _ ⟨i, rfl⟩
    exact Ideal.Quotient.eq.mp (AlgHom.congr_fun h (π (MvPolynomial.X i)))
  have hJ : IsNilpotent J := (Ideal.FG.isNilpotent_iff_le_nilradical
    (Submodule.fg_span (Set.finite_range delta) : J.FG)).2 (hJI.trans hI)
  apply Algebra.FormallyUnramified.lift_unique J hJ
  have he : ((Ideal.Quotient.mkₐ R J).comp f).comp π =
      ((Ideal.Quotient.mkₐ R J).comp g).comp π := by
    apply MvPolynomial.algHom_ext
    intro i
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self i))
  apply AlgHom.ext
  intro a
  obtain ⟨p, rfl⟩ := hπ a
  exact AlgHom.congr_fun he p

end NilIdeal

universe w

/-- For a finitely presented formally étale algebra, every component of its actual affine
shape unit is bijective, including at stages with nonnilpotent nilradical. -/
theorem bijective_shapeUnit_yoneda_app_of_finitelyPresentedEtale (A : CommAlgCat.{0} ℝ)
    [Algebra.FinitePresentation ℝ A] [Algebra.FormallyEtale ℝ A] (U : Locusᵒᵖ) :
    Function.Bijective ((shapeUnit.app (uliftYoneda.{w}.obj (op A))).app U) := by
  let B := U.unop.unop
  change Function.Bijective ((shapeUnit.app (uliftYoneda.{w}.obj (op A))).app (op (op B)))
  constructor
  · rintro ⟨f⟩ ⟨g⟩ h
    apply ULift.ext
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    apply injective_quotient_comp_of_le_nilradical (nilradical B) le_rfl
    exact congrArg (fun z : (infinitesimalShape.obj (uliftYoneda.{w}.obj (op A))).obj
        (op (op B)) ↦ z.down.unop.hom) h
  · rintro ⟨g⟩
    obtain ⟨f, hf⟩ := exists_lift_quotient_of_le_nilradical (nilradical B) le_rfl g.unop.hom
    refine ⟨ULift.up (ofHom f).op, ?_⟩
    apply ULift.ext
    apply Quiver.Hom.unop_inj
    rw [shapeUnit_yoneda_app_apply]
    exact CommAlgCat.hom_ext hf

/-- The actual affine representable is isomorphic to its shape for a finitely presented
formally étale algebra; the forward map is the shape unit. -/
def finitelyPresentedEtaleShapeUnitIso (A : CommAlgCat.{0} ℝ)
    [Algebra.FinitePresentation ℝ A] [Algebra.FormallyEtale ℝ A] :
    uliftYoneda.{w}.obj (op A) ≅ infinitesimalShape.obj (uliftYoneda.{w}.obj (op A)) := by
  have (U : Locusᵒᵖ) : IsIso ((shapeUnit.app (uliftYoneda.{w}.obj (op A))).app U) :=
    (isIso_iff_bijective _).mpr (bijective_shapeUnit_yoneda_app_of_finitelyPresentedEtale A U)
  haveI : IsIso (shapeUnit.app (uliftYoneda.{w}.obj (op A))) := NatIso.isIso_of_isIso_app _
  exact asIso (shapeUnit.app (uliftYoneda.{w}.obj (op A)))

/-- The forward morphism of the isomorphism is exactly the shape unit. -/
@[simp]
theorem finitelyPresentedEtaleShapeUnitIso_hom (A : CommAlgCat.{0} ℝ)
    [Algebra.FinitePresentation ℝ A] [Algebra.FormallyEtale ℝ A] :
    (finitelyPresentedEtaleShapeUnitIso.{w} A).hom = shapeUnit.app (uliftYoneda.{w}.obj (op A)) :=
  rfl

end SyntheticDifferentialGeometry.Affine
