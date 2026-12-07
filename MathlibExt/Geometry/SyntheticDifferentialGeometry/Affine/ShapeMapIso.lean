/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ReductionPresheaf
import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ShapeRepresentableReduction

/-!
# Affine maps inverted by infinitesimal shape

An affine locus map induces an isomorphism of shaped representables exactly when its
nilradical-reduced map is an isomorphism. In particular, an algebra quotient induces an
isomorphism after shape if and only if the quotient ideal consists of nilpotent elements.
No single nilpotence exponent for the ideal is required.
-/

@[expose] public noncomputable section

open CategoryTheory CommAlgCat Opposite

namespace SyntheticDifferentialGeometry.Affine

universe w

private theorem isIso_of_shaped_reduced_map {A B : CommAlgCat.{0} ℝ}
    [IsReduced A] [IsReduced B] (f : A ⟶ B)
    (h : IsIso (infinitesimalShape.map (uliftYoneda.{w}.map f.op))) : IsIso f := by
  let := h
  have bij (U : CommAlgCat.{0} ℝ) :
      Function.Bijective (fun g : B ⟶ (reductionFunctor ℝ).obj U ↦ f ≫ g) := by
    let α := (infinitesimalShape.map (uliftYoneda.{w}.map f.op)).app (op (op U))
    have hα : IsIso α := inferInstance
    obtain ⟨hinj, hsurj⟩ := (isIso_iff_bijective α).mp hα
    constructor
    · intro g k he
      change f ≫ g = f ≫ k at he
      have he' : α (ULift.up g.op) = α (ULift.up k.op) := by
        change ULift.up (f ≫ g).op = ULift.up (f ≫ k).op
        rw [he]
      exact congrArg (fun a ↦ a.down.unop) (hinj he')
    · intro g
      obtain ⟨a, ha⟩ := hsurj (ULift.up g.op)
      exact ⟨a.down.unop, congrArg (fun b ↦ b.down.unop) ha⟩
  obtain ⟨a, ha⟩ := (bij A).2 ((reductionUnit ℝ).app A)
  change f ≫ a = (reductionUnit ℝ).app A at ha
  let g := a ≫ inv ((reductionUnit ℝ).app A)
  have hg : f ≫ g = 𝟙 A := by
    change f ≫ a ≫ inv ((reductionUnit ℝ).app A) = 𝟙 A
    rw [← Category.assoc, ha, IsIso.hom_inv_id]
  refine ⟨⟨g, hg, ?_⟩⟩
  apply (cancel_mono ((reductionUnit ℝ).app B)).mp
  apply (bij B).1
  simp only [Category.id_comp, ← Category.assoc, hg]

/-- Infinitesimal shape inverts the native Yoneda map of an affine locus map exactly when the
actual map of reduced loci is an isomorphism. The value universe of the presheaves is arbitrary. -/
theorem isIso_shapeMap_uliftYoneda_iff {X Y : Locus} (f : X ⟶ Y) :
    IsIso (infinitesimalShape.map (uliftYoneda.{w}.map f)) ↔ IsIso (locusReduction.map f) := by
  change IsIso ((uliftYoneda.{w} ⋙ infinitesimalShape).map f) ↔ _
  rw [← NatIso.isIso_map_iff shapeYonedaReductionNatIso.{w} f]
  change IsIso (infinitesimalShape.map (uliftYoneda.{w}.map (locusReduction.map f))) ↔
    IsIso (locusReduction.map f)
  constructor
  · intro h
    apply (isIso_unop_iff _).mp
    exact isIso_of_shaped_reduced_map ((reductionFunctor ℝ).map f.unop) h
  · intro h
    let := h
    infer_instance

private theorem isIso_reduction_quotient_iff {A : Type} [CommRing A] [Algebra ℝ A]
    (I : Ideal A) :
    IsIso ((reductionFunctor ℝ).map (ofHom (Ideal.Quotient.mkₐ ℝ I))) ↔ I ≤ nilradical A := by
  let f := (reductionFunctor ℝ).map (ofHom (Ideal.Quotient.mkₐ ℝ I))
  constructor
  · intro h
    let : IsIso f := h
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply (ConcreteCategory.bijective_of_isIso f).1
    change Ideal.Quotient.mk (nilradical (A ⧸ I)) (Ideal.Quotient.mk I a) = f 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero, map_zero]
    rfl
  · intro hI
    have hcomap : (nilradical (A ⧸ I)).comap (Ideal.Quotient.mk I) = I.radical := by
      rw [nilradical, Ideal.comap_radical, Ideal.zero_eq_bot,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    have hrad : I.radical ≤ nilradical A := by
      simpa only [nilradical, Ideal.radical_idem] using Ideal.radical_mono hI
    have hinj : Function.Injective f.hom := by
      apply (injective_iff_map_eq_zero f.hom).2
      intro x hx
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk (nilradical (A ⧸ I)) (Ideal.Quotient.mk I a) = 0 at hx
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply hrad
      rw [← hcomap]
      change Ideal.Quotient.mk I a ∈ nilradical (A ⧸ I)
      exact Ideal.Quotient.eq_zero_iff_mem.mp hx
    have hsurj : Function.Surjective f.hom := by
      intro y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨Ideal.Quotient.mk (nilradical A) a, rfl⟩
    exact (isoMk (AlgEquiv.ofBijective f.hom ⟨hinj, hsurj⟩)).isIso_hom

/-- Shape inverts the native map of representables induced by the opposite of the quotient
`A ⟶ A ⧸ I` if and only if every member of `I` is nilpotent. -/
theorem isIso_shapeMap_uliftYoneda_quotient_iff {A : Type} [CommRing A] [Algebra ℝ A]
    (I : Ideal A) :
    IsIso (infinitesimalShape.map (uliftYoneda.{w}.map (ofHom (Ideal.Quotient.mkₐ ℝ I)).op)) ↔
      I ≤ nilradical A :=
  (isIso_shapeMap_uliftYoneda_iff _).trans
    ((isIso_op_iff _).trans (isIso_reduction_quotient_iff I))

end SyntheticDifferentialGeometry.Affine
