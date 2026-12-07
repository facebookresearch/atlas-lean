/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.FinitelyPresentedEtaleShape

/-!
# Formal étaleness of coreduced affine representables

The actual affine shape unit of a representable tests postcomposition with the
nilradical quotient at every affine stage. For a quotient by a nil ideal, the
reductions of the original stage and of its quotient are canonically isomorphic.
If the representable is coreduced, its two shape components thus give unique lifting
across the nil quotient. In particular it satisfies the formal étaleness criterion.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite CommAlgCat

namespace SyntheticDifferentialGeometry.Affine

section NilQuotient

variable {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]

/-- Under a quotient by a nil ideal, the image of the nilradical is the nilradical of the
quotient. -/
theorem nilradical_map_mk_of_le (I : Ideal T) (hI : I ≤ nilradical T) :
    (nilradical T).map (Ideal.Quotient.mk I) = nilradical (T ⧸ I) := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    exact mem_nilradical.mpr ((mem_nilradical.mp ha).map (Ideal.Quotient.mk I))
  · intro a ha
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨n, hn⟩ := mem_nilradical.mp ha
    have h : b ^ n ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp
      ((map_pow (Ideal.Quotient.mk I) b n).trans hn)
    obtain ⟨m, hm⟩ := mem_nilradical.mp (hI h)
    exact Ideal.mem_map_of_mem _ (mem_nilradical.mpr ⟨n * m, (pow_mul b n m).trans hm⟩)

/-- The third isomorphism theorem identifies the original reduction with the reduction
of the quotient by a nil ideal. -/
def quotientReductionEquiv (I : Ideal T) (hI : I ≤ nilradical T) :
    (T ⧸ nilradical T) ≃ₐ[R] ((T ⧸ I) ⧸ nilradical (T ⧸ I)) :=
  (DoubleQuot.quotQuotEquivQuotOfLEₐ R hI).symm.trans
    (Ideal.quotientEquivAlgOfEq R (nilradical_map_mk_of_le I hI))

/-- The comparison takes a class represented by `t` to the class of the image of `t` under
the original quotient map. -/
@[simp]
theorem quotientReductionEquiv_mk (I : Ideal T) (hI : I ≤ nilradical T) (t : T) :
    quotientReductionEquiv (R := R) I hI (Ideal.Quotient.mk (nilradical T) t) =
      Ideal.Quotient.mk (nilradical (T ⧸ I)) (Ideal.Quotient.mk I t) := rfl

end NilQuotient

universe w

/-- If the representable shape unit is invertible, postcomposition with the actual
reduction quotient is bijective on algebra maps at every test algebra. -/
theorem bijective_reduction_comp_of_isIso_shapeUnit (A B : CommAlgCat.{0} ℝ)
    [IsIso (shapeUnit.app (uliftYoneda.{w}.obj (op A)))] :
    Function.Bijective ((Ideal.Quotient.mkₐ ℝ (nilradical B)).comp :
      (A →ₐ[ℝ] B) → A →ₐ[ℝ] B ⧸ nilradical B) := by
  let Y := uliftYoneda.{w}.obj (op A)
  let U : Locusᵒᵖ := op (op B)
  have h := (isIso_iff_bijective ((shapeUnit.app Y).app U)).mp inferInstance
  constructor
  · intro f g hfg
    have h' : (shapeUnit.app Y).app U (ULift.up (ofHom f).op) =
        (shapeUnit.app Y).app U (ULift.up (ofHom g).op) := by
      apply ULift.ext
      apply Quiver.Hom.unop_inj
      exact CommAlgCat.hom_ext hfg
    exact congrArg (fun x : Y.obj U ↦ x.down.unop.hom) (h.1 h')
  · intro g
    obtain ⟨f, hf⟩ := h.2 (ULift.up (ofHom g).op)
    exact ⟨f.down.unop.hom, congrArg (fun x ↦ x.down.unop.hom) hf⟩

/-- Coreducedness of a representable implies unique lifting across every quotient by a
nil ideal. The two reduction components are compared by the native quotient equivalence. -/
theorem bijective_nilQuotient_comp_of_isIso_shapeUnit (A : CommAlgCat.{0} ℝ)
    [IsIso (shapeUnit.app (uliftYoneda.{w}.obj (op A)))] {T : Type} [CommRing T] [Algebra ℝ T]
    (I : Ideal T) (hI : I ≤ nilradical T) :
    Function.Bijective ((Ideal.Quotient.mkₐ ℝ I).comp : (A →ₐ[ℝ] T) → A →ₐ[ℝ] T ⧸ I) := by
  let qT := Ideal.Quotient.mkₐ ℝ (nilradical T)
  let qQ := Ideal.Quotient.mkₐ ℝ (nilradical (T ⧸ I))
  let q := Ideal.Quotient.mkₐ ℝ I
  let e := quotientReductionEquiv (R := ℝ) I hI
  have hT := bijective_reduction_comp_of_isIso_shapeUnit.{w} A (of ℝ T)
  have hQ := bijective_reduction_comp_of_isIso_shapeUnit.{w} A (of ℝ (T ⧸ I))
  have hs (f : A →ₐ[ℝ] T) : qQ.comp (q.comp f) = e.toAlgHom.comp (qT.comp f) := by
    apply AlgHom.ext
    intro a
    exact (quotientReductionEquiv_mk (R := ℝ) I hI (f a)).symm
  constructor
  · intro f g h
    apply hT.1
    have hc := congrArg qQ.comp h
    change qQ.comp (q.comp f) = qQ.comp (q.comp g) at hc
    rw [hs, hs] at hc
    exact AlgHom.ext fun a ↦ e.injective (AlgHom.congr_fun hc a)
  · intro g
    obtain ⟨f, hf⟩ := hT.2 (e.symm.toAlgHom.comp (qQ.comp g))
    refine ⟨f, hQ.1 ?_⟩
    change qQ.comp (q.comp f) = qQ.comp g
    rw [hs, hf]
    exact AlgHom.ext fun a ↦ e.apply_symm_apply (qQ (g a))

/-- A coreduced affine representable is represented by a formally étale algebra.
The native square-zero criterion needs no finite presentation for this implication. -/
theorem formallyEtale_of_isIso_shapeUnit_yoneda (A : CommAlgCat.{0} ℝ)
    [IsIso (shapeUnit.app (uliftYoneda.{w}.obj (op A)))] : Algebra.FormallyEtale ℝ A := by
  apply (Algebra.FormallyEtale.iff_comp_bijective (R := ℝ) (A := A)).2
  intro T _ _ I hI
  apply bijective_nilQuotient_comp_of_isIso_shapeUnit.{w} A I
  intro x hx
  apply mem_nilradical.mpr
  have h := Ideal.pow_mem_pow hx 2
  rw [hI] at h
  exact ⟨2, h⟩

/-- For finitely presented real algebras, formal étaleness is equivalent to invertibility
of the actual affine representable shape unit. -/
theorem isIso_shapeUnit_yoneda_iff_formallyEtale (A : CommAlgCat.{0} ℝ)
    [Algebra.FinitePresentation ℝ A] :
    IsIso (shapeUnit.app (uliftYoneda.{w}.obj (op A))) ↔ Algebra.FormallyEtale ℝ A := by
  constructor
  · intro h
    let := h
    exact formallyEtale_of_isIso_shapeUnit_yoneda.{w} A
  · intro h
    let := h
    exact (finitelyPresentedEtaleShapeUnitIso.{w} A).isIso_hom

end SyntheticDifferentialGeometry.Affine
