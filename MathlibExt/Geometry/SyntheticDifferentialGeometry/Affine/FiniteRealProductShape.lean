/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Idempotents
public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ReductionPresheaf

/-!
# Coreduced representables of finite products of the real algebra

An algebra homomorphism from a finite product of copies of `ℝ` is determined by the images
of the coordinate idempotents. The complete orthogonal family of images lifts uniquely across
the nilradical quotient of a test algebra. Thus the shape unit of the represented affine
locus is invertible, including for the empty product.
-/

noncomputable section

open CategoryTheory Opposite CommAlgCat

namespace SyntheticDifferentialGeometry.Affine

universe w

private abbrev productAlgebra (I : Type) := CommAlgCat.of ℝ (I → ℝ)
private abbrev productPresheaf (I : Type) : Presheaf.{w} :=
  uliftYoneda.{w}.obj (op (productAlgebra I))
private abbrev red (A : CommAlgCat.{0} ℝ) := (reductionFunctor ℝ).obj A
private abbrev q (A : CommAlgCat.{0} ℝ) := (reductionUnit ℝ).app A

section Points

variable {I : Type} [Fintype I] [DecidableEq I] {A : CommAlgCat.{0} ℝ}

private theorem point_ext {J : Type} [Finite J] [DecidableEq J] {f g : productAlgebra J ⟶ A}
    (h : ∀ i : J, f (Pi.single i 1) = g (Pi.single i 1)) : f = g := by
  let := Fintype.ofFinite J
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  have hx := pi_eq_sum_univ' (R := ℝ) x
  calc
    f.hom x = ∑ i, x i • f (Pi.single i 1) := by
      conv_lhs => rw [hx]
      simp only [map_sum, map_smul]
    _ = ∑ i, x i • g (Pi.single i 1) := by simp only [h]
    _ = g.hom x := by
      conv_rhs => rw [hx]
      simp only [map_sum, map_smul]

private def pointFamily (f : productAlgebra I ⟶ A) :
    {e : I → A // CompleteOrthogonalIdempotents e} :=
  ⟨fun i ↦ f (Pi.single i 1),
    (CompleteOrthogonalIdempotents.single (fun _ : I ↦ ℝ)).map f.hom.toRingHom⟩

private def familyPoint (e : I → A) (he : CompleteOrthogonalIdempotents e) :
    productAlgebra I ⟶ A := by
  let J (i : I) := Ideal.span ({1 - e i} : Set A)
  let projections : A →ₐ[ℝ] (∀ i : I, A ⧸ J i) :=
    AlgHom.pi fun i ↦ Ideal.Quotient.mkₐ ℝ (J i)
  let decomposition := AlgEquiv.ofBijective projections he.bijective_pi
  let coordinates : (I → ℝ) →ₐ[ℝ] (∀ i : I, A ⧸ J i) :=
    AlgHom.pi fun i ↦ (Algebra.ofId ℝ (A ⧸ J i)).comp (Pi.evalAlgHom ℝ (fun _ : I ↦ ℝ) i)
  exact CommAlgCat.ofHom (decomposition.symm.toAlgHom.comp coordinates)

private theorem familyPoint_single (e : I → A) (he : CompleteOrthogonalIdempotents e) (i : I) :
    familyPoint e he (Pi.single i 1) = e i := by
  let J (j : I) := Ideal.span ({1 - e j} : Set A)
  let projections : A →ₐ[ℝ] (∀ j : I, A ⧸ J j) :=
    AlgHom.pi fun j ↦ Ideal.Quotient.mkₐ ℝ (J j)
  let decomposition := AlgEquiv.ofBijective projections he.bijective_pi
  apply decomposition.injective
  change decomposition (decomposition.symm _) = decomposition (e i)
  rw [decomposition.apply_symm_apply]
  funext j
  change algebraMap ℝ (A ⧸ J j) ((Pi.single (M := fun _ ↦ ℝ) i 1) j) =
    Ideal.Quotient.mk (J j) (e i)
  by_cases hij : i = j
  · subst j
    rw [Pi.single_eq_same, map_one]
    exact (Ideal.Quotient.eq.mpr (show 1 - e i ∈ J i from Ideal.mem_span_singleton_self _))
  · rw [Pi.single_eq_of_ne (Ne.symm hij), map_zero]
    apply Eq.symm
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have h := (J j).mul_mem_left (e i) (Ideal.mem_span_singleton_self (1 - e j))
    simpa only [mul_sub, mul_one, he.ortho hij, sub_zero] using h

public section

/-- Maps from the real product algebra are classified by the complete orthogonal family of
images of the coordinate idempotents. -/
def finiteRealProductPointEquiv (I : Type) [Fintype I] [DecidableEq I]
    (A : CommAlgCat.{0} ℝ) :
    (CommAlgCat.of ℝ (I → ℝ) ⟶ A) ≃ {e : I → A // CompleteOrthogonalIdempotents e} where
  toFun := pointFamily
  invFun e := familyPoint e.1 e.2
  left_inv _f := point_ext (fun i ↦ familyPoint_single _ _ i)
  right_inv _e := Subtype.ext (funext fun i ↦ familyPoint_single _ _ i)

/-- The point classification reads the image of `Pi.single i 1` at coordinate `i`. -/
@[simp]
theorem finiteRealProductPointEquiv_apply (f : CommAlgCat.of ℝ (I → ℝ) ⟶ A) (i : I) :
    (finiteRealProductPointEquiv I A f).1 i = f (Pi.single i 1) := by
  unfold finiteRealProductPointEquiv
  rfl

end

end Points

private theorem reductionKer_nilpotent (A : CommAlgCat.{0} ℝ) :
    ∀ x ∈ RingHom.ker (q A).hom.toRingHom, IsNilpotent x := by
  intro x hx
  exact mem_nilradical.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)

private theorem reduction_idempotent_inj {A : CommAlgCat.{0} ℝ} {x y : A}
    (hx : IsIdempotentElem x) (hy : IsIdempotentElem y) (h : q A x = q A y) : x = y := by
  apply eq_of_isNilpotent_sub_of_isIdempotentElem hx hy
  apply reductionKer_nilpotent A
  change (q A).hom (x - y) = 0
  rw [map_sub, sub_eq_zero]
  exact h

private theorem reduction_bijective (I : Type) [Finite I] (A : CommAlgCat.{0} ℝ) :
    Function.Bijective ((· ≫ q A) : (productAlgebra I ⟶ A) → (productAlgebra I ⟶ red A)) := by
  classical
  let := Fintype.ofFinite I
  constructor
  · intro f g hfg
    apply point_ext
    intro i
    exact reduction_idempotent_inj ((pointFamily f).2.idem i) ((pointFamily g).2.idem i)
      (congrArg (fun h : productAlgebra I ⟶ red A ↦ h (Pi.single i 1)) hfg)
  · intro f
    let e := pointFamily f
    obtain ⟨lifted, hlifted, hq⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker
      (q A).hom.toRingHom (reductionKer_nilpotent A) e.2
      (fun i ↦ Ideal.Quotient.mk_surjective (e.1 i))
    refine ⟨familyPoint lifted hlifted, point_ext fun i ↦ ?_⟩
    change q A (familyPoint lifted hlifted (Pi.single i 1)) = f (Pi.single i 1)
    rw [familyPoint_single]
    exact congrFun hq i

public section

/-- The shape unit of the actual affine representable of a finite product of copies of `ℝ`
is invertible. No nonemptiness hypothesis is needed on the finite index type. -/
def finiteRealProductShapeUnitIso (I : Type) [Finite I] :
    uliftYoneda.{w}.obj (op (CommAlgCat.of ℝ (I → ℝ))) ≅
      infinitesimalShape.obj (uliftYoneda.{w}.obj (op (CommAlgCat.of ℝ (I → ℝ)))) := by
  let P := productPresheaf.{w} I
  have h (U : Locusᵒᵖ) : IsIso ((shapeUnit.app P).app U) := by
    apply (isIso_iff_bijective _).mpr
    let A := U.unop.unop
    have hq := reduction_bijective I A
    constructor
    · intro x y hxy
      apply ULift.ext
      apply Quiver.Hom.unop_inj
      exact hq.1 (congrArg (fun z : (infinitesimalShape.obj P).obj U ↦ z.down.unop) hxy)
    · intro z
      obtain ⟨x, hx⟩ := hq.2 z.down.unop
      refine ⟨ULift.up x.op, ?_⟩
      apply ULift.ext
      apply Quiver.Hom.unop_inj
      exact hx
  letI : IsIso (shapeUnit.app P) := NatIso.isIso_of_isIso_app _
  exact asIso (shapeUnit.app P)

/-- The isomorphism has the original shape unit as its forward map. -/
@[simp]
theorem finiteRealProductShapeUnitIso_hom (I : Type) [Finite I] :
    (finiteRealProductShapeUnitIso.{w} I).hom = shapeUnit.app _ := by
  unfold finiteRealProductShapeUnitIso
  rfl

/-- At an affine test algebra, the forward map of the shape unit is postcomposition with
its actual nilradical quotient. -/
theorem finiteRealProductShapeUnitIso_hom_app (I : Type) [Finite I] (A : CommAlgCat.{0} ℝ)
    (f : CommAlgCat.of ℝ (I → ℝ) ⟶ A) :
    ((finiteRealProductShapeUnitIso.{w} I).hom.app (op (op A)) (ULift.up f.op)).down.unop =
      f ≫ (reductionUnit ℝ).app A := by
  rw [finiteRealProductShapeUnitIso_hom]
  rfl

/-- The coordinate family of the inverse image of an actual reduced point is the unique
complete orthogonal idempotent family lifting its coordinate family through the nilradical
quotient of the test algebra. -/
theorem finiteRealProductShapeUnitIso_inv_app (I : Type) [Fintype I] [DecidableEq I]
    (A : CommAlgCat.{0} ℝ) (f : CommAlgCat.of ℝ (I → ℝ) ⟶ (reductionFunctor ℝ).obj A) :
    let lifted := ((finiteRealProductShapeUnitIso.{w} I).inv.app (op (op A))
      (ULift.up f.op)).down.unop
    let e : I → A := fun i ↦ lifted (Pi.single i 1)
    CompleteOrthogonalIdempotents e ∧ (∀ i, (reductionUnit ℝ).app A (e i) = f (Pi.single i 1)) ∧
      ∀ e' : I → A, CompleteOrthogonalIdempotents e' →
        (∀ i, (reductionUnit ℝ).app A (e' i) = f (Pi.single i 1)) → e' = e := by
  let iso := finiteRealProductShapeUnitIso.{w} I
  let U : Locusᵒᵖ := op (op A)
  let z : (infinitesimalShape.obj (productPresheaf I)).obj U := ULift.up f.op
  let lifted := (iso.inv.app U z).down.unop
  have hf : lifted ≫ q A = f := by
    have h := congrArg (fun α ↦ (α z).down.unop) (iso.inv_hom_id_app U)
    change (iso.hom.app U (iso.inv.app U z)).down.unop = f at h
    rw [show iso.hom = shapeUnit.app _ from finiteRealProductShapeUnitIso_hom I] at h
    change lifted ≫ q A = f at h
    exact h
  have hq (i : I) : q A (lifted (Pi.single i 1)) = f (Pi.single i 1) :=
    congrArg (fun g : productAlgebra I ⟶ red A ↦ g (Pi.single i 1)) hf
  refine ⟨(pointFamily lifted).2, hq, fun e' he' hq' ↦ funext fun i ↦ ?_⟩
  exact reduction_idempotent_inj (he'.idem i) ((pointFamily lifted).2.idem i)
    ((hq' i).trans (hq i).symm)

end

end SyntheticDifferentialGeometry.Affine
