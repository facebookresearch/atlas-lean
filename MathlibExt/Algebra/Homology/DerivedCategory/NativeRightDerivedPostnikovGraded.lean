/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovLowestEdge
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.Tactic

/-!
# Native graded quotients of original right-derived truncation images

Apply the native cokernel functor to the original successive image-level
map. This gives the graded quotient functor and retains its original
quotient projection under every input map.

At the original lower bound `a` in total degree `a`, the source level is
zero and the next level is the whole right-derived target. Hence the
lowest graded quotient is that original target, and the earned lowest
edge identifies it with `R⁰F(Hᵃ(X))`. This finite statement does not identify
arbitrary graded pieces with an infinity page.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits ComposableArrows

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- The original successive image-level maps form an arrow functor,
using the actual filtered morphisms of the native derived inputs. -/
def nativeRightDerivedPostnikovGradeArrowFunctor (n q : ℤ) :
    DerivedCategory.Plus C ⥤ Arrow D where
  obj X := Arrow.mk ((nativeRightDerivedPostnikovFilteredObject F X n).filtration.diagram.map
    (homOfLE (show q ≤ q+1 by omega)))
  map f := Arrow.homMk
    (nativeRightDerivedPostnikovFilteredMap F f n).natTrans.app q
    (nativeRightDerivedPostnikovFilteredMap F f n).natTrans.app (q+1)
    ((nativeRightDerivedPostnikovFilteredMap F f n).natTrans.naturality
      (homOfLE (show q ≤ q+1 by omega))).symm
  map_id X := by
    apply Arrow.hom_ext
    · exact congrArg (fun φ => φ.natTrans.app q)
        ((nativeRightDerivedPostnikovFilteredFunctor F n).map_id X)
    · exact congrArg (fun φ => φ.natTrans.app (q+1))
        ((nativeRightDerivedPostnikovFilteredFunctor F n).map_id X)
  map_comp f g := by
    apply Arrow.hom_ext
    · exact congrArg (fun φ => φ.natTrans.app q)
        ((nativeRightDerivedPostnikovFilteredFunctor F n).map_comp f g)
    · exact congrArg (fun φ => φ.natTrans.app (q+1))
        ((nativeRightDerivedPostnikovFilteredFunctor F n).map_comp f g)

/-- The native cokernel functor gives the actual graded quotients of
the original truncation-image filtration. -/
def nativeRightDerivedPostnikovGradeFunctor (n q : ℤ) : DerivedCategory.Plus C ⥤ D :=
  nativeRightDerivedPostnikovGradeArrowFunctor F n q ⋙ coker

/-- The original quotient projection is the native cokernel projection. -/
abbrev nativeRightDerivedPostnikovGradeπ
    (X : DerivedCategory.Plus C) (n q : ℤ) :
    (nativeRightDerivedPostnikovFilteredObject F X n).filtration.obj (q+1) ⟶
      (nativeRightDerivedPostnikovGradeFunctor F n q).obj X :=
  cokernel.π ((nativeRightDerivedPostnikovFilteredObject F X n).filtration.diagram.map
    (homOfLE (show q ≤ q+1 by omega)))

/-- Every input map preserves the original quotient projection through
the native cokernel natural transformation. -/
@[reassoc]
theorem nativeRightDerivedPostnikovGradeπ_naturality
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) (n q : ℤ) :
    (nativeRightDerivedPostnikovFilteredMap F f n).natTrans.app (q+1) ≫
        nativeRightDerivedPostnikovGradeπ F Y n q =
      nativeRightDerivedPostnikovGradeπ F X n q ≫
        (nativeRightDerivedPostnikovGradeFunctor F n q).map f :=
  (coker.π D).naturality ((nativeRightDerivedPostnikovGradeArrowFunctor F n q).map f)

/-- At the original lower bound, the source of the successive image
map is zero, so its actual cokernel projection is an isomorphism. -/
theorem nativeRightDerivedPostnikovGradeπ_lowest_isIso
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a] :
    IsIso (nativeRightDerivedPostnikovGradeπ F X a a) := by
  have hz := nativeRightDerivedPostnikovFilteredObject_isZero F X a a a le_rfl
  have hstep : (nativeRightDerivedPostnikovFilteredObject F X a).filtration.diagram.map
      (homOfLE (show a ≤ a+1 by omega)) = 0 := hz.eq_zero_of_src _
  dsimp only [nativeRightDerivedPostnikovGradeπ]
  rw [hstep]
  infer_instance

/-- The lowest graded quotient is the original right-derived target,
with inverse given by its original full-level image and quotient maps. -/
def nativeRightDerivedPostnikovLowestGradeTargetIso
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a] :
    (nativeRightDerivedPostnikovGradeFunctor F a a).obj X ≅
      (DerivedCategory.Plus.homologyFunctor D a).obj (F.rightDerivedFunctorPlus.obj X) := by
  letI := nativeRightDerivedPostnikovGradeπ_lowest_isIso F X a
  exact (asIso (nativeRightDerivedPostnikovGradeπ F X a a)).symm ≪≫
    nativeRightDerivedPostnikovFilteredObjectFullIso F X a (a+1) (by omega)

/-- The lowest grade retains the original image inclusion under its
original quotient projection. -/
@[reassoc]
theorem nativeRightDerivedPostnikovLowestGradeTargetIso_π
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a] :
    nativeRightDerivedPostnikovGradeπ F X a a ≫
        (nativeRightDerivedPostnikovLowestGradeTargetIso F X a).hom =
      (nativeRightDerivedPostnikovFilteredObject F X a).filtration.ι.app (a+1) := by
  letI := nativeRightDerivedPostnikovGradeπ_lowest_isIso F X a
  letI := nativeRightDerivedPostnikovFilteredObject_ι_isIso F X a (a+1) (by omega)
  simp only [nativeRightDerivedPostnikovLowestGradeTargetIso, Iso.trans_hom,
    Iso.symm_hom, asIso_inv, nativeRightDerivedPostnikovFilteredObjectFullIso,
    asIso_hom, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

/-- The original lowest grade is the ordinary degree-zero right-derived
value on the original lowest homology object. -/
def nativeRightDerivedPostnikovLowestGradeIso
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a] :
    (nativeRightDerivedPostnikovGradeFunctor F a a).obj X ≅
      (F.rightDerived 0).obj ((DerivedCategory.Plus.homologyFunctor C a).obj X) :=
  nativeRightDerivedPostnikovLowestGradeTargetIso F X a ≪≫
    nativeRightDerivedPostnikovLowestEdgeIso F X a

/-- Original input maps preserve the lowest target comparison and the
actual quotient projection, without an assumed filtered isomorphism. -/
@[reassoc]
theorem nativeRightDerivedPostnikovLowestGradeTargetIso_naturality
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) (a : ℤ) [X.IsGE a] [Y.IsGE a] :
    (nativeRightDerivedPostnikovGradeFunctor F a a).map f ≫
        (nativeRightDerivedPostnikovLowestGradeTargetIso F Y a).hom =
      (nativeRightDerivedPostnikovLowestGradeTargetIso F X a).hom ≫
        (DerivedCategory.Plus.homologyFunctor D a).map (F.rightDerivedFunctorPlus.map f) := by
  apply (cancel_epi (nativeRightDerivedPostnikovGradeπ F X a a)).1
  rw [← Category.assoc, ← nativeRightDerivedPostnikovGradeπ_naturality,
    Category.assoc, nativeRightDerivedPostnikovLowestGradeTargetIso_π,
    ← Category.assoc, nativeRightDerivedPostnikovLowestGradeTargetIso_π]
  exact (nativeRightDerivedPostnikovFilteredMap F f a).comm (a+1)

end CategoryTheory.Functor
