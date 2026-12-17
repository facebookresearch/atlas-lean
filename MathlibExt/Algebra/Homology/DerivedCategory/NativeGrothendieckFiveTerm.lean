/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativePostnikovFiveTermMiddle
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeGrothendieckPostnikov
import Mathlib.Tactic

/-!
# The native Grothendieck five-term sequence on its original target

The original object is sent through the two native right-derived functors.
The Postnikov five-term sequence of that actual connective image reads the
successive ordinary R^pG(R^qF(X)) terms through the existing native E2 Isos.
Its ordinary degree-one and degree-two targets are the cohomology of that
same iterated derived image. An acyclic-composition identification with
R^(1,2)(F composed with G) is a separate theorem, not an input here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD uA vA wA

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wD} D] [EnoughInjectives D]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  [LocallySmall.{vA} A] [WellPowered.{vA} A] [HasWidePullbacks.{vA} A]
  [HasCoproducts.{vA} A]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ A) [G.Additive]

private abbrev Y (X : C) := (nativeGrothendieckPostnikovInputFunctor F).obj X
local instance inputGE (X : C) : (Y F X).IsGE 0 := F.nativeGrothendieckPostnikovInput_isGE X

/-- **Actual iterated ordinary cohomology target.** This is degree-n
cohomology of the original object after its two native right-derived functors.

Source: derived here. -/
abbrev nativeGrothendieckFiveTermTarget (X : C) (n : ℤ) : A :=
  (DerivedCategory.Plus.homologyFunctor A n).obj
    (G.rightDerivedFunctorPlus.obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj X)))

/-- **Initial ordinary five-term map.** The actual E2(1,0) term reads
R^1G(R^0F(X)) and maps into the original degree-one target.

Source: derived here. -/
def nativeGrothendieckFiveTermFirst (X : C) :
    (G.rightDerived 1).obj ((F.rightDerived 0).obj X) ⟶
      nativeGrothendieckFiveTermTarget F G X 1 := by
  exact (nativeGrothendieckPostnikovE2Iso F G X 1 0).inv ≫
    G.nativePostnikovFiveTermFirstMap (Y F X)

/-- **Ordinary degree-one quotient edge.** The same original target maps
through the native zero-column edge into R^0G(R^1F(X)).

Source: derived here. -/
def nativeGrothendieckFiveTermDegreeOne (X : C) :
    nativeGrothendieckFiveTermTarget F G X 1 ⟶
      (G.rightDerived 0).obj ((F.rightDerived 1).obj X) := by
  exact G.nativePostnikovFiveTermDegreeOneMap (Y F X) ≫
    (nativeGrothendieckPostnikovE2Iso F G X 0 1).hom

/-- **Original ordinary transgression.** Conjugate the actual native d2
map by the existing ordinary E2 Isos, retaining its original sign and shape.

Source: derived here. -/
def nativeGrothendieckFiveTermTransgression (X : C) :
    (G.rightDerived 0).obj ((F.rightDerived 1).obj X) ⟶
      (G.rightDerived 2).obj ((F.rightDerived 0).obj X) :=
  (nativeGrothendieckPostnikovE2Iso F G X 0 1).inv ≫
    G.nativePostnikovTransgression (Y F X) ≫
      (nativeGrothendieckPostnikovE2Iso F G X 2 0).hom

/-- **Original degree-two image edge.** The native d2 quotient and
first-row edge map R^2G(R^0F(X)) into the original degree-two target.

Source: derived here. -/
def nativeGrothendieckFiveTermDegreeTwo (X : C) :
    (G.rightDerived 2).obj ((F.rightDerived 0).obj X) ⟶
      nativeGrothendieckFiveTermTarget F G X 2 := by
  exact (nativeGrothendieckPostnikovE2Iso F G X 2 0).inv ≫
    G.nativePostnikovFiveTermDegreeTwoMap (Y F X)

/-- **Native initial five-term row.** The original first and degree-one
maps have zero composite through the native Postnikov exact row.

Source: derived here. -/
def nativeGrothendieckFiveTermInitialRow (X : C) : ShortComplex A := by
  refine ShortComplex.mk (nativeGrothendieckFiveTermFirst F G X)
    (nativeGrothendieckFiveTermDegreeOne F G X) ?_
  simp only [nativeGrothendieckFiveTermFirst, nativeGrothendieckFiveTermDegreeOne,
    Category.assoc,
    (G.nativePostnikovFiveTermInitialRow (Y F X)).zero_assoc, zero_comp, comp_zero]

/-- **Native transgression kernel row.** The original degree-one map
followed by the actual ordinary transgression has zero composite.

Source: derived here. -/
def nativeGrothendieckFiveTermKernelRow (X : C) : ShortComplex A := by
  refine ShortComplex.mk (nativeGrothendieckFiveTermDegreeOne F G X)
    (nativeGrothendieckFiveTermTransgression F G X) ?_
  simp only [nativeGrothendieckFiveTermDegreeOne, nativeGrothendieckFiveTermTransgression,
    Category.assoc, Iso.hom_inv_id_assoc,
    (G.nativePostnikovFiveTermDegreeOneRow (Y F X)).zero_assoc, zero_comp]

/-- **Native transgression quotient row.** The actual transgression
followed by the original degree-two edge has zero composite.

Source: derived here. -/
def nativeGrothendieckFiveTermCokernelRow (X : C) : ShortComplex A := by
  refine ShortComplex.mk (nativeGrothendieckFiveTermTransgression F G X)
    (nativeGrothendieckFiveTermDegreeTwo F G X) ?_
  simp only [nativeGrothendieckFiveTermTransgression, nativeGrothendieckFiveTermDegreeTwo,
    Category.assoc, Iso.hom_inv_id_assoc,
    (G.nativePostnikovFiveTermDegreeTwoRow (Y F X)).zero_assoc,
    (G.nativePostnikovFiveTermDegreeTwoRow (Y F X)).zero, comp_zero]

/-- **Exactness at the original degree-one target.** Transport the same
native Postnikov row through the ordinary E2 Isos.

Source: derived here. -/
theorem nativeGrothendieckFiveTermInitialRow_exact (X : C) :
    (nativeGrothendieckFiveTermInitialRow F G X).Exact := by
  let e : G.nativePostnikovFiveTermInitialRow (Y F X) ≅
      nativeGrothendieckFiveTermInitialRow F G X :=
    ShortComplex.isoMk (nativeGrothendieckPostnikovE2Iso F G X 1 0)
      (Iso.refl _) (nativeGrothendieckPostnikovE2Iso F G X 0 1)
      (by simp [nativeGrothendieckFiveTermInitialRow,
        nativeGrothendieckFiveTermFirst, Category.assoc])
      (by simp [nativeGrothendieckFiveTermInitialRow,
        nativeGrothendieckFiveTermDegreeOne, Category.assoc])
  exact (ShortComplex.exact_iff_of_iso e).mp
    (G.nativePostnikovFiveTermInitialRow_exact (Y F X))

/-- **Exactness at R^0G(R^1F(X)).** The genuine d2-kernel identification
and original ordinary target edge supply the middle exactness.

Source: derived here. -/
theorem nativeGrothendieckFiveTermKernelRow_exact (X : C) :
    (nativeGrothendieckFiveTermKernelRow F G X).Exact := by
  let e : G.nativePostnikovFiveTermDegreeOneRow (Y F X) ≅
      nativeGrothendieckFiveTermKernelRow F G X :=
    ShortComplex.isoMk (Iso.refl _) (nativeGrothendieckPostnikovE2Iso F G X 0 1)
      (nativeGrothendieckPostnikovE2Iso F G X 2 0)
      (by simp [nativeGrothendieckFiveTermKernelRow,
        nativeGrothendieckFiveTermDegreeOne, Category.assoc])
      (by simp [nativeGrothendieckFiveTermKernelRow,
        nativeGrothendieckFiveTermTransgression, Category.assoc])
  exact (ShortComplex.exact_iff_of_iso e).mp
    (G.nativePostnikovFiveTermDegreeOneRow_exact (Y F X))

/-- **Exactness at R^2G(R^0F(X)).** The genuine d2-cokernel identification
and original image edge supply the terminal exactness.

Source: derived here. -/
theorem nativeGrothendieckFiveTermCokernelRow_exact (X : C) :
    (nativeGrothendieckFiveTermCokernelRow F G X).Exact := by
  let e : G.nativePostnikovFiveTermDegreeTwoRow (Y F X) ≅
      nativeGrothendieckFiveTermCokernelRow F G X :=
    ShortComplex.isoMk (nativeGrothendieckPostnikovE2Iso F G X 0 1)
      (nativeGrothendieckPostnikovE2Iso F G X 2 0) (Iso.refl _)
      (by simp [nativeGrothendieckFiveTermCokernelRow,
        nativeGrothendieckFiveTermTransgression, Category.assoc])
      (by simp [nativeGrothendieckFiveTermCokernelRow,
        nativeGrothendieckFiveTermDegreeTwo, Category.assoc])
  exact (ShortComplex.exact_iff_of_iso e).mp
    (G.nativePostnikovFiveTermDegreeTwoRow_exact (Y F X))

/-- **Monic initial map.** The native first-pole edge is monic and the
ordinary E2 coefficient comparison is an isomorphism.

Source: derived here. -/
instance nativeGrothendieckFiveTermFirst_mono (X : C) :
    Mono (nativeGrothendieckFiveTermFirst F G X) := by
  unfold nativeGrothendieckFiveTermFirst
  infer_instance

end CategoryTheory.Functor
