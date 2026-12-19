/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.Functor
public import MathlibExt.Algebra.Homology.HomotopyCofiberSplitting

/-!
# Cofibers whose represented source terms are zero

The native cofiber at i represents the source term at j only when the
shape has an outgoing relation i → j. If all those source terms are zero,
the target inclusion is an actual isomorphism of complexes. Source terms
at indices without a predecessor need not be zero. In particular, a
complex supported in the initial degree of a nonnegative cochain shape
may have a nonzero cofiber even when its arrow is the identity.

The comparison is natural on the full subcategory of arrows with this
source property. The existing zero-source comparison is recovered when
the entire source complex is zero.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G : HomologicalComplex C c}

/-- Every source term that occurs as an outgoing next term is zero. -/
def SourceNextZero (F : HomologicalComplex C c) : Prop :=
  ∀ i j, c.Rel i j → IsZero (F.X j)

/-- The native target term identifies with the corresponding cofiber
term when every represented source term is zero. -/
def targetTermIsoOfSourceNextZero (φ : F ⟶ G) [HasHomotopyCofiber φ]
    (hF : SourceNextZero F) (i : ι) : G.X i ≅ (homotopyCofiber φ).X i :=
  if hi : c.Rel i (c.next i) then
    haveI := HasHomotopyCofiber.hasBinaryBiproduct φ i (c.next i) hi
    isoZeroBiprod (hF i (c.next i) hi) ≪≫ (XIsoBiprod φ i (c.next i) hi).symm
  else
    (XIso φ i hi).symm

@[simp]
theorem targetTermIsoOfSourceNextZero_hom (φ : F ⟶ G) [HasHomotopyCofiber φ]
    (hF : SourceNextZero F) (i : ι) :
    (targetTermIsoOfSourceNextZero φ hF i).hom = inrX φ i := by
  by_cases hi : c.Rel i (c.next i)
  · haveI := HasHomotopyCofiber.hasBinaryBiproduct φ i (c.next i) hi
    simp [targetTermIsoOfSourceNextZero, hi, inrX]
  · simp [targetTermIsoOfSourceNextZero, hi, inrX]

@[simp]
theorem targetTermIsoOfSourceNextZero_inv (φ : F ⟶ G) [HasHomotopyCofiber φ]
    (hF : SourceNextZero F) (i : ι) :
    (targetTermIsoOfSourceNextZero φ hF i).inv = sndX φ i := by
  by_cases hi : c.Rel i (c.next i)
  · haveI := HasHomotopyCofiber.hasBinaryBiproduct φ i (c.next i) hi
    simp [targetTermIsoOfSourceNextZero, hi, sndX]
  · simp [targetTermIsoOfSourceNextZero, hi, sndX]

/-- An actual complex isomorphism from the target to the native cofiber,
under the represented-source-term condition. -/
def targetIsoOfSourceNextZero (φ : F ⟶ G) [HasHomotopyCofiber φ]
    (hF : SourceNextZero F) : G ≅ homotopyCofiber φ :=
  HomologicalComplex.Hom.isoOfComponents (targetTermIsoOfSourceNextZero φ hF)
    (fun i j hij => by
      simpa only [targetTermIsoOfSourceNextZero_hom] using
        (inr φ).comm i j)

@[simp]
theorem targetIsoOfSourceNextZero_hom (φ : F ⟶ G) [HasHomotopyCofiber φ]
    (hF : SourceNextZero F) : (targetIsoOfSourceNextZero φ hF).hom = inr φ := by
  ext i
  exact targetTermIsoOfSourceNextZero_hom φ hF i

@[simp]
theorem targetIsoOfSourceNextZero_inv_f (φ : F ⟶ G) [HasHomotopyCofiber φ]
    (hF : SourceNextZero F) (i : ι) :
    (targetIsoOfSourceNextZero φ hF).inv.f i = sndX φ i :=
  targetTermIsoOfSourceNextZero_inv φ hF i

variable [HasBinaryBiproducts C]

/-- A zero source has zero represented next terms. -/
theorem sourceNextZero_of_isZero (hF : IsZero F) : SourceNextZero F :=
  fun _ j _ => Functor.map_isZero (HomologicalComplex.eval C c j) hF

/-- The stronger source-term comparison recovers the canonical
zero-source comparison through its native target inclusion. -/
theorem targetIsoOfSourceNextZero_eq_zeroSourceIso_symm (φ : F ⟶ G) (hF : IsZero F) :
    targetIsoOfSourceNextZero φ (sourceNextZero_of_isZero hF) =
      (zeroSourceIso φ hF).symm := by
  apply Iso.ext
  rw [targetIsoOfSourceNextZero_hom]
  rfl

/-- Arrows whose represented source next terms are zero. -/
def isZeroNextSourceArrow : ObjectProperty (Arrow (HomologicalComplex C c)) :=
  fun φ => SourceNextZero φ.left

/-- The full subcategory of arrows with zero represented source terms. -/
abbrev ZeroNextSourceArrow :=
  (isZeroNextSourceArrow (C := C) (c := c)).FullSubcategory

namespace ZeroNextSourceArrow

/-- Forget the condition on represented source terms. -/
abbrev inclusion : ZeroNextSourceArrow (C := C) (c := c) ⥤
    Arrow (HomologicalComplex C c) :=
  ObjectProperty.ι (isZeroNextSourceArrow (C := C) (c := c))

/-- The target is naturally isomorphic to the cofiber on this
subcategory, for every complex shape. -/
def targetToCofiberNatIso :
    inclusion (C := C) (c := c) ⋙ Arrow.rightFunc ≅
      inclusion (C := C) (c := c) ⋙ homotopyCofiberFunctorAnyShape :=
  NatIso.ofComponents (fun φ => targetIsoOfSourceNextZero φ.obj.hom φ.property)
    (fun {φ ψ} a => by
      change a.hom.right ≫ (targetIsoOfSourceNextZero ψ.obj.hom ψ.property).hom =
        (targetIsoOfSourceNextZero φ.obj.hom φ.property).hom ≫
          mapArrowHomAnyShape a.hom
      rw [targetIsoOfSourceNextZero_hom, targetIsoOfSourceNextZero_hom]
      exact (inr_mapArrowHomAnyShape a.hom).symm)

end ZeroNextSourceArrow

end HomologicalComplex.homotopyCofiber
