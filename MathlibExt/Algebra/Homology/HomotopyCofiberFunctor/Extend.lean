/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.Functor
public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.HomotopySquare
public import MathlibExt.Algebra.Homology.Embedding.ExtendHomotopyCofiber

/-!
# Arbitrary-shape naturality of cofiber extension

Extension by zero along an incoming-closed shape embedding commutes
naturally with the arbitrary-shape cofiber arrow functor. The comparison
is the existing canonical `extendIso`; its object and sign conventions
are unchanged. No global predecessor condition is imposed in either shape.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]
  {ι : Type w} {ι' : Type w'} {c : ComplexShape ι} {c' : ComplexShape ι'}
  [DecidableRel c.Rel] [DecidableRel c'.Rel]
  (e : c.Embedding c') [e.IsTruncLE]

@[reassoc]
private theorem inrX_extendIso_hom_f {F G : HomologicalComplex C c}
    (φ : F ⟶ G) (i : ι) :
    inrX (HomologicalComplex.extendMap φ e) (e.f i) ≫ (extendIso φ e).hom.f (e.f i) =
      (G.extendXIso e rfl).hom ≫ inrX φ i ≫ ((homotopyCofiber φ).extendXIso e rfl).inv := by
  have h := HomologicalComplex.congr_hom (inr_extendIso_hom φ e) (e.f i)
  simpa only [HomologicalComplex.comp_f, inr_f,
    HomologicalComplex.extendMap_f (inr φ) e rfl] using h

@[reassoc]
private theorem inlX_extendIso_inv_f {F G : HomologicalComplex C c}
    (φ : F ⟶ G) (i j : ι) (hji : c.Rel j i) :
    inlX φ i j hji ≫ ((homotopyCofiber φ).extendXIso e rfl).inv ≫
      (extendIso φ e).inv.f (e.f j) =
        (F.extendXIso e rfl).inv ≫
          inlX (HomologicalComplex.extendMap φ e) (e.f i) (e.f j) (e.rel hji) := by
  apply (cancel_mono ((extendIso φ e).hom.f (e.f j))).1
  simp only [Category.assoc]
  rw [inlX_extendIso_hom_f φ e i j hji]
  simp [Category.assoc, ← HomologicalComplex.comp_f]

@[reassoc]
private theorem inrX_extendIso_inv_f {F G : HomologicalComplex C c}
    (φ : F ⟶ G) (i : ι) :
    inrX φ i ≫ ((homotopyCofiber φ).extendXIso e rfl).inv ≫
      (extendIso φ e).inv.f (e.f i) =
        (G.extendXIso e rfl).inv ≫
          inrX (HomologicalComplex.extendMap φ e) (e.f i) := by
  have hh := HomologicalComplex.congr_hom (inr_extendIso_hom φ e) (e.f i)
  change inrX (HomologicalComplex.extendMap φ e) (e.f i) ≫
      (extendIso φ e).hom.f (e.f i) =
        (HomologicalComplex.extendMap (inr φ) e).f (e.f i) at hh
  rw [HomologicalComplex.extendMap_f (inr φ) e rfl] at hh
  apply (cancel_mono ((extendIso φ e).hom.f (e.f i))).1
  simp only [Category.assoc]
  rw [hh]
  simp [Category.assoc, ← HomologicalComplex.comp_f]

/-- The canonical object comparison is natural for all strict arrow maps,
including shapes with initial or isolated degrees. -/
@[reassoc]
theorem extendIso_naturality_anyShape
    {φ ψ : Arrow (HomologicalComplex C c)} (a : φ ⟶ ψ) :
    mapArrowHomAnyShape ((e.extendFunctor C).mapArrow.map a) ≫ (extendIso ψ.hom e).hom =
      (extendIso φ.hom e).hom ≫ HomologicalComplex.extendMap (mapArrowHomAnyShape a) e := by
  let a' : Arrow.mk φ.hom ⟶ Arrow.mk ψ.hom := Arrow.homMk' a.left a.right (w := a.w)
  let ae : Arrow.mk (HomologicalComplex.extendMap φ.hom e) ⟶
      Arrow.mk (HomologicalComplex.extendMap ψ.hom e) :=
    Arrow.homMk' (HomologicalComplex.extendMap a.left e)
      (HomologicalComplex.extendMap a.right e) (w := by
        rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp]
        exact congrArg (fun f => HomologicalComplex.extendMap f e) a.w)
  change mapArrowHomAnyShape ae ≫ (extendIso ψ.hom e).hom =
    (extendIso φ.hom e).hom ≫ HomologicalComplex.extendMap (mapArrowHomAnyShape a') e
  apply (cancel_epi (extendIso φ.hom e).inv).1
  rw [Iso.inv_hom_id_assoc]
  ext i'
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi'
    apply (cancel_epi ((homotopyCofiber φ.hom).extendXIso e rfl).inv).1
    by_cases hi : c.Rel i (c.next i)
    · apply ext_from_X φ.hom (c.next i) i hi
      · rw [inlX_extendIso_inv_f_assoc e φ.hom (c.next i) i hi,
          inlX_mapArrowHomAnyShape_assoc ae (e.f (c.next i)) (e.f i) (e.rel hi),
          inlX_extendIso_hom_f_assoc ψ.hom e (c.next i) i hi,
          HomologicalComplex.extendMap_f (mapArrowHomAnyShape a') e rfl]
        simp [ae, a', HomologicalComplex.extendMap_f, Category.assoc]
      · rw [inrX_extendIso_inv_f_assoc e φ.hom i,
          inrX_mapArrowHomAnyShape_assoc ae (e.f i)]
        have hh := HomologicalComplex.congr_hom (inr_extendIso_hom ψ.hom e) (e.f i)
        change inrX (HomologicalComplex.extendMap ψ.hom e) (e.f i) ≫
            (extendIso ψ.hom e).hom.f (e.f i) =
          (HomologicalComplex.extendMap (inr ψ.hom) e).f (e.f i) at hh
        rw [hh, HomologicalComplex.extendMap_f (inr ψ.hom) e rfl,
          HomologicalComplex.extendMap_f (mapArrowHomAnyShape a') e rfl]
        simp [ae, a', HomologicalComplex.extendMap_f, Category.assoc]
    · apply ext_from_X' φ.hom i hi
      rw [inrX_extendIso_inv_f_assoc e φ.hom i,
        inrX_mapArrowHomAnyShape_assoc ae (e.f i)]
      have hh := HomologicalComplex.congr_hom (inr_extendIso_hom ψ.hom e) (e.f i)
      change inrX (HomologicalComplex.extendMap ψ.hom e) (e.f i) ≫
          (extendIso ψ.hom e).hom.f (e.f i) =
        (HomologicalComplex.extendMap (inr ψ.hom) e).f (e.f i) at hh
      rw [hh, HomologicalComplex.extendMap_f (inr ψ.hom) e rfl,
        HomologicalComplex.extendMap_f (mapArrowHomAnyShape a') e rfl]
      simp [ae, a', HomologicalComplex.extendMap_f, Category.assoc]
  · exact ((homotopyCofiber φ.hom).isZero_extend_X e i'
      (by simpa only [not_exists] using hi')).eq_of_src _ _

/-- The arbitrary-shape cofiber arrow functor commutes naturally with
extension through the original canonical extension isomorphisms. -/
def extendNatIsoAnyShape :
    (e.extendFunctor C).mapArrow ⋙ homotopyCofiberFunctorAnyShape ≅
      homotopyCofiberFunctorAnyShape (C := C) (c := c) ⋙ e.extendFunctor C :=
  NatIso.ofComponents (fun φ => extendIso φ.hom e)
    (fun a => extendIso_naturality_anyShape e a)

@[simp]
theorem extendNatIsoAnyShape_hom_app (φ : Arrow (HomologicalComplex C c)) :
    (extendNatIsoAnyShape (C := C) e).hom.app φ = (extendIso φ.hom e).hom := rfl

@[simp]
theorem extendNatIsoAnyShape_inv_app (φ : Arrow (HomologicalComplex C c)) :
    (extendNatIsoAnyShape (C := C) e).inv.app φ = (extendIso φ.hom e).inv := rfl

section HomotopySquare

variable {F G F' G' : HomologicalComplex C c} {φ : F ⟶ G} {ψ : F' ⟶ G'}
  {a : F ⟶ F'} {b : G ⟶ G'} (H : Homotopy (φ ≫ b) (a ≫ ψ))

/-- Extend the supplied square homotopy using native Homotopy.extend
and the actual composition equations for extension by zero. -/
def extendSquareHomotopy :
    Homotopy (HomologicalComplex.extendMap φ e ≫ HomologicalComplex.extendMap b e)
      (HomologicalComplex.extendMap a e ≫ HomologicalComplex.extendMap ψ e) :=
  (Homotopy.ofEq (HomologicalComplex.extendMap_comp φ b e).symm).trans
    ((H.extend e).trans (Homotopy.ofEq (HomologicalComplex.extendMap_comp a ψ e)))

@[simp]
theorem extendSquareHomotopy_hom (i j : ι) :
    (extendSquareHomotopy e H).hom (e.f i) (e.f j) =
      (F.extendXIso e rfl).hom ≫ H.hom i j ≫ (G'.extendXIso e rfl).inv := by
  simp [extendSquareHomotopy, Homotopy.trans, Homotopy.ofEq, Homotopy.extend_hom_eq]

/-- The same canonical cofiber extension comparison is natural for
specified homotopy squares on every complex shape. -/
@[reassoc]
theorem extendIso_homotopySquare_naturality_anyShape :
    mapOfHomotopyAnyShape (extendSquareHomotopy e H) ≫ (extendIso ψ e).hom =
      (extendIso φ e).hom ≫ HomologicalComplex.extendMap (mapOfHomotopyAnyShape H) e := by
  apply (cancel_epi (extendIso φ e).inv).1
  rw [Iso.inv_hom_id_assoc]
  ext i'
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi'
    apply (cancel_epi ((homotopyCofiber φ).extendXIso e rfl).inv).1
    by_cases hi : c.Rel i (c.next i)
    · apply ext_from_X φ (c.next i) i hi
      · rw [inlX_extendIso_inv_f_assoc e φ (c.next i) i hi,
          inlX_mapOfHomotopyAnyShape_f_assoc (extendSquareHomotopy e H)
            (e.f (c.next i)) (e.f i) (e.rel hi)]
        simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
        rw [inlX_extendIso_hom_f_assoc ψ e (c.next i) i hi,
          inrX_extendIso_hom_f_assoc e ψ i,
          extendSquareHomotopy_hom,
          HomologicalComplex.extendMap_f (mapOfHomotopyAnyShape H) e rfl]
        simp [HomologicalComplex.extendMap_f, Category.assoc,
          Preadditive.comp_add, Preadditive.add_comp]
      · rw [inrX_extendIso_inv_f_assoc e φ i,
          inrX_mapOfHomotopyAnyShape_f_assoc (extendSquareHomotopy e H) (e.f i),
          inrX_extendIso_hom_f_assoc e ψ i,
          HomologicalComplex.extendMap_f (mapOfHomotopyAnyShape H) e rfl]
        simp [HomologicalComplex.extendMap_f, Category.assoc]
    · apply ext_from_X' φ i hi
      rw [inrX_extendIso_inv_f_assoc e φ i,
        inrX_mapOfHomotopyAnyShape_f_assoc (extendSquareHomotopy e H) (e.f i),
        inrX_extendIso_hom_f_assoc e ψ i,
        HomologicalComplex.extendMap_f (mapOfHomotopyAnyShape H) e rfl]
      simp [HomologicalComplex.extendMap_f, Category.assoc]
  · exact ((homotopyCofiber φ).isZero_extend_X e i'
      (by simpa only [not_exists] using hi')).eq_of_src _ _

end HomotopySquare

end HomologicalComplex.homotopyCofiber
