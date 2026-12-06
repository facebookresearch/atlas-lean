/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber

/-!
# Coefficient naturality of homotopy cofibers

The native comparison between an additive functor applied to a homotopy
cofiber and the cofiber of the mapped arrow is natural in strict arrow
squares and in coefficient transformations. The latter transformations
may have noninvertible components. Comparisons for composite coefficient
functors agree with the successive native comparisons.

All shape boundaries are retained. The morphisms on cofibers use the
stated predecessor witness; the comparison itself is the native additive
functor comparison.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w uC vC uD vD uE vE

namespace HomologicalComplex.homotopyCofiber

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasBinaryBiproducts D]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {K L K' L' : HomologicalComplex C c} (φ : K ⟶ L)
  (F : C ⥤ D) [F.Additive]

@[simp]
lemma mapHomologicalComplexObjIso_hom_f (i : ι) :
    (mapHomologicalComplexObjIso φ F).hom.f i =
      (mapHomologicalComplexObjXIso φ F i).hom := rfl

@[simp]
lemma mapHomologicalComplexObjIso_inv_f (i : ι) :
    (mapHomologicalComplexObjIso φ F).inv.f i =
      (mapHomologicalComplexObjXIso φ F i).inv := rfl

/-- The additive comparison retains the shifted source inclusion. -/
@[reassoc (attr := simp)]
lemma map_inlX_mapHomologicalComplexObjXIso_hom
    (i j : ι) (hji : c.Rel j i) :
    F.map (inlX φ i j hji) ≫ (mapHomologicalComplexObjXIso φ F j).hom =
      inlX ((F.mapHomologicalComplex c).map φ) i j hji := by
  rw [← inlX_mapHomologicalComplexObjXIso_inv_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- Maps from a coefficient-mapped cofiber are determined by the actual
mapped source and target inclusions, including degrees with no outgoing edge. -/
lemma mapped_ext_from_X (i : ι) {A : D}
    {f g : F.obj ((homotopyCofiber φ).X i) ⟶ A}
    (hsource : ∀ j (hij : c.Rel i j),
      F.map (inlX φ j i hij) ≫ f = F.map (inlX φ j i hij) ≫ g)
    (htarget : F.map (inrX φ i) ≫ f = F.map (inrX φ i) ≫ g) : f = g := by
  apply (cancel_epi (mapHomologicalComplexObjXIso φ F i).inv).1
  by_cases hi : c.Rel i (c.next i)
  · apply ext_from_X ((F.mapHomologicalComplex c).map φ) (c.next i) i hi
    · simpa only [Category.assoc, inlX_mapHomologicalComplexObjXIso_inv_assoc]
        using hsource (c.next i) hi
    · simpa only [Category.assoc, inrX_mapHomologicalComplexObjXIso_inv_assoc]
        using htarget
  · apply ext_from_X' ((F.mapHomologicalComplex c).map φ) i hi
    simpa only [Category.assoc, inrX_mapHomologicalComplexObjXIso_inv_assoc]
      using htarget

/-- Applying an additive coefficient functor commutes with the cofiber map
of a strict arrow square. -/
@[reassoc]
theorem mapHomologicalComplexObjIso_naturality
    {ψ : K' ⟶ L'} (hc : ∀ j, ∃ i, c.Rel i j)
    (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    (F.mapHomologicalComplex c).map (mapArrowHom φ ψ hc a) ≫
        (mapHomologicalComplexObjIso ψ F).hom =
      (mapHomologicalComplexObjIso φ F).hom ≫
        mapArrowHom ((F.mapHomologicalComplex c).map φ)
          ((F.mapHomologicalComplex c).map ψ) hc
          ((F.mapHomologicalComplex c).mapArrow.map a) := by
  let aF := (F.mapHomologicalComplex c).mapArrow.map a
  ext i
  apply mapped_ext_from_X φ F i
  · intro j hij
    change F.map (inlX φ j i hij) ≫ F.map ((mapArrowHom φ ψ hc a).f i) ≫
        (mapHomologicalComplexObjXIso ψ F i).hom =
      F.map (inlX φ j i hij) ≫ (mapHomologicalComplexObjXIso φ F i).hom ≫
        (mapArrowHom ((F.mapHomologicalComplex c).map φ)
          ((F.mapHomologicalComplex c).map ψ) hc aF).f i
    calc
      _ = F.map (inlX φ j i hij ≫ (mapArrowHom φ ψ hc a).f i) ≫
          (mapHomologicalComplexObjXIso ψ F i).hom := by
        rw [F.map_comp, Category.assoc]
      _ = F.map (a.left.f j ≫ inlX ψ j i hij) ≫
          (mapHomologicalComplexObjXIso ψ F i).hom :=
        congrArg (fun f => F.map f ≫ (mapHomologicalComplexObjXIso ψ F i).hom)
          (inlX_mapArrowHom hc a j i hij)
      _ = F.map (a.left.f j) ≫
          inlX ((F.mapHomologicalComplex c).map ψ) j i hij := by
        rw [F.map_comp, Category.assoc, map_inlX_mapHomologicalComplexObjXIso_hom]
      _ = _ := by
        rw [map_inlX_mapHomologicalComplexObjXIso_hom_assoc]
        exact (inlX_mapArrowHom hc aF j i hij).symm
  · change F.map (inrX φ i) ≫ F.map ((mapArrowHom φ ψ hc a).f i) ≫
        (mapHomologicalComplexObjXIso ψ F i).hom =
      F.map (inrX φ i) ≫ (mapHomologicalComplexObjXIso φ F i).hom ≫
        (mapArrowHom ((F.mapHomologicalComplex c).map φ)
          ((F.mapHomologicalComplex c).map ψ) hc aF).f i
    calc
      _ = F.map (inrX φ i ≫ (mapArrowHom φ ψ hc a).f i) ≫
          (mapHomologicalComplexObjXIso ψ F i).hom := by
        rw [F.map_comp, Category.assoc]
      _ = F.map (a.right.f i ≫ inrX ψ i) ≫
          (mapHomologicalComplexObjXIso ψ F i).hom :=
        congrArg (fun f => F.map f ≫ (mapHomologicalComplexObjXIso ψ F i).hom)
          (inrX_mapArrowHom hc a i)
      _ = F.map (a.right.f i) ≫
          inrX ((F.mapHomologicalComplex c).map ψ) i := by
        rw [F.map_comp, Category.assoc, map_inrX_mapHomologicalComplexObjXIso_hom]
      _ = _ := by
        rw [map_inrX_mapHomologicalComplexObjXIso_hom_assoc]
        exact (inrX_mapArrowHom hc aF i).symm

/-- The native additive cofiber comparisons form an isomorphism of arrow functors. -/
noncomputable def mapHomologicalComplexNatIso (hc : ∀ j, ∃ i, c.Rel i j) :
    homotopyCofiberFunctor (C := C) hc ⋙ F.mapHomologicalComplex c ≅
      (F.mapHomologicalComplex c).mapArrow ⋙ homotopyCofiberFunctor (C := D) hc :=
  NatIso.ofComponents (fun a => mapHomologicalComplexObjIso a.hom F)
    (fun {a b} f => mapHomologicalComplexObjIso_naturality a.hom F hc f)

/-- The comparison commutes with a coefficient transformation through its
actual mapped source and target maps, without an invertibility premise. -/
@[reassoc]
theorem mapHomologicalComplexObjIso_coefficient_naturality
    (G : C ⥤ D) [G.Additive] (η : F ⟶ G) (hc : ∀ j, ∃ i, c.Rel i j) :
    (η.mapHomologicalComplex c).app (homotopyCofiber φ) ≫
        (mapHomologicalComplexObjIso φ G).hom =
      (mapHomologicalComplexObjIso φ F).hom ≫
        mapArrowHom ((F.mapHomologicalComplex c).map φ)
          ((G.mapHomologicalComplex c).map φ) hc
          (((Functor.mapArrowFunctor _ _).map (η.mapHomologicalComplex c)).app
            (Arrow.mk φ)) := by
  let aη := ((Functor.mapArrowFunctor _ _).map (η.mapHomologicalComplex c)).app
    (Arrow.mk φ)
  ext i
  apply mapped_ext_from_X φ F i
  · intro j hij
    change F.map (inlX φ j i hij) ≫ η.app ((homotopyCofiber φ).X i) ≫
        (mapHomologicalComplexObjXIso φ G i).hom =
      F.map (inlX φ j i hij) ≫ (mapHomologicalComplexObjXIso φ F i).hom ≫
        (mapArrowHom ((F.mapHomologicalComplex c).map φ)
          ((G.mapHomologicalComplex c).map φ) hc aη).f i
    calc
      _ = η.app (K.X j) ≫ G.map (inlX φ j i hij) ≫
          (mapHomologicalComplexObjXIso φ G i).hom := by
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (fun f => f ≫ (mapHomologicalComplexObjXIso φ G i).hom)
            (η.naturality (inlX φ j i hij))).trans (Category.assoc _ _ _))
      _ = η.app (K.X j) ≫
          inlX ((G.mapHomologicalComplex c).map φ) j i hij := by
        rw [map_inlX_mapHomologicalComplexObjXIso_hom]
      _ = _ := by
        rw [map_inlX_mapHomologicalComplexObjXIso_hom_assoc]
        exact (inlX_mapArrowHom hc aη j i hij).symm
  · change F.map (inrX φ i) ≫ η.app ((homotopyCofiber φ).X i) ≫
        (mapHomologicalComplexObjXIso φ G i).hom =
      F.map (inrX φ i) ≫ (mapHomologicalComplexObjXIso φ F i).hom ≫
        (mapArrowHom ((F.mapHomologicalComplex c).map φ)
          ((G.mapHomologicalComplex c).map φ) hc aη).f i
    calc
      _ = η.app (L.X i) ≫ G.map (inrX φ i) ≫
          (mapHomologicalComplexObjXIso φ G i).hom := by
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (fun f => f ≫ (mapHomologicalComplexObjXIso φ G i).hom)
            (η.naturality (inrX φ i))).trans (Category.assoc _ _ _))
      _ = η.app (L.X i) ≫ inrX ((G.mapHomologicalComplex c).map φ) i := by
        rw [map_inrX_mapHomologicalComplexObjXIso_hom]
      _ = _ := by
        rw [map_inrX_mapHomologicalComplexObjXIso_hom_assoc]
        exact (inrX_mapArrowHom hc aη i).symm

/-- Coefficient naturality of the isomorphism of arrow functors. -/
theorem mapHomologicalComplexNatIso_coefficient_naturality
    (G : C ⥤ D) [G.Additive] (η : F ⟶ G) (hc : ∀ j, ∃ i, c.Rel i j) :
    Functor.whiskerLeft (homotopyCofiberFunctor (C := C) hc)
        (η.mapHomologicalComplex c) ≫ (mapHomologicalComplexNatIso G hc).hom =
      (mapHomologicalComplexNatIso F hc).hom ≫
        Functor.whiskerRight
          ((Functor.mapArrowFunctor _ _).map (η.mapHomologicalComplex c))
          (homotopyCofiberFunctor (C := D) hc) := by
  apply NatTrans.ext
  funext a
  change (η.mapHomologicalComplex c).app (homotopyCofiber a.hom) ≫
      (mapHomologicalComplexObjIso a.hom G).hom =
    (mapHomologicalComplexObjIso a.hom F).hom ≫
      mapArrowHom ((F.mapHomologicalComplex c).map a.hom)
        ((G.mapHomologicalComplex c).map a.hom) hc
        (((Functor.mapArrowFunctor _ _).map (η.mapHomologicalComplex c)).app
          (Arrow.mk a.hom))
  exact mapHomologicalComplexObjIso_coefficient_naturality a.hom F G η hc

section Composition

variable {E : Type uE} [Category.{vE} E] [Preadditive E] [HasBinaryBiproducts E]
  (G : D ⥤ E) [G.Additive]

/-- The comparison for a composite additive coefficient functor is the
successive comparison, using the native prolongation of the two functors. -/
theorem mapHomologicalComplexObjIso_comp :
    (mapHomologicalComplexObjIso φ (F ⋙ G)).hom =
      (G.mapHomologicalComplex c).map ((mapHomologicalComplexObjIso φ F).hom) ≫
        (mapHomologicalComplexObjIso ((F.mapHomologicalComplex c).map φ) G).hom := by
  ext i
  apply mapped_ext_from_X φ (F ⋙ G) i
  · intro j hij
    change G.map (F.map (inlX φ j i hij)) ≫
        (mapHomologicalComplexObjXIso φ (F ⋙ G) i).hom =
      G.map (F.map (inlX φ j i hij)) ≫
        G.map ((mapHomologicalComplexObjXIso φ F i).hom) ≫
          (mapHomologicalComplexObjXIso ((F.mapHomologicalComplex c).map φ) G i).hom
    calc
      _ = inlX (((F ⋙ G).mapHomologicalComplex c).map φ) j i hij :=
        map_inlX_mapHomologicalComplexObjXIso_hom φ (F ⋙ G) j i hij
      _ = G.map (inlX ((F.mapHomologicalComplex c).map φ) j i hij) ≫
          (mapHomologicalComplexObjXIso ((F.mapHomologicalComplex c).map φ) G i).hom :=
        (map_inlX_mapHomologicalComplexObjXIso_hom
          ((F.mapHomologicalComplex c).map φ) G j i hij).symm
      _ = _ := by
        rw [← map_inlX_mapHomologicalComplexObjXIso_hom φ F j i hij,
          G.map_comp, Category.assoc]
  · change G.map (F.map (inrX φ i)) ≫
        (mapHomologicalComplexObjXIso φ (F ⋙ G) i).hom =
      G.map (F.map (inrX φ i)) ≫ G.map ((mapHomologicalComplexObjXIso φ F i).hom) ≫
        (mapHomologicalComplexObjXIso ((F.mapHomologicalComplex c).map φ) G i).hom
    calc
      _ = inrX (((F ⋙ G).mapHomologicalComplex c).map φ) i :=
        map_inrX_mapHomologicalComplexObjXIso_hom φ (F ⋙ G) i
      _ = G.map (inrX ((F.mapHomologicalComplex c).map φ) i) ≫
          (mapHomologicalComplexObjXIso ((F.mapHomologicalComplex c).map φ) G i).hom :=
        (map_inrX_mapHomologicalComplexObjXIso_hom
          ((F.mapHomologicalComplex c).map φ) G i).symm
      _ = _ := by
        rw [← map_inrX_mapHomologicalComplexObjXIso_hom φ F i,
          G.map_comp, Category.assoc]

end Composition

end HomologicalComplex.homotopyCofiber
