/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.CochainTwoColumnMappingCocone
public import MathlibExt.Algebra.Homology.HomotopyCofiberMappingCone
import Mathlib.Tactic

/-!
# Maps of two-column cochain bands

A commuting square of actual cochain maps induces the degreewise diagonal
map on the original two-column bands. These maps preserve the first and
signed second projections. The explicit band comparison is natural for
the canonical mapping-cone map shifted by minus one.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex

namespace CochainComplex

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {K L K' L' K'' L'' : CochainComplex C ℤ}
  (f : K ⟶ L) (g : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L')
  (h : f ≫ b = a ≫ g)

/-- A square of cochain maps acts diagonally on the original two-column terms. -/
def twoColumnBandMap : twoColumnBand f ⟶ twoColumnBand g where
  f n := biprod.map (a.f n) (b.f (n - 1))
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    have hh := congrArg (fun k => k.f i) h
    simp only [HomologicalComplex.comp_f] at hh
    apply biprod.hom_ext
    · simp [twoColumnBand, twoColumnStep, CochainComplex.of_d, Category.assoc, a.comm]
    · apply biprod.hom_ext'
      · simp [twoColumnBand, twoColumnStep, CochainComplex.of_d, Category.assoc,
          Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_zsmul,
          Preadditive.zsmul_comp, hh]
      · simp [twoColumnBand, twoColumnStep, CochainComplex.of_d, Category.assoc,
          Preadditive.comp_add, Preadditive.add_comp, b.comm]

@[reassoc (attr := simp)]
theorem twoColumnBandMap_fst_f (n : ℤ) :
    (twoColumnBandMap f g a b h).f n ≫ biprod.fst = biprod.fst ≫ a.f n := by
  simp [twoColumnBandMap]

@[reassoc (attr := simp)]
theorem twoColumnBandMap_snd_f (n : ℤ) :
    (twoColumnBandMap f g a b h).f n ≫ biprod.snd = biprod.snd ≫ b.f (n - 1) := by
  simp [twoColumnBandMap]

/-- The upper projection of the band is natural in a square of cochain maps. -/
@[reassoc (attr := simp)]
theorem twoColumnBandMap_fst :
    twoColumnBandMap f g a b h ≫ twoColumnFst g = twoColumnFst f ≫ a := by
  ext n
  simp [twoColumnFst]

/-- The original signed second projections commute with the square's lower map. -/
theorem twoColumnBandMap_signedSnd (n m : ℤ) (hnm : n + (-1) = m) :
    (twoColumnBandMap f g a b h).f n ≫ (twoColumnSignedSnd g).v n m hnm =
      (twoColumnSignedSnd f).v n m hnm ≫ b.f m := by
  have hm : m = n - 1 := by omega
  subst m
  simp [twoColumnSignedSnd, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.assoc]

@[simp]
theorem twoColumnBandMap_id :
    twoColumnBandMap f f (𝟙 K) (𝟙 L) (by simp) = 𝟙 (twoColumnBand f) := by
  ext n
  apply biprod.hom_ext <;> simp [twoColumnBandMap]

/-- Composition of squares gives composition of their original band maps. -/
@[reassoc]
theorem twoColumnBandMap_comp (u : K'' ⟶ L'') (a' : K' ⟶ K'') (b' : L' ⟶ L'')
    (h' : g ≫ b' = a' ≫ u) :
    twoColumnBandMap f u (a ≫ a') (b ≫ b')
        (by rw [← Category.assoc, h, Category.assoc, h', ← Category.assoc]) =
      twoColumnBandMap f g a b h ≫ twoColumnBandMap g u a' b' h' := by
  ext n
  apply biprod.hom_ext <;> simp [twoColumnBandMap, Category.assoc]

/-- The original two-column complex is functorial on strict arrow squares. -/
def twoColumnBandFunctor : Arrow (CochainComplex C ℤ) ⥤ CochainComplex C ℤ where
  obj f := twoColumnBand f.hom
  map s := twoColumnBandMap _ _ s.left s.right s.w.symm
  map_id f := by simpa using twoColumnBandMap_id f.hom
  map_comp s t := by
    simpa using twoColumnBandMap_comp _ _ s.left s.right s.w.symm _
      t.left t.right t.w.symm

private theorem twoColumn_nativeConeMap_fst (n m : ℤ) (hnm : n + 1 = m) :
    (mappingCone.map f g a b h).f n ≫ (mappingCone.fst g).1.v n m hnm =
      (mappingCone.fst f).1.v n m hnm ≫ a.f m := by
  subst m
  apply mappingCone.ext_from f (n + 1) n rfl <;> simp [mappingCone.map, Category.assoc]

private theorem twoColumn_nativeConeMap_snd (n : ℤ) :
    (mappingCone.map f g a b h).f n ≫ (mappingCone.snd g).v n n (add_zero n) =
      (mappingCone.snd f).v n n (add_zero n) ≫ b.f n := by
  apply mappingCone.ext_from f (n + 1) n rfl <;> simp [mappingCone.map, Category.assoc]

private theorem twoColumn_nativeCoconeMap_fst (n : ℤ) :
    ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)).map
        (mappingCone.map f g a b h)).f n ≫ (mappingCocone.fst g).f n =
      (mappingCocone.fst f).f n ≫ a.f n := by
  have hh := twoColumn_nativeConeMap_fst f g a b h (n + (-1)) n (by omega)
  simpa [mappingCocone.fst, mappingCocone, Category.assoc, shiftFunctorObjXIso,
    HomologicalComplex.XIsoOfEq_rfl,
    Cochain.leftShift_v (n := 1) _ (-1) 0 (by omega) n n (by omega)
      (n + (-1)) (by omega)] using hh

private theorem twoColumn_nativeCoconeMap_snd (n m : ℤ) (hnm : n + (-1) = m) :
    ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)).map
        (mappingCone.map f g a b h)).f n ≫
        (mappingCocone.snd g).v n m hnm =
      (mappingCocone.snd f).v n m hnm ≫ b.f m := by
  subst m
  have hh := twoColumn_nativeConeMap_snd f g a b h (n + (-1))
  simpa [mappingCocone.snd, mappingCocone, Category.assoc, shiftFunctorObjXIso,
    HomologicalComplex.XIsoOfEq_rfl,
    Cochain.leftShift_v (n := 0) _ (-1) (-1) (by omega) n (n + (-1)) rfl
      (n + (-1)) (add_zero _), Int.negOnePow_even 2 ⟨1, rfl⟩] using hh

/-- The explicit band isomorphism respects the canonical native strict-square cone map. -/
@[reassoc]
theorem twoColumnMappingCoconeIso_naturality :
    twoColumnBandMap f g a b h ≫ (twoColumnMappingCoconeIso g).hom =
      (twoColumnMappingCoconeIso f).hom ≫
        (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)).map
          (mappingCone.map f g a b h) := by
  ext n
  apply mappingCoconeTerm_hom_ext g n
  · simp only [HomologicalComplex.comp_f, Category.assoc,
      twoColumnMappingCoconeIso_hom]
    rw [twoColumn_nativeCoconeMap_fst]
    have hf : (twoColumnToMappingCocone f).f n ≫ (mappingCocone.fst f).f n =
        biprod.fst := by
      simpa only [HomologicalComplex.comp_f, twoColumnFst] using
        congrArg (fun k => k.f n) (twoColumnToMappingCocone_fst f)
    have hg : (twoColumnToMappingCocone g).f n ≫ (mappingCocone.fst g).f n =
        biprod.fst := by
      simpa only [HomologicalComplex.comp_f, twoColumnFst] using
        congrArg (fun k => k.f n) (twoColumnToMappingCocone_fst g)
    rw [hg, ← Category.assoc, hf]
    exact twoColumnBandMap_fst_f f g a b h n
  · simp only [HomologicalComplex.comp_f, Category.assoc,
      twoColumnMappingCoconeIso_hom]
    rw [twoColumn_nativeCoconeMap_snd, twoColumnToMappingCocone_snd]
    rw [← Category.assoc, twoColumnToMappingCocone_snd]
    exact twoColumnBandMap_signedSnd f g a b h n (n - 1) (by omega)

/-- The original band functor is naturally isomorphic to the existing shifted cofiber functor. -/
def twoColumnMappingCoconeNatIso : twoColumnBandFunctor (C := C) ≅
    HomologicalComplex.homotopyCofiberFunctor
        (c := ComplexShape.up ℤ) (fun j => ⟨j - 1, by change (j - 1) + 1 = j; omega⟩) ⋙
      CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-1 : ℤ) :=
  NatIso.ofComponents (fun f => twoColumnMappingCoconeIso f.hom) (by
    intro f g s
    change twoColumnBandMap f.hom g.hom s.left s.right s.w.symm ≫
        (twoColumnMappingCoconeIso g.hom).hom =
      (twoColumnMappingCoconeIso f.hom).hom ≫
        (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)).map
          (HomologicalComplex.homotopyCofiber.mapArrowHom f.hom g.hom _ s)
    rw [HomologicalComplex.homotopyCofiber.mapArrowHom_eq_mappingCone_map]
    exact twoColumnMappingCoconeIso_naturality _ _ _ _ _)

end CochainComplex
