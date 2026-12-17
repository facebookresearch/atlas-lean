/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.CochainTwoColumnBand
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Tactic

/-!
# The two-column map to the native mapping cocone

The first projection of the two-column band is a cochain map. The signed
second projection is a degree-minus-one cochain whose differential is the
negative composite with the original map `f`. These two original projections
therefore define the native map to `mappingCone f` shifted by minus one.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex

namespace CochainComplex

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {K L : CochainComplex C ℤ} (f : K ⟶ L)

/-- The original first projection of the two-column band is a cochain map. -/
def twoColumnFst : twoColumnBand f ⟶ K where
  f n := biprod.fst
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    simp [twoColumnBand, twoColumnStep, CochainComplex.of_d]

/-- The original second projection, with the integer-degree sign. -/
def twoColumnSignedSnd : Cochain (twoColumnBand f) L (-1) :=
  Cochain.mk (fun n m h => by
    have hm : m = n - 1 := by omega
    subst m
    exact (n.negOnePow : ℤ) • biprod.snd)

/-- The signed second projection has the native mapping-cocone lifting differential. -/
theorem δ_twoColumnSignedSnd :
    δ (-1) 0 (twoColumnSignedSnd f) = -Cochain.ofHom (twoColumnFst f ≫ f) := by
  apply Cochain.ext
  intro n m h
  have hm : m = n := by omega
  subst m
  rw [δ_v (-1) 0 (by omega) (twoColumnSignedSnd f) n n h
    (n - 1) (n + 1) rfl rfl]
  simp [twoColumnSignedSnd, twoColumnFst, twoColumnBand, twoColumnStep,
    Cochain.mk_v, Cochain.ofHom_v, HomologicalComplex.comp_f, Category.assoc,
    Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, smul_smul, twoColumnStep_sign_succ, twoColumnStep_sign_sq]

/-- The actual two-column projections define a map to the native mapping cocone. -/
def twoColumnToMappingCocone : twoColumnBand f ⟶ mappingCocone f :=
  mappingCocone.lift f (twoColumnFst f) (twoColumnSignedSnd f) (by
    rw [δ_twoColumnSignedSnd]
    simp only [← Cochain.ofHom_comp, neg_add_cancel])

/-- The native mapping-cocone first projection recovers the original band projection. -/
@[reassoc (attr := simp)]
theorem twoColumnToMappingCocone_fst :
    twoColumnToMappingCocone f ≫ mappingCocone.fst f = twoColumnFst f := by
  exact mappingCocone.lift_fst f (twoColumnFst f) (twoColumnSignedSnd f) _

/-- The native mapping-cocone second projection recovers the signed band projection. -/
theorem twoColumnToMappingCocone_snd (n m : ℤ) (h : n + (-1) = m) :
    (twoColumnToMappingCocone f).f n ≫ (mappingCocone.snd f).v n m h =
      (twoColumnSignedSnd f).v n m h := by
  exact mappingCocone.lift_f_snd_v f (twoColumnFst f) (twoColumnSignedSnd f) _ n m h

/-- The native mapping-cocone projections detect equality in each degree. -/
theorem mappingCoconeTerm_hom_ext (n : ℤ) {X : C}
    {u v : X ⟶ (mappingCocone f).X n}
    (hf : u ≫ (mappingCocone.fst f).f n = v ≫ (mappingCocone.fst f).f n)
    (hs : u ≫ (mappingCocone.snd f).v n (n - 1) (by omega) =
      v ≫ (mappingCocone.snd f).v n (n - 1) (by omega)) : u = v := by
  rw [← Category.comp_id u, ← Category.comp_id v,
    ← mappingCocone.id_X f n (n - 1) (by omega)]
  simp only [Preadditive.comp_add, Category.assoc]
  rw [hf, hs]

/-- The two actual band projections give an explicit inverse in every cone degree. -/
def twoColumnMappingCoconeXIso (n : ℤ) :
    (twoColumnBand f).X n ≅ (mappingCocone f).X n := by
  let a := (twoColumnToMappingCocone f).f n
  let p := (mappingCocone.fst f).f n
  let q := (mappingCocone.snd f).v n (n - 1) (by omega)
  let s : ℤ := n.negOnePow
  have hp : a ≫ p = biprod.fst := by
    have h := congrArg (fun k => k.f n) (twoColumnToMappingCocone_fst f)
    simpa only [HomologicalComplex.comp_f, twoColumnFst] using h
  have hq : a ≫ q = s • biprod.snd := by
    simpa [twoColumnSignedSnd] using
      twoColumnToMappingCocone_snd f n (n - 1) (by omega)
  refine ⟨a, biprod.lift p (s • q), ?_, ?_⟩
  · apply biprod.hom_ext
    · simp [Category.assoc, hp]
    · simp [Category.assoc, Preadditive.comp_zsmul, hq, smul_smul,
        twoColumnStep_sign_sq, s]
  · apply mappingCoconeTerm_hom_ext f n
    · simp [Category.assoc, hp]
    · simp [Category.assoc, Preadditive.comp_zsmul, hq, smul_smul,
        twoColumnStep_sign_sq, s]

/-- The explicit two-column cochain matrix is the native cone shifted by minus one. -/
def twoColumnMappingCoconeIso : twoColumnBand f ≅ mappingCocone f :=
  HomologicalComplex.Hom.isoOfComponents (twoColumnMappingCoconeXIso f)
    (fun i j hij => (twoColumnToMappingCocone f).comm' i j hij)

/-- The cone comparison has the original native lifting map as its forward morphism. -/
theorem twoColumnMappingCoconeIso_hom :
    (twoColumnMappingCoconeIso f).hom = twoColumnToMappingCocone f := rfl

end CochainComplex
