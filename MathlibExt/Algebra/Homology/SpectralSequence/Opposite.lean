/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Algebra.Homology.Opposite
public import MathlibExt.Algebra.Homology.UnopHomologyNaturality

/-!
# Opposite spectral sequences
Graph: new
Place: CategoryTheory/homological-algebra/complexes-and-homology

Opposites reverse the page differential while retaining its page and
coordinate indices. The successor-page isomorphism is obtained from the
homology opposite comparison and the inverse of the original successor
isomorphism. Maps of spectral sequences are transported by their page maps.

In particular, a homological spectral sequence in the opposite category
gives a cohomological spectral sequence in the original category. This
construction retains the specified page isomorphisms and coefficient maps.
-/

@[expose] public noncomputable section

universe u v uκ

open CategoryTheory CategoryTheory.Limits Opposite



namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type uκ} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- The inverse successor chart of a spectral-sequence map. -/
@[reassoc]
lemma Hom.comm_inv {E E' : SpectralSequence C c r₀} (f : E ⟶ E')
    (r r' : ℤ) (i : κ) (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    (E.iso r r' i hrr' hr).inv ≫ HomologicalComplex.homologyMap (f.hom r hr) i =
      (f.hom r').f i ≫ (E'.iso r r' i hrr' hr).inv := by
  have h := congrArg
    (fun a => (E.iso r r' i hrr' hr).inv ≫ a ≫ (E'.iso r r' i hrr' hr).inv)
    (f.comm r r' i hrr' hr)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id, Category.comp_id] using h

/-- Opposites reverse each page shape without changing its coordinate type. -/
def opSequence (E : SpectralSequence C c r₀) :
    SpectralSequence Cᵒᵖ (fun r => (c r).symm) r₀ where
  page r hr := (E.page r hr).op
  iso r r' i hrr' hr :=
    (E.page r hr).homologyOp i ≪≫ (E.iso r r' i hrr' hr).op.symm

@[simp]
lemma opSequence_page_X (E : SpectralSequence C c r₀)
    (r : ℤ) (hr : r₀ ≤ r) (i : κ) :
    ((opSequence E).page r hr).X i = op ((E.page r hr).X i) := rfl

@[simp]
lemma opSequence_page_d (E : SpectralSequence C c r₀)
    (r : ℤ) (hr : r₀ ≤ r) (i j : κ) :
    ((opSequence E).page r hr).d i j = ((E.page r hr).d j i).op := rfl

/-- The successor-page chart uses homology opposites and the original inverse chart. -/
@[simp]
lemma opSequence_iso_hom (E : SpectralSequence C c r₀)
    (r r' : ℤ) (i : κ) (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    ((opSequence E).iso r r' i hrr' hr).hom =
      ((E.page r hr).homologyOp i).hom ≫ (E.iso r r' i hrr' hr).inv.op := rfl

/-- Page maps give the reversed map of opposite spectral sequences. -/
def opSequenceMap {E E' : SpectralSequence C c r₀} (f : E ⟶ E') :
    opSequence E' ⟶ opSequence E where
  hom r hr := (HomologicalComplex.opFunctor C (c r)).map (f.hom r hr).op
  comm r r' i hrr' hr := by
    let a := ((E.page r hr).homologyOp i).hom
    let b := ((E'.page r hr).homologyOp i).hom
    let e := (E.iso r r' i hrr' hr).inv.op
    let e' := (E'.iso r r' i hrr' hr).inv.op
    let m := HomologicalComplex.homologyMap
      ((HomologicalComplex.opFunctor C (c r)).map (f.hom r hr).op) i
    let n := (HomologicalComplex.homologyMap (f.hom r hr) i).op
    let t := ((f.hom r').f i).op
    have hH : m ≫ a = b ≫ n :=
      HomologicalComplex.homologyOp_hom_naturality (f.hom r hr) i
    have hI : n ≫ e = e' ≫ t :=
      congrArg Quiver.Hom.op (f.comm_inv r r' i hrr' hr)
    change m ≫ (a ≫ e) = (b ≫ e') ≫ t
    exact (Category.assoc m a e).symm.trans
      ((congrArg (fun z => z ≫ e) hH).trans
        ((Category.assoc b n e).trans
          ((congrArg (fun z => b ≫ z) hI).trans (Category.assoc b e' t).symm)))

@[simp]
lemma opSequenceMap_hom_f {E E' : SpectralSequence C c r₀} (f : E ⟶ E')
    (r : ℤ) (hr : r₀ ≤ r) (i : κ) :
    ((opSequenceMap f).hom r hr).f i = ((f.hom r hr).f i).op := rfl

@[simp]
lemma opSequenceMap_id (E : SpectralSequence C c r₀) :
    opSequenceMap (𝟙 E) = 𝟙 (opSequence E) := by
  apply hom_ext
  intro r hr
  ext i
  exact op_id

@[simp]
lemma opSequenceMap_comp {E E' E'' : SpectralSequence C c r₀}
    (f : E ⟶ E') (g : E' ⟶ E'') :
    opSequenceMap (f ≫ g) = opSequenceMap g ≫ opSequenceMap f := by
  apply hom_ext
  intro r hr
  ext i
  exact op_comp

/-- The opposite construction on spectral sequences, including all page maps. -/
def opSequenceFunctor :
    (SpectralSequence C c r₀)ᵒᵖ ⥤ SpectralSequence Cᵒᵖ (fun r => (c r).symm) r₀ where
  obj E := opSequence E.unop
  map f := opSequenceMap f.unop
  map_id E := opSequenceMap_id E.unop
  map_comp f g := opSequenceMap_comp g.unop f.unop

/-- A spectral sequence in `Cᵒᵖ` gives a spectral sequence in `C` with
the reversed page differentials. -/
def unopSequence (E : SpectralSequence Cᵒᵖ c r₀) :
    SpectralSequence C (fun r => (c r).symm) r₀ where
  page r hr := (E.page r hr).unop
  iso r r' i hrr' hr :=
    (E.page r hr).homologyUnop i ≪≫ (E.iso r r' i hrr' hr).unop.symm

@[simp]
lemma unopSequence_page_X (E : SpectralSequence Cᵒᵖ c r₀)
    (r : ℤ) (hr : r₀ ≤ r) (i : κ) :
    ((unopSequence E).page r hr).X i = unop ((E.page r hr).X i) := rfl

@[simp]
lemma unopSequence_page_d (E : SpectralSequence Cᵒᵖ c r₀)
    (r : ℤ) (hr : r₀ ≤ r) (i j : κ) :
    ((unopSequence E).page r hr).d i j = ((E.page r hr).d j i).unop := rfl

/-- Coefficient maps are transported by the homological-complex unop functor. -/
def unopSequenceMap {E E' : SpectralSequence Cᵒᵖ c r₀} (f : E ⟶ E') :
    unopSequence E' ⟶ unopSequence E where
  hom r hr := (HomologicalComplex.unopFunctor C (c r)).map (f.hom r hr).op
  comm r r' i hrr' hr := by
    let a := ((E.page r hr).homologyUnop i).hom
    let b := ((E'.page r hr).homologyUnop i).hom
    let e := (E.iso r r' i hrr' hr).inv.unop
    let e' := (E'.iso r r' i hrr' hr).inv.unop
    let m := HomologicalComplex.homologyMap
      ((HomologicalComplex.unopFunctor C (c r)).map (f.hom r hr).op) i
    let n := (HomologicalComplex.homologyMap (f.hom r hr) i).unop
    let t := ((f.hom r').f i).unop
    have hH : m ≫ a = b ≫ n :=
      HomologicalComplex.homologyUnop_hom_naturality (f.hom r hr) i
    have hI : n ≫ e = e' ≫ t :=
      congrArg Quiver.Hom.unop (f.comm_inv r r' i hrr' hr)
    change m ≫ (a ≫ e) = (b ≫ e') ≫ t
    exact (Category.assoc m a e).symm.trans
      ((congrArg (fun z => z ≫ e) hH).trans
        ((Category.assoc b n e).trans
          ((congrArg (fun z => b ≫ z) hI).trans (Category.assoc b e' t).symm)))

@[simp]
lemma unopSequenceMap_hom_f {E E' : SpectralSequence Cᵒᵖ c r₀} (f : E ⟶ E')
    (r : ℤ) (hr : r₀ ≤ r) (i : κ) :
    ((unopSequenceMap f).hom r hr).f i = ((f.hom r hr).f i).unop := rfl

@[simp]
lemma unopSequenceMap_id (E : SpectralSequence Cᵒᵖ c r₀) :
    unopSequenceMap (𝟙 E) = 𝟙 (unopSequence E) := by
  apply hom_ext
  intro r hr
  ext i
  exact unop_id

@[simp]
lemma unopSequenceMap_comp {E E' E'' : SpectralSequence Cᵒᵖ c r₀}
    (f : E ⟶ E') (g : E' ⟶ E'') :
    unopSequenceMap (f ≫ g) = unopSequenceMap g ≫ unopSequenceMap f := by
  apply hom_ext
  intro r hr
  ext i
  exact unop_comp

end CategoryTheory.SpectralSequence
