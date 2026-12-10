/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Sites.InternalCommRingEquivalence
public import Mathlib.Topology.Sheaves.SheafOfFunctions
public import Mathlib.Algebra.Category.Ring.Limits

/-! Sectionwise computations for the equivalence on the open sets of a two-point space. -/

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped AddMonObj MonObj CategoryTheory.InternalSheafAlgebra

namespace InternalRingSheafTests

def space : TopCat := @TopCat.of (Fin 2) (TopologicalSpace.generateFrom {{0}})

abbrev site := Opens.grothendieckTopology space

def singleton : Opens space := by
  refine ⟨{(0 : Fin 2)}, ?_⟩
  change @IsOpen (Fin 2) (TopologicalSpace.generateFrom {{0}}) {0}
  exact TopologicalSpace.isOpen_generateFrom_of_mem (by simp)

abbrev whole : (Opens space)ᵒᵖ := op ⊤
abbrev onePoint : (Opens space)ᵒᵖ := op singleton

abbrev restriction : whole ⟶ onePoint := (homOfLE (le_top : singleton ≤ ⊤)).op

def ringPresheaf : (Opens space)ᵒᵖ ⥤ CommRingCat where
  obj U := CommRingCat.of (U.unop → ℤ)
  map {U V} f := CommRingCat.ofHom (RingHom.pi fun x : V.unop ↦
    Pi.evalRingHom (fun _ : U.unop ↦ ℤ) ⟨x.1, f.unop.le x.2⟩)
  map_id _ := by ext s x; rfl
  map_comp _ _ := by ext s x; rfl

def ringSheaf : Sheaf site CommRingCat :=
  ⟨ringPresheaf, (Presheaf.isSheaf_iff_isSheaf_comp site ringPresheaf (forget CommRingCat)).mpr
    (TopCat.Presheaf.toType_isSheaf space ℤ)⟩

private abbrev E := CommRingObj.internalRingSheafEquivalence site
private abbrev internal := E.inverse.obj ringSheaf
private abbrev recovered := E.functor.obj internal

example : (recovered.obj.obj whole : Type) = (whole.unop → ℤ) := rfl

example (s : recovered.obj.obj whole) (x : singleton) :
    recovered.obj.map restriction s x = s ⟨x.1, Set.mem_univ _⟩ := rfl

example : singleton ≠ (⊤ : Opens space) := by
  intro h
  have hmem : (1 : Fin 2) ∈ (singleton : Set space) := by rw [h]; exact Set.mem_univ _
  exact (by decide : (1 : Fin 2) ≠ 0) hmem

example : ¬ Function.Injective (fun s : recovered.obj.obj whole ↦
    recovered.obj.map restriction s) := by
  intro hinjective
  let s : recovered.obj.obj whole := fun _ ↦ 0
  let t : recovered.obj.obj whole := fun x ↦ Int.ofNat (@Fin.val 2 x.1)
  have h : recovered.obj.map restriction s = recovered.obj.map restriction t := by
    funext x
    change 0 = Int.ofNat (@Fin.val 2 x.1)
    have hx : @Eq (Fin 2) x.1 0 := x.2
    rw [show @Fin.val 2 x.1 = 0 from congrArg (@Fin.val 2) hx]
    rfl
  have heval := congrArg (fun f : recovered.obj.obj whole ↦ f ⟨(1 : Fin 2), Set.mem_univ _⟩)
    (hinjective h)
  exact (by decide : (0 : ℤ) ≠ 1) heval

example (r s : recovered.obj.obj whole) (x : whole.unop) :
    (0 : recovered.obj.obj whole) x = 0 ∧ (1 : recovered.obj.obj whole) x = 1 ∧
    (r + s) x = r x + s x ∧ (-r) x = -(r x) ∧ (r * s) x = r x * s x :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example (r : recovered.obj.obj whole) :
    ((E.counitIso.hom.app ringSheaf).hom.app whole) r = r := rfl

example (r : internal.X.obj.obj whole) :
    ((E.unitIso.hom.app internal).hom.hom.app whole) r = r := rfl

example (r : recovered.obj.obj whole) :
    ((E.counitIso.hom.app ringSheaf).hom.app onePoint) (recovered.obj.map restriction r) =
      ringSheaf.obj.map restriction (((E.counitIso.hom.app ringSheaf).hom.app whole) r) := rfl

example (r : ringSheaf.obj.obj whole) :
    ((E.counitIso.inv.app ringSheaf).hom.app onePoint) (ringSheaf.obj.map restriction r) =
      recovered.obj.map restriction (((E.counitIso.inv.app ringSheaf).hom.app whole) r) := rfl

example (r : internal.X.obj.obj whole) :
    ((E.unitIso.hom.app internal).hom.hom.app onePoint) (internal.X.obj.map restriction r) =
      (E.inverse.obj recovered).X.obj.map restriction
        (((E.unitIso.hom.app internal).hom.hom.app whole) r) := rfl

example (r : (E.inverse.obj recovered).X.obj.obj whole) :
    ((E.unitIso.inv.app internal).hom.hom.app onePoint)
        ((E.inverse.obj recovered).X.obj.map restriction r) =
      internal.X.obj.map restriction (((E.unitIso.inv.app internal).hom.hom.app whole) r) := rfl

example : E.functor.map (E.unitIso.hom.app internal) ≫ E.counitIso.hom.app recovered =
    𝟙 recovered := E.functor_unitIso_comp internal

example : E.unitIso.hom.app internal ≫ E.inverse.map (E.counitIso.hom.app ringSheaf) =
    𝟙 internal := E.unit_inverse_comp ringSheaf

#print axioms CategoryTheory.CommRingObj.internalRingSheafEquivalence

end InternalRingSheafTests
