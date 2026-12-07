/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleHomologyConnectingLocal
import MathlibExtTest.CategoryTheory.Sites.InternalCommRingEquivalenceTests
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.Tactic.NormNum

/-!
A degreewise split extension of zero-differential complexes has a connecting map given
by the off-diagonal differential. On a singleton of the Sierpiński site the chosen
lift has differential with coefficient `-1`, not `1`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped CategoryTheory.InternalSheafAlgebra

namespace InternalModuleHomologyConnectingLocalTests

open InternalRingSheafTests

attribute [local instance] CommRingObj.ofSheaf

private abbrev coefficients := ModuleObj.underlyingRingSheaf site ringSheaf
private abbrev M := SheafOfModules.{0} coefficients
private abbrev Z := SheafOfModules.unit coefficients
private abbrev F := (ModuleObj.moduleSheafEquivalence site ringSheaf).inverse

private abbrev endComplex : CochainComplex M ℕ :=
  CochainComplex.of (fun _ ↦ Z) (fun _ ↦ 0) (fun _ ↦ by simp)

private abbrev middle : CochainComplex M ℕ :=
  CochainComplex.of (fun _ ↦ Z ⊞ Z) (fun _ ↦ -(biprod.snd ≫ biprod.inl))
    (fun _ ↦ by simp)

private abbrev incl : endComplex ⟶ middle :=
  CochainComplex.ofHom (fun _ ↦ biprod.inl) (fun n ↦ by simp)

private abbrev proj : middle ⟶ endComplex :=
  CochainComplex.ofHom (fun _ ↦ biprod.snd) (fun n ↦ by simp)

private abbrev sequence : ShortComplex (CochainComplex M ℕ) :=
  ShortComplex.mk incl proj (by
    apply HomologicalComplex.hom_ext
    intro n
    change (biprod.inl : Z ⟶ Z ⊞ Z) ≫ biprod.snd = (0 : Z ⟶ Z)
    exact biprod.inl_snd)

private theorem exactSequence : sequence.ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact (ShortComplex.Splitting.ofHasBinaryBiproduct Z Z).shortExact

private theorem rel : (ComplexShape.up ℕ).Rel 0 1 := rfl

private def z : Z.val.obj onePoint := fun _ ↦ 1
private def pt : singleton := ⟨(0 : Fin 2), rfl⟩
private def lifted : (Z ⊞ Z).val.obj onePoint :=
  (biprod.inr : Z ⟶ Z ⊞ Z).val.app onePoint z

private theorem end_d (i j : ℕ) : endComplex.d i j = 0 := by
  change CochainComplex.of.d (fun _ : ℕ ↦ Z) (fun _ ↦ 0) i j = 0
  unfold CochainComplex.of.d
  split <;> simp

private theorem middle_d : middle.d 0 1 = -(biprod.snd ≫ biprod.inl) :=
  CochainComplex.of_d (fun _ ↦ Z ⊞ Z) (fun _ ↦ -(biprod.snd ≫ biprod.inl)) (0 : ℕ)

private abbrev cycleArrow : Z ⟶ endComplex.cycles 0 :=
  endComplex.liftCycles' (𝟙 Z) 1 rel (by rw [end_d, comp_zero])

private def cycle : (endComplex.cycles 0).val.obj onePoint :=
  cycleArrow.val.app onePoint z

private theorem cycle_read : (endComplex.iCycles 0).val.app onePoint cycle = z :=
  congrArg (fun f : Z ⟶ Z ↦ f.val.app onePoint z)
    (endComplex.liftCycles_i (i := 0) (𝟙 Z) 1 (ComplexShape.next_eq' _ rel)
      (by rw [end_d, comp_zero]))

private theorem lift_read : (sequence.g.f 0).val.app onePoint lifted = z :=
  congrArg (fun f : Z ⟶ Z ↦ f.val.app onePoint z)
    (biprod.inr_snd : (biprod.inr : Z ⟶ Z ⊞ Z) ≫ biprod.snd = 𝟙 Z)

private theorem diff_read : (middle.d 0 1).val.app onePoint lifted =
    (biprod.inl : Z ⟶ Z ⊞ Z).val.app onePoint (-z) := by
  have h : (biprod.inr : Z ⟶ Z ⊞ Z) ≫ middle.d 0 1 = -(biprod.inl : Z ⟶ Z ⊞ Z) := by
    rw [middle_d]
    simp
  have he := congrArg (fun f : Z ⟶ Z ⊞ Z ↦ f.val.app onePoint z) h
  exact he.trans ((map_neg ((biprod.inl : Z ⟶ Z ⊞ Z).val.app onePoint).hom z).symm)

private instance : IsIso (endComplex.homologyπ 1) :=
  endComplex.isIso_homologyπ 0 1 (ComplexShape.prev_eq' _ rel) (end_d 0 1)

private def read : endComplex.homology 1 ⟶ Z :=
  inv (endComplex.homologyπ 1) ≫ endComplex.iCycles 1

private theorem read_class (t : (endComplex.cycles 1).val.obj onePoint) :
    read.val.app onePoint ((endComplex.homologyπ 1).val.app onePoint t) =
      (endComplex.iCycles 1).val.app onePoint t :=
  congrArg (fun f : endComplex.cycles 1 ⟶ Z ↦ f.val.app onePoint t)
    (show endComplex.homologyπ 1 ≫ read = endComplex.iCycles 1 by simp [read])

private abbrev image : (endComplex.homology 1).val.obj onePoint :=
  (F.map (exactSequence.δ 0 1 rel)).hom.hom.app onePoint
    ((F.map (endComplex.homologyπ 0)).hom.hom.app onePoint cycle)

private theorem signed : read.val.app onePoint image pt = (-1 : ℤ) := by
  obtain ⟨t, ht, hclass⟩ := ModuleObj.internalHomology_connecting_of_section_lift
    site ringSheaf exactSequence rel singleton cycle lifted (lift_read.trans cycle_read.symm)
  change image = (endComplex.homologyπ 1).val.app onePoint t at hclass
  rw [hclass, read_class]
  have he := ht.trans diff_read
  have readInl (s : Z.val.obj onePoint) :
      (biprod.fst : Z ⊞ Z ⟶ Z).val.app onePoint
        ((biprod.inl : Z ⟶ Z ⊞ Z).val.app onePoint s) = s :=
    congrArg (fun f : Z ⟶ Z ↦ f.val.app onePoint s)
      (biprod.inl_fst : (biprod.inl : Z ⟶ Z ⊞ Z) ≫ biprod.fst = 𝟙 Z)
  have hz := congrArg (fun s : (Z ⊞ Z).val.obj onePoint ↦
    (biprod.fst : Z ⊞ Z ⟶ Z).val.app onePoint s) he
  rw [readInl, readInl] at hz
  exact congrFun hz pt

example : image ≠ 0 := by
  intro h
  have he := congrArg (fun s : (endComplex.homology 1).val.obj onePoint ↦
    read.val.app onePoint s pt) h
  rw [signed, map_zero (read.val.app onePoint).hom] at he
  change (-1 : ℤ) = 0 at he
  norm_num at he

example : read.val.app onePoint image pt ≠ (1 : ℤ) := by rw [signed]; norm_num

/-- A witness on the covering sieve still reads `-1` at the point it covers. -/
example : ∃ (T : Sieve singleton) (W : Opens space) (k : W ⟶ singleton)
    (hpoint : (0 : Fin 2) ∈ W) (t : (endComplex.cycles 1).val.obj (op W)),
    T ∈ site singleton ∧ T k ∧
      read.val.app (op W) ((endComplex.homologyπ 1).val.app (op W) t)
        ⟨(0 : Fin 2), hpoint⟩ = (-1 : ℤ) := by
  obtain ⟨T, hT, witnesses⟩ := ModuleObj.internalHomology_connecting_exists_local_witness
    site ringSheaf exactSequence rel (U := singleton) cycle
  let a : space := (0 : Fin 2)
  obtain ⟨W, k, hk, hpoint⟩ :=
    (Opens.mem_grothendieckTopology space).mp hT a
      (show a ∈ InternalRingSheafTests.singleton from rfl)
  obtain ⟨_, t, _, _, ht⟩ := witnesses k hk
  refine ⟨T, W, k, hpoint, t, hT, hk, ?_⟩
  change (endComplex.homologyπ 1).val.app (op W) t =
    (endComplex.homology 1).val.map k.op image at ht
  rw [ht, PresheafOfModules.naturality_apply]
  exact signed

/-- The native connecting map on the explicit lift reads `-1` by the snake formula. -/
example : read.val.app onePoint image pt = (-1 : ℤ) := by
  have hcycle : (𝟙 Z : Z ⟶ Z) ≫ sequence.X₃.d 0 1 = 0 := by
    change (𝟙 Z : Z ⟶ Z) ≫ endComplex.d 0 1 = 0
    rw [end_d, comp_zero]
  have hproj : (biprod.inr : Z ⟶ Z ⊞ Z) ≫ sequence.g.f 0 = 𝟙 Z := biprod.inr_snd
  have hleft : (-(𝟙 Z) : Z ⟶ Z) ≫ sequence.f.f 1 = biprod.inr ≫ sequence.X₂.d 0 1 := by
    change (-(𝟙 Z) : Z ⟶ Z) ≫ biprod.inl = biprod.inr ≫ middle.d 0 1
    rw [middle_d]
    simp
  have hnext := ComplexShape.next_eq' (ComplexShape.up ℕ)
    (show (ComplexShape.up ℕ).Rel 1 2 from rfl)
  let leftCycle : Z ⟶ endComplex.cycles 1 :=
    endComplex.liftCycles (-(𝟙 Z)) 2 hnext (by rw [end_d, comp_zero])
  have hδ : cycleArrow ≫ endComplex.homologyπ 0 ≫ exactSequence.δ 0 1 rel =
      leftCycle ≫ endComplex.homologyπ 1 :=
    exactSequence.δ_eq 0 1 rel (𝟙 Z) hcycle biprod.inr hproj (-(𝟙 Z)) hleft 2 hnext
  have himage := congrArg (fun f : Z ⟶ endComplex.homology 1 ↦ f.val.app onePoint z) hδ
  change image = (endComplex.homologyπ 1).val.app onePoint (leftCycle.val.app onePoint z) at himage
  rw [himage, read_class]
  have hread : leftCycle ≫ endComplex.iCycles 1 = -(𝟙 Z) :=
    endComplex.liftCycles_i (-(𝟙 Z)) 2 hnext _
  exact congrArg (fun f : Z ⟶ Z ↦ f.val.app onePoint z pt) hread

private def zWhole : Z.val.obj whole :=
  fun (p : (⊤ : Opens space)) ↦ if (p.val : Fin 2).val = 0 then 1 else 3

private def cycleWhole : (endComplex.cycles 0).val.obj whole :=
  cycleArrow.val.app whole zWhole

/-- The returned cover contains the proper singleton restriction, and the lift, differential,
and left cycle on that arrow have the indicated native coordinate values. -/
example : ∃ (T : Sieve (⊤ : Opens space)) (b : (Z ⊞ Z).val.obj onePoint)
    (t : (endComplex.cycles 1).val.obj onePoint),
    T ∈ site ⊤ ∧ T restriction.unop ∧ singleton ≠ (⊤ : Opens space) ∧
      (sequence.g.f 0).val.app onePoint b pt = (1 : ℤ) ∧
      (biprod.fst : Z ⊞ Z ⟶ Z).val.app onePoint ((middle.d 0 1).val.app onePoint b) pt =
        (-1 : ℤ) ∧
      (sequence.f.f 1).val.app onePoint ((endComplex.iCycles 1).val.app onePoint t) =
        (middle.d 0 1).val.app onePoint b ∧
      read.val.app onePoint ((endComplex.homologyπ 1).val.app onePoint t) pt = (-1 : ℤ) := by
  obtain ⟨T, hT, witnesses⟩ := ModuleObj.internalHomology_connecting_exists_local_witness
    site ringSheaf exactSequence rel (U := (⊤ : Opens space)) cycleWhole
  let a : space := (0 : Fin 2)
  obtain ⟨W, k, hk, hpoint⟩ :=
    (Opens.mem_grothendieckTopology space).mp hT a (Set.mem_univ a)
  have hle : singleton ≤ W := by
    intro p hp
    have he : p = a := hp
    simpa only [he] using hpoint
  have hk' : T restriction.unop := by
    have he : homOfLE hle ≫ k = restriction.unop := Subsingleton.elim _ _
    exact he ▸ T.downward_closed hk (homOfLE hle)
  obtain ⟨b, t, hb, ht, _⟩ := witnesses restriction.unop hk'
  have proper : singleton ≠ (⊤ : Opens space) := by
    intro he
    have hm : (1 : Fin 2) ∈ (InternalRingSheafTests.singleton : Set space) := by
      rw [he]
      exact Set.mem_univ _
    exact (by decide : (1 : Fin 2) ≠ 0) hm
  have cycleWhole_read : (endComplex.iCycles 0).val.app whole cycleWhole = zWhole :=
    congrArg (fun f : Z ⟶ Z ↦ f.val.app whole zWhole)
      (endComplex.liftCycles_i (i := 0) (𝟙 Z) 1 (ComplexShape.next_eq' _ rel)
        (by rw [end_d, comp_zero]))
  change (sequence.g.f 0).val.app onePoint b =
    (endComplex.iCycles 0).val.app onePoint ((endComplex.cycles 0).val.map restriction cycleWhole)
    at hb
  rw [PresheafOfModules.naturality_apply, cycleWhole_read] at hb
  have hlift : (sequence.g.f 0).val.app onePoint b pt = (1 : ℤ) :=
    (congrFun hb pt).trans (by
      change zWhole ⟨(0 : Fin 2), Set.mem_univ _⟩ = (1 : ℤ)
      simp [zWhole])
  have hdiff : middle.d 0 1 ≫ (biprod.fst : Z ⊞ Z ⟶ Z) = -(sequence.g.f 0) := by
    change middle.d 0 1 ≫ (biprod.fst : Z ⊞ Z ⟶ Z) = -(biprod.snd : Z ⊞ Z ⟶ Z)
    rw [middle_d]
    simp
  have hvalue := congrArg (fun f : Z ⊞ Z ⟶ Z ↦ f.val.app onePoint b pt) hdiff
  change (biprod.fst : Z ⊞ Z ⟶ Z).val.app onePoint ((middle.d 0 1).val.app onePoint b) pt =
    -((sequence.g.f 0).val.app onePoint b pt) at hvalue
  rw [hlift] at hvalue
  have hproj : sequence.f.f 1 ≫ (biprod.fst : Z ⊞ Z ⟶ Z) = 𝟙 Z := biprod.inl_fst
  have hread := congrArg (fun u : (Z ⊞ Z).val.obj onePoint ↦
    (biprod.fst : Z ⊞ Z ⟶ Z).val.app onePoint u pt) ht
  have hcancel := congrArg (fun f : Z ⟶ Z ↦
    f.val.app onePoint ((endComplex.iCycles 1).val.app onePoint t) pt) hproj
  change (biprod.fst : Z ⊞ Z ⟶ Z).val.app onePoint
      ((sequence.f.f 1).val.app onePoint ((endComplex.iCycles 1).val.app onePoint t)) pt =
    ((endComplex.iCycles 1).val.app onePoint t) pt at hcancel
  refine ⟨T, b, t, hT, hk', proper, hlift, hvalue, ht, ?_⟩
  rw [read_class]
  exact hcancel.symm.trans (hread.trans hvalue)

#print axioms ModuleObj.internalHomology_connecting_of_section_lift
#print axioms ModuleObj.internalHomology_connecting_on_cover
#print axioms ModuleObj.internalHomology_connecting_exists_local_witness

end InternalModuleHomologyConnectingLocalTests
