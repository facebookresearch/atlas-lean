/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Sites.CommAlgHomDescent
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Ring.ULift
import Mathlib.Topology.Sheaves.SheafOfFunctions

/-! Glue algebra homomorphisms over two overlapping opens of a three-point space. -/

open CategoryTheory Opposite TopologicalSpace

namespace CommAlgHomDescentTests

noncomputable section

private abbrev space : TopCat := @TopCat.of (Fin 3) ⊥
private abbrev whole : Opens space := ⊤

private def patch : Bool → Opens space
  | false => ⟨{x | x ≤ 1}, trivial⟩
  | true => ⟨{x | 1 ≤ x}, trivial⟩

private abbrev inclusion (i : Bool) : patch i ⟶ whole := homOfLE le_top
private abbrev cover : Presieve whole := Presieve.ofArrows patch inclusion

private lemma covers : Sieve.generate cover ∈ Opens.grothendieckTopology space whole := by
  rw [Opens.mem_grothendieckTopology]
  intro x _
  by_cases hx : x ≤ (1 : Fin 3)
  · refine ⟨patch false, inclusion false, ?_, hx⟩
    exact Sieve.le_generate cover _ _ (Presieve.ofArrows.mk false)
  · refine ⟨patch true, inclusion true, ?_, le_of_lt (lt_of_not_ge hx)⟩
    exact Sieve.le_generate cover _ _ (Presieve.ofArrows.mk true)

private abbrev Value := ULift.{1} ℤ

private def functions : (Opens space)ᵒᵖ ⥤ CommAlgCat.{1} ℤ where
  obj U := CommAlgCat.of ℤ (U.unop → Value)
  map {U V} f := CommAlgCat.ofHom (AlgHom.pi fun x : V.unop ↦
    Pi.evalAlgHom ℤ (fun _ : U.unop ↦ Value) ⟨x.1, f.unop.le x.2⟩)
  map_id _ := by ext a x; rfl
  map_comp _ _ := by ext a x; rfl

private abbrev source : CommAlgCat.{1} ℤ := CommAlgCat.of ℤ (Value × Value)
private abbrev homs := functions ⋙ coyoneda.obj (op source)

private def evalOn (U : Opens space) : source ⟶ functions.obj (op U) :=
  CommAlgCat.ofHom (AlgHom.pi fun x : U ↦
    if x.1 = (0 : Fin 3) then AlgHom.fst ℤ Value Value else AlgHom.snd ℤ Value Value)

private def localMaps (i : Bool) : source ⟶ functions.obj (op (patch i)) := evalOn (patch i)

private lemma compatible : Presieve.Arrows.Compatible homs inclusion localMaps := by
  intro i j Z gi gj _
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  funext x
  rfl

private lemma elementSheaf : Presieve.IsSheaf (Opens.grothendieckTopology space)
    (functions ⋙ forget (CommAlgCat.{1} ℤ)) :=
  (isSheaf_iff_isSheaf_of_type (Opens.grothendieckTopology space) _).mp
    (TopCat.Presheaf.toType_isSheaf space Value)

private lemma algebraSheaf : Presheaf.IsSheaf (Opens.grothendieckTopology space) functions := by
  intro A U S hS
  exact commAlgHomPresheaf_isSheafFor A functions S.arrows (elementSheaf S hS)

private lemma gluing : ∃! f : source ⟶ functions.obj (op whole),
    ∀ i : Bool, f ≫ functions.map (inclusion i).op = localMaps i :=
  (Presieve.isSheafFor_arrows_iff homs inclusion).mp
    ((algebraSheaf source).isSheafFor cover covers) localMaps compatible

private abbrev pair : source := (ULift.up 4, ULift.up 7)
private abbrev leftPoint : patch false := ⟨0, by change (0 : Fin 3) ≤ 1; decide⟩
private abbrev sharedLeft : patch false := ⟨1, by change (1 : Fin 3) ≤ 1; decide⟩
private abbrev sharedRight : patch true := ⟨1, by change (1 : Fin 3) ≤ 1; decide⟩
private abbrev rightPoint : patch true := ⟨2, by change (1 : Fin 3) ≤ 2; decide⟩

example : ((localMaps false).hom pair leftPoint).down = 4 := rfl
example : ((localMaps false).hom pair sharedLeft).down = 7 := rfl
example : ((localMaps true).hom pair sharedRight).down = 7 := rfl
example : ((localMaps true).hom pair rightPoint).down = 7 := rfl

private lemma evalOn_restrict (i : Bool) :
    evalOn whole ≫ functions.map (inclusion i).op = localMaps i := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  funext x
  rfl

example (f : source ⟶ functions.obj (op whole)) (hf : ∀ i : Bool,
    f ≫ functions.map (inclusion i).op = localMaps i) : f = evalOn whole := by
  obtain ⟨g, _, unique⟩ := gluing
  exact (unique f hf).trans (unique (evalOn whole) evalOn_restrict).symm

example : ∃ f : source ⟶ functions.obj (op whole),
    (∀ i : Bool, f ≫ functions.map (inclusion i).op = localMaps i) ∧
    (f.hom pair ⟨0, trivial⟩).down = 4 ∧ (f.hom pair ⟨2, trivial⟩).down = 7 := by
  obtain ⟨g, hg, unique⟩ := gluing
  have h : evalOn whole = g := unique _ evalOn_restrict
  refine ⟨g, hg, ?_⟩
  rw [← h]
  exact ⟨rfl, rfl⟩

#print axioms CategoryTheory.commAlgHomPresheaf_isSheafFor

end

end CommAlgHomDescentTests
