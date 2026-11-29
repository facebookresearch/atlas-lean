/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomologyFunctorComposition
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic

/-!
# Two successive universe lifts on nonzero homology

The short complex with three terms ℤ/2 and zero arrows is not exact and has
homology ℤ/2. Its class of1 is formed from the actual cycle-class projection.
The native functors ULift from module world0 to1 and from1 to2 give two
nonidentity exact functors. Both canonical composed comparison routes carry
an independently formed target cycle and homology class to the nested lift
of1. Thus the comparison laws apply to a short complex with nonzero homology.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologyFunctorCompositionTests

universe v

private abbrev C₀ := ModuleCat.{0} ℤ
private abbrev C₁ := ModuleCat.{1} ℤ
private abbrev C₂ := ModuleCat.{2} ℤ
private abbrev N : C₀ := ModuleCat.of ℤ (ZMod 2)
private abbrev F : C₀ ⥤ C₁ := ModuleCat.uliftFunctor.{1,0} ℤ
private abbrev G : C₁ ⥤ C₂ := ModuleCat.uliftFunctor.{2,1} ℤ

private abbrev S : ShortComplex C₀ :=
  ShortComplex.mk (0 : N ⟶ N) (0 : N ⟶ N) (zero_comp _)
private abbrev SF := S.map F
private abbrev T := SF.map G

private def d₀ : S.LeftHomologyData := ShortComplex.LeftHomologyData.ofZeros S rfl rfl
private theorem target_f_zero : T.f = 0 := by
  change G.map (F.map (0 : N ⟶ N)) = 0
  rw [F.map_zero, G.map_zero]
private theorem target_g_zero : T.g = 0 := by
  change G.map (F.map (0 : N ⟶ N)) = 0
  rw [F.map_zero, G.map_zero]
private def d₂ : T.LeftHomologyData :=
  ShortComplex.LeftHomologyData.ofZeros T target_f_zero target_g_zero

private lemma zeros_cycles_hom (A : ShortComplex (ModuleCat.{v} ℤ))
    (hf : A.f = 0) (hg : A.g = 0) :
    (ShortComplex.LeftHomologyData.ofZeros A hf hg).cyclesIso.hom = A.iCycles := by
  let d := ShortComplex.LeftHomologyData.ofZeros A hf hg
  let e : A.cycles ≅ A.X₂ := d.cyclesIso
  change @Eq (A.cycles ⟶ A.X₂) e.hom A.iCycles
  have h := d.cyclesIso_hom_comp_i
  change e.hom ≫ 𝟙 A.X₂ = A.iCycles at h
  exact (Category.comp_id e.hom).symm.trans h

private lemma zeros_homologyπ (A : ShortComplex (ModuleCat.{v} ℤ))
    (hf : A.f = 0) (hg : A.g = 0) :
    A.homologyπ ≫ (ShortComplex.LeftHomologyData.ofZeros A hf hg).homologyIso.hom =
      (ShortComplex.LeftHomologyData.ofZeros A hf hg).cyclesIso.hom := by
  let d := ShortComplex.LeftHomologyData.ofZeros A hf hg
  let eC : A.cycles ≅ A.X₂ := d.cyclesIso
  let eH : A.homology ≅ A.X₂ := d.homologyIso
  change @Eq (A.cycles ⟶ A.X₂) (A.homologyπ ≫ eH.hom) eC.hom
  have h := d.homologyπ_comp_homologyIso_hom
  change A.homologyπ ≫ eH.hom = eC.hom ≫ 𝟙 A.X₂ at h
  exact h.trans (Category.comp_id eC.hom)

private lemma zeros_class_value (A : ShortComplex (ModuleCat.{v} ℤ))
    (hf : A.f = 0) (hg : A.g = 0) (x : A.X₂) :
    (ShortComplex.LeftHomologyData.ofZeros A hf hg).homologyIso.hom.hom
        (A.homologyπ.hom
          ((ShortComplex.LeftHomologyData.ofZeros A hf hg).cyclesIso.inv.hom x)) = x := by
  let d := ShortComplex.LeftHomologyData.ofZeros A hf hg
  let eC : A.cycles ≅ A.X₂ := d.cyclesIso
  let eH : A.homology ≅ A.X₂ := d.homologyIso
  change @Eq A.X₂ (eH.hom.hom (A.homologyπ.hom (eC.inv.hom x))) x
  have hp : A.homologyπ ≫ eH.hom = eC.hom := zeros_homologyπ A hf hg
  have h := ConcreteCategory.congr_hom hp (eC.inv.hom x)
  change eH.hom.hom (A.homologyπ.hom (eC.inv.hom x)) = eC.hom.hom (eC.inv.hom x) at h
  exact h.trans (ModuleCat.hom_inv_apply eC x)

private abbrev sourceCycle : S.cycles := d₀.cyclesIso.inv.hom (1 : ZMod 2)
private abbrev sourceClass : S.homology := S.homologyπ.hom sourceCycle
private abbrev unit₂ : T.X₂ := ULift.up (ULift.up (1 : ZMod 2))
private abbrev targetCycle : T.cycles := d₂.cyclesIso.inv.hom unit₂
private abbrev targetClass : T.homology := T.homologyπ.hom targetCycle
private abbrev cycleComposite := (S.mapCyclesIso (F ⋙ G)).hom
private abbrev cycleIterated :=
  (SF.mapCyclesIso G).hom ≫ G.map (S.mapCyclesIso F).hom
private abbrev homologyComposite := (S.mapHomologyIso (F ⋙ G)).hom
private abbrev homologyIterated :=
  (SF.mapHomologyIso G).hom ≫ G.map (S.mapHomologyIso F).hom

private lemma cycle_characteristic :
    cycleComposite ≫ G.map (F.map d₀.cyclesIso.hom) = d₂.cyclesIso.hom := by
  have h : cycleComposite ≫ G.map (F.map S.iCycles) = T.iCycles :=
    S.mapCyclesIso_hom_iCycles (F ⋙ G)
  have h₀ : d₀.cyclesIso.hom = S.iCycles := zeros_cycles_hom S rfl rfl
  have h₂ : d₂.cyclesIso.hom = T.iCycles :=
    zeros_cycles_hom T target_f_zero target_g_zero
  exact ((congrArg (fun m => cycleComposite ≫ G.map (F.map m)) h₀).trans h).trans h₂.symm

private lemma homology_characteristic :
    homologyComposite ≫ G.map (F.map d₀.homologyIso.hom) = d₂.homologyIso.hom := by
  let c₀ : S.cycles ⟶ S.X₂ := d₀.cyclesIso.hom
  let h₀ : S.homology ⟶ S.X₂ := d₀.homologyIso.hom
  let c₂ : T.cycles ⟶ T.X₂ := d₂.cyclesIso.hom
  let h₂ : T.homology ⟶ T.X₂ := d₂.homologyIso.hom
  change @Eq (T.homology ⟶ T.X₂) (homologyComposite ≫ G.map (F.map h₀)) h₂
  have hp : T.homologyπ ≫ homologyComposite =
      cycleComposite ≫ G.map (F.map S.homologyπ) :=
    ShortComplex.homologyπ_comp_mapHomologyIso_hom S (F ⋙ G)
  have hsource : S.homologyπ ≫ h₀ = c₀ := zeros_homologyπ S rfl rfl
  have htarget : T.homologyπ ≫ h₂ = c₂ :=
    zeros_homologyπ T target_f_zero target_g_zero
  have hcycle : cycleComposite ≫ G.map (F.map c₀) = c₂ := cycle_characteristic
  apply (cancel_epi T.homologyπ).1
  calc
    T.homologyπ ≫ (homologyComposite ≫ G.map (F.map h₀)) =
        (T.homologyπ ≫ homologyComposite) ≫ G.map (F.map h₀) :=
      (Category.assoc _ _ _).symm
    _ = (cycleComposite ≫ G.map (F.map S.homologyπ)) ≫ G.map (F.map h₀) :=
      congrArg (fun f => f ≫ G.map (F.map h₀)) hp
    _ = cycleComposite ≫ G.map (F.map (S.homologyπ ≫ h₀)) := by
      rw [Category.assoc, ← G.map_comp, ← F.map_comp]
    _ = cycleComposite ≫ G.map (F.map c₀) :=
      congrArg (fun f : S.cycles ⟶ S.X₂ => cycleComposite ≫ G.map (F.map f)) hsource
    _ = c₂ := hcycle
    _ = T.homologyπ ≫ h₂ := htarget.symm

example : ¬ S.Exact := by
  intro h
  obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff S).1 h (1 : ZMod 2) (by rfl)
  change (0 : ZMod 2) = 1 at hx
  exact (by decide : (0 : ZMod 2) ≠ 1) hx

example : d₀.homologyIso.hom.hom sourceClass = (1 : ZMod 2) :=
  zeros_class_value S rfl rfl (1 : ZMod 2)

example : sourceClass ≠ 0 := by
  let e : S.homology ≅ N := d₀.homologyIso
  have hx : e.hom.hom sourceClass = (1 : ZMod 2) :=
    zeros_class_value S rfl rfl (1 : ZMod 2)
  intro h
  have hv := congrArg e.hom.hom h
  rw [hx, map_zero] at hv
  exact (by decide : (1 : ZMod 2) ≠ 0) hv

example : d₂.homologyIso.hom.hom targetClass = unit₂ :=
  zeros_class_value T target_f_zero target_g_zero unit₂

example : targetClass ≠ 0 := by
  let e : T.homology ≅ T.X₂ := d₂.homologyIso
  have hx : e.hom.hom targetClass = unit₂ :=
    zeros_class_value T target_f_zero target_g_zero unit₂
  intro h
  have hv := congrArg e.hom.hom h
  rw [hx, map_zero] at hv
  have hz := congrArg (fun x : T.X₂ => x.down.down) hv
  exact (by decide : (1 : ZMod 2) ≠ 0) hz

example :
    (G.map (F.map d₀.cyclesIso.hom)).hom (cycleComposite.hom targetCycle) = unit₂ := by
  let e₀ : S.cycles ≅ S.X₂ := d₀.cyclesIso
  let e₂ : T.cycles ≅ T.X₂ := d₂.cyclesIso
  change @Eq T.X₂ ((G.map (F.map e₀.hom)).hom (cycleComposite.hom targetCycle)) unit₂
  have hh : cycleComposite ≫ G.map (F.map e₀.hom) = e₂.hom := cycle_characteristic
  have h := ConcreteCategory.congr_hom hh targetCycle
  change (G.map (F.map e₀.hom)).hom (cycleComposite.hom targetCycle) =
    e₂.hom.hom (e₂.inv.hom unit₂) at h
  exact h.trans (ModuleCat.hom_inv_apply e₂ unit₂)

example :
    (G.map (F.map d₀.cyclesIso.hom)).hom (cycleIterated.hom targetCycle) = unit₂ := by
  let e₀ : S.cycles ≅ S.X₂ := d₀.cyclesIso
  let e₂ : T.cycles ≅ T.X₂ := d₂.cyclesIso
  change @Eq T.X₂ ((G.map (F.map e₀.hom)).hom (cycleIterated.hom targetCycle)) unit₂
  have he : cycleComposite = cycleIterated := ShortComplex.mapCyclesIso_comp_hom S F G
  rw [← he]
  have hh : cycleComposite ≫ G.map (F.map e₀.hom) = e₂.hom := cycle_characteristic
  have h := ConcreteCategory.congr_hom hh targetCycle
  change (G.map (F.map e₀.hom)).hom (cycleComposite.hom targetCycle) =
    e₂.hom.hom (e₂.inv.hom unit₂) at h
  exact h.trans (ModuleCat.hom_inv_apply e₂ unit₂)

example :
    (G.map (F.map d₀.homologyIso.hom)).hom (homologyComposite.hom targetClass) = unit₂ := by
  have h := ConcreteCategory.congr_hom homology_characteristic targetClass
  simp only [ConcreteCategory.comp_apply] at h
  exact h.trans (zeros_class_value T target_f_zero target_g_zero unit₂)

example :
    (G.map (F.map d₀.homologyIso.hom)).hom (homologyIterated.hom targetClass) = unit₂ := by
  have he : homologyComposite = homologyIterated :=
    ShortComplex.mapHomologyIso_comp_hom S F G
  rw [← he]
  have h := ConcreteCategory.congr_hom homology_characteristic targetClass
  simp only [ConcreteCategory.comp_apply] at h
  exact h.trans (zeros_class_value T target_f_zero target_g_zero unit₂)

example :
    S.mapHomologyIso (F ⋙ G) =
      SF.mapHomologyIso G ≪≫ G.mapIso (S.mapHomologyIso F) :=
  ShortComplex.mapHomologyIso_comp S F G

end HomologyFunctorCompositionTests
