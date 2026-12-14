/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Native cycle representatives of restricted connecting maps

A graded section of the original right-hand map lifts a quotient cycle.
Its differential factors through the actual left-hand complex by the mapped
kernel universal property. Native `delta_eq` identifies the resulting class.
A pullback of the original homology projection supplies representatives for
any given morphism into the quotient homology, with an earned epimorphic cover.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v w

namespace HomologicalComplex.RelativeConnecting

variable {C : Type u} [Category.{v} C] [Abelian C]
    {ι : Type w} {c : ComplexShape ι}
    (S : ShortComplex (HomologicalComplex C c)) (hS : S.ShortExact) {U V : C}

/-- Factor the differential of the graded lift through the actual left-hand complex. -/
def degreeLift (i j : ι) (ρ : S.X₃.X i ⟶ S.X₂.X i)
    (hρ : ρ ≫ S.g.f i = 𝟙 _) (z : U ⟶ S.X₃.cycles i) :
    {l : U ⟶ S.X₁.X j // l ≫ S.f.f j =
      (z ≫ S.X₃.iCycles i ≫ ρ) ≫ S.X₂.d i j} := by
  let b := z ≫ S.X₃.iCycles i ≫ ρ
  have hb : b ≫ S.g.f i = z ≫ S.X₃.iCycles i := by
    simp only [b, Category.assoc, hρ, Category.comp_id]
  have hw : (b ≫ S.X₂.d i j) ≫ S.g.f j = 0 := by
    calc
      _ = (b ≫ S.g.f i) ≫ S.X₃.d i j := by
        simpa only [Category.assoc] using
          congrArg (fun k => b ≫ k) (S.g.comm i j).symm
      _ = (z ≫ S.X₃.iCycles i) ≫ S.X₃.d i j :=
        congrArg (fun k => k ≫ S.X₃.d i j) hb
      _ = 0 := by
        simp only [Category.assoc, HomologicalComplex.iCycles_d, comp_zero]
  exact KernelFork.IsLimit.lift'
    (KernelFork.mapIsLimit S.zero hS.fIsKernel (HomologicalComplex.eval C c j))
    (b ≫ S.X₂.d i j) hw

/-- The factor is a closed vector in every following degree. -/
theorem degreeLift_closed (i j k : ι) (ρ : S.X₃.X i ⟶ S.X₂.X i)
    (hρ : ρ ≫ S.g.f i = 𝟙 _) (z : U ⟶ S.X₃.cycles i) :
    (degreeLift S hS i j ρ hρ z).val ≫ S.X₁.d j k = 0 := by
  haveI : Mono S.f := hS.mono_f
  apply (cancel_mono (S.f.f k)).1
  rw [zero_comp]
  calc
    _ = ((degreeLift S hS i j ρ hρ z).val ≫ S.f.f j) ≫ S.X₂.d j k := by
      simpa only [Category.assoc] using congrArg
        (fun t => (degreeLift S hS i j ρ hρ z).val ≫ t) (S.f.comm j k).symm
    _ = ((z ≫ S.X₃.iCycles i ≫ ρ) ≫ S.X₂.d i j) ≫ S.X₂.d j k :=
      congrArg (fun t => t ≫ S.X₂.d j k) (degreeLift S hS i j ρ hρ z).property
    _ = 0 := by simp only [Category.assoc, HomologicalComplex.d_comp_d, comp_zero]

/-- The actual left-hand cycle represented by the differential of the graded lift. -/
def cycle (i j : ι) (ρ : S.X₃.X i ⟶ S.X₂.X i)
    (hρ : ρ ≫ S.g.f i = 𝟙 _) (z : U ⟶ S.X₃.cycles i) :
    U ⟶ S.X₁.cycles j :=
  S.X₁.liftCycles (degreeLift S hS i j ρ hρ z).val (c.next j) rfl
    (degreeLift_closed S hS i j (c.next j) ρ hρ z)

/-- The native connecting map has exactly this cycle representative, with its positive sign. -/
@[reassoc]
theorem cycle_homologyπ (i j : ι) (hij : c.Rel i j)
    (ρ : S.X₃.X i ⟶ S.X₂.X i) (hρ : ρ ≫ S.g.f i = 𝟙 _)
    (z : U ⟶ S.X₃.cycles i) :
    z ≫ S.X₃.homologyπ i ≫ hS.δ i j hij =
      cycle S hS i j ρ hρ z ≫ S.X₁.homologyπ j := by
  let b := z ≫ S.X₃.iCycles i ≫ ρ
  have hz : (z ≫ S.X₃.iCycles i) ≫ S.X₃.d i j = 0 := by
    simp only [Category.assoc, HomologicalComplex.iCycles_d, comp_zero]
  have hb : b ≫ S.g.f i = z ≫ S.X₃.iCycles i := by
    simp only [b, Category.assoc, hρ, Category.comp_id]
  have h := hS.δ_eq i j hij (z ≫ S.X₃.iCycles i) hz b hb
    (degreeLift S hS i j ρ hρ z).val (degreeLift S hS i j ρ hρ z).property
    (c.next j) rfl
  have hlift : S.X₃.liftCycles (z ≫ S.X₃.iCycles i) j (c.next_eq' hij) hz = z := by
    apply (cancel_mono (S.X₃.iCycles i)).1
    rw [HomologicalComplex.liftCycles_i]
  rw [hlift] at h
  exact h

/-- A native epimorphic cover of any given quotient homology class. -/
def classCover (i : ι) (κ : V ⟶ S.X₃.homology i) : C :=
  pullback (S.X₃.homologyπ i) κ

def classCoverMap (i : ι) (κ : V ⟶ S.X₃.homology i) : classCover S i κ ⟶ V :=
  pullback.snd (S.X₃.homologyπ i) κ

def classCoverCycle (i : ι) (κ : V ⟶ S.X₃.homology i) :
    classCover S i κ ⟶ S.X₃.cycles i :=
  pullback.fst (S.X₃.homologyπ i) κ

instance classCoverMap_epi (i : ι) (κ : V ⟶ S.X₃.homology i) :
    Epi (classCoverMap S i κ) := by
  change Epi (pullback.snd (S.X₃.homologyπ i) κ)
  infer_instance

/-- Both faces of the native pullback keep the original homology projection. -/
@[reassoc]
theorem classCoverCycle_homologyπ (i : ι) (κ : V ⟶ S.X₃.homology i) :
    classCoverCycle S i κ ≫ S.X₃.homologyπ i = classCoverMap S i κ ≫ κ :=
  pullback.condition

/-- The class cover and the graded section give an actual restricted-connecting cycle. -/
def classCycle (i j : ι) (ρ : S.X₃.X i ⟶ S.X₂.X i)
    (hρ : ρ ≫ S.g.f i = 𝟙 _) (κ : V ⟶ S.X₃.homology i) :
    classCover S i κ ⟶ S.X₁.cycles j :=
  cycle S hS i j ρ hρ (classCoverCycle S i κ)

/-- The original restricted connecting map is read on its earned epimorphic class cover. -/
@[reassoc]
theorem classCycle_homologyπ (i j : ι) (hij : c.Rel i j)
    (ρ : S.X₃.X i ⟶ S.X₂.X i) (hρ : ρ ≫ S.g.f i = 𝟙 _)
    (κ : V ⟶ S.X₃.homology i) :
    classCycle S hS i j ρ hρ κ ≫ S.X₁.homologyπ j =
      classCoverMap S i κ ≫ κ ≫ hS.δ i j hij := by
  calc
    _ = classCoverCycle S i κ ≫ S.X₃.homologyπ i ≫ hS.δ i j hij :=
      (cycle_homologyπ S hS i j hij ρ hρ (classCoverCycle S i κ)).symm
    _ = _ := by rw [← Category.assoc, classCoverCycle_homologyπ, Category.assoc]

end HomologicalComplex.RelativeConnecting
