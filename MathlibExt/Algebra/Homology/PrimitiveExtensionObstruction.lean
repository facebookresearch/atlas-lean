/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.Tactic.Abel

/-!
# Obstructions to extending a prescribed cochain primitive

The pullback of `toCycles` along a cycle map is the object of pairs consisting of a
primitive and its variable base parameter. For a short exact sequence of complexes,
the quotient induces a map between these objects. A degreewise epimorphic cover gives
an actual lift of a quotient primitive; its differential minus the prescribed cycle
is a cycle in the kernel complex. Its homology class descends to the primitive object.

This obstruction concerns a specified primitive. Lifting in an arbitrary abelian
category is formulated after an epimorphic cover. No epimorphism of primitive objects,
global choice of primitives, or compatibility at infinitely many cuts is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex.PrimitiveExtension

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The actual abelian object of primitive/base pairs. -/
def primitiveObject (K : CochainComplex C ℤ) (n : ℤ) {U : C}
    (y : U ⟶ K.cycles (n + 1)) : C :=
  pullback (K.toCycles n (n + 1)) y

def primitiveVector (K : CochainComplex C ℤ) (n : ℤ) {U : C}
    (y : U ⟶ K.cycles (n + 1)) : primitiveObject K n y ⟶ K.X n :=
  pullback.fst (K.toCycles n (n + 1)) y

def primitiveBase (K : CochainComplex C ℤ) (n : ℤ) {U : C}
    (y : U ⟶ K.cycles (n + 1)) : primitiveObject K n y ⟶ U :=
  pullback.snd (K.toCycles n (n + 1)) y

@[reassoc]
theorem primitive_condition (K : CochainComplex C ℤ) (n : ℤ) {U : C}
    (y : U ⟶ K.cycles (n + 1)) :
    primitiveVector K n y ≫ K.toCycles n (n + 1) = primitiveBase K n y ≫ y :=
  pullback.condition

private theorem toCycles_naturality {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (n : ℤ) :
    K.toCycles n (n + 1) ≫ cyclesMap f (n + 1) = f.f n ≫ L.toCycles n (n + 1) := by
  apply (cancel_mono (L.iCycles (n + 1))).1
  calc
    _ = K.d n (n + 1) ≫ f.f (n + 1) := by
      rw [Category.assoc, cyclesMap_i, ← Category.assoc, toCycles_i]
    _ = f.f n ≫ L.d n (n + 1) := (f.comm n (n + 1)).symm
    _ = _ := by rw [Category.assoc, toCycles_i]

/-- The transition preserves the original primitive and base projections. -/
def transition {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) {U : C}
    (y : U ⟶ K.cycles (n + 1)) :
    primitiveObject K n y ⟶ primitiveObject L n (y ≫ cyclesMap f (n + 1)) :=
  pullback.lift (primitiveVector K n y ≫ f.f n) (primitiveBase K n y) (by
    rw [Category.assoc, ← toCycles_naturality f n, ← Category.assoc,
      primitive_condition, Category.assoc])

@[reassoc (attr := simp)]
theorem transition_vector {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) {U : C}
    (y : U ⟶ K.cycles (n + 1)) :
    transition f n y ≫ primitiveVector L n (y ≫ cyclesMap f (n + 1)) =
      primitiveVector K n y ≫ f.f n := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem transition_base {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) {U : C}
    (y : U ⟶ K.cycles (n + 1)) :
    transition f n y ≫ primitiveBase L n (y ≫ cyclesMap f (n + 1)) =
      primitiveBase K n y := pullback.lift_snd _ _ _

/-- Map primitive objects along an actual cochain map and a change of base parameter. -/
def primitiveMap {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) {U V : C}
    (y : U ⟶ K.cycles (n + 1)) (y' : V ⟶ L.cycles (n + 1)) (b : U ⟶ V)
    (hy : y ≫ cyclesMap f (n + 1) = b ≫ y') :
    primitiveObject K n y ⟶ primitiveObject L n y' :=
  pullback.lift (primitiveVector K n y ≫ f.f n) (primitiveBase K n y ≫ b) (by
    rw [Category.assoc, ← toCycles_naturality f n, ← Category.assoc,
      primitive_condition, Category.assoc, hy, ← Category.assoc])

@[reassoc (attr := simp)]
theorem primitiveMap_vector {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) {U V : C}
    (y : U ⟶ K.cycles (n + 1)) (y' : V ⟶ L.cycles (n + 1)) (b : U ⟶ V)
    (hy : y ≫ cyclesMap f (n + 1) = b ≫ y') :
    primitiveMap f n y y' b hy ≫ primitiveVector L n y' =
      primitiveVector K n y ≫ f.f n := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem primitiveMap_base {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) {U V : C}
    (y : U ⟶ K.cycles (n + 1)) (y' : V ⟶ L.cycles (n + 1)) (b : U ⟶ V)
    (hy : y ≫ cyclesMap f (n + 1) = b ≫ y') :
    primitiveMap f n y y' b hy ≫ primitiveBase L n y' =
      primitiveBase K n y ≫ b := pullback.lift_snd _ _ _

variable (S : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact)
    (n : ℤ) {U : C} (y : U ⟶ S.X₂.cycles (n + 1))

/-- The native cover on which the specified quotient primitive has a degreewise lift. -/
def liftCover : C :=
  pullback (S.g.f n) (primitiveVector S.X₃ n (y ≫ cyclesMap S.g (n + 1)))

def liftCoverMap : liftCover S n y ⟶
    primitiveObject S.X₃ n (y ≫ cyclesMap S.g (n + 1)) :=
  pullback.snd _ _

def liftVector : liftCover S n y ⟶ S.X₂.X n := pullback.fst _ _

include hS in
theorem liftCoverMap_epi : Epi (liftCoverMap S n y) := by
  haveI : Epi S.g := hS.epi_g
  change Epi (pullback.snd (S.g.f n)
    (primitiveVector S.X₃ n (y ≫ cyclesMap S.g (n + 1))))
  infer_instance

@[reassoc]
theorem liftVector_projection : liftVector S n y ≫ S.g.f n =
    liftCoverMap S n y ≫ primitiveVector S.X₃ n (y ≫ cyclesMap S.g (n + 1)) :=
  pullback.condition

/-- The positive residual convention agrees with native connecting maps. -/
def coverResidual : liftCover S n y ⟶ S.X₂.cycles (n + 1) :=
  liftVector S n y ≫ S.X₂.toCycles n (n + 1) -
    liftCoverMap S n y ≫ primitiveBase S.X₃ n (y ≫ cyclesMap S.g (n + 1)) ≫ y

theorem coverResidual_g : coverResidual S n y ≫ cyclesMap S.g (n + 1) = 0 := by
  have h : (liftVector S n y ≫ S.X₂.toCycles n (n + 1)) ≫
      cyclesMap S.g (n + 1) =
      (liftCoverMap S n y ≫ primitiveBase S.X₃ n
        (y ≫ cyclesMap S.g (n + 1)) ≫ y) ≫ cyclesMap S.g (n + 1) := by
    rw [Category.assoc, toCycles_naturality S.g n, ← Category.assoc,
      liftVector_projection, Category.assoc, primitive_condition, Category.assoc]
  simpa only [coverResidual, Preadditive.sub_comp, h, sub_self]

/-- Factor the original residual through the actual kernel cycle object. -/
def residualCycle : liftCover S n y ⟶ S.X₁.cycles (n + 1) := by
  haveI : Mono S.f := hS.mono_f
  exact (HomologicalComplex.cycles_left_exact S hS.exact (n + 1)).lift
    (coverResidual S n y) (by exact coverResidual_g S n y)

@[reassoc]
theorem residualCycle_f : residualCycle S hS n y ≫ cyclesMap S.f (n + 1) =
    coverResidual S n y := by
  haveI : Mono S.f := hS.mono_f
  exact (HomologicalComplex.cycles_left_exact S hS.exact (n + 1)).lift_f _ _

private theorem residualClass_kernel :
    kernel.ι (liftCoverMap S n y) ≫ residualCycle S hS n y ≫
      S.X₁.homologyπ (n + 1) = 0 := by
  haveI : Mono S.f := hS.mono_f
  let k := kernel.ι (liftCoverMap S n y)
  have hg : (k ≫ liftVector S n y) ≫ S.g.f n = 0 := by
    simp only [k, Category.assoc, liftVector_projection,
      kernel.condition_assoc, zero_comp]
  let a := (hS.exact.map (HomologicalComplex.eval C (.up ℤ) n)).lift
    (k ≫ liftVector S n y) hg
  have ha : a ≫ S.f.f n = k ≫ liftVector S n y :=
    (hS.exact.map (HomologicalComplex.eval C (.up ℤ) n)).lift_f _ _
  have hr : k ≫ residualCycle S hS n y = a ≫ S.X₁.toCycles n (n + 1) := by
    apply (cancel_mono (cyclesMap S.f (n + 1))).1
    calc
      _ = k ≫ coverResidual S n y := by rw [Category.assoc, residualCycle_f]
      _ = (k ≫ liftVector S n y) ≫ S.X₂.toCycles n (n + 1) := by
        simp only [coverResidual, Preadditive.comp_sub, k, Category.assoc,
          kernel.condition_assoc, zero_comp, sub_zero]
      _ = (a ≫ S.f.f n) ≫ S.X₂.toCycles n (n + 1) := by rw [ha]
      _ = _ := by rw [Category.assoc, ← toCycles_naturality S.f n, Category.assoc]
  rw [← Category.assoc, hr, Category.assoc, toCycles_comp_homologyπ, comp_zero]

/-- The actual homology obstruction descends from the original epimorphic lift cover. -/
def obstruction : primitiveObject S.X₃ n (y ≫ cyclesMap S.g (n + 1)) ⟶
    S.X₁.homology (n + 1) := by
  haveI : Epi (liftCoverMap S n y) := liftCoverMap_epi S hS n y
  exact (ShortComplex.kernelSequence_exact (liftCoverMap S n y)).desc
    (residualCycle S hS n y ≫ S.X₁.homologyπ (n + 1)) (by
      exact residualClass_kernel S hS n y)

/-- Original lift-cover projection of the obstruction, with the native positive sign. -/
@[reassoc]
theorem obstruction_projection : liftCoverMap S n y ≫ obstruction S hS n y =
    residualCycle S hS n y ≫ S.X₁.homologyπ (n + 1) := by
  haveI : Epi (liftCoverMap S n y) := liftCoverMap_epi S hS n y
  exact (ShortComplex.kernelSequence_exact (liftCoverMap S n y)).g_desc _ _

/-- Read the obstruction through an actual degree lift and its actual residual cycle. -/
theorem obstruction_readout {V : C}
    (x : V ⟶ primitiveObject S.X₃ n (y ≫ cyclesMap S.g (n + 1)))
    (v : V ⟶ S.X₂.X n) (z : V ⟶ S.X₁.cycles (n + 1))
    (hv : v ≫ S.g.f n = x ≫ primitiveVector S.X₃ n (y ≫ cyclesMap S.g (n + 1)))
    (hz : z ≫ cyclesMap S.f (n + 1) = v ≫ S.X₂.toCycles n (n + 1) -
      x ≫ primitiveBase S.X₃ n (y ≫ cyclesMap S.g (n + 1)) ≫ y) :
    x ≫ obstruction S hS n y = z ≫ S.X₁.homologyπ (n + 1) := by
  haveI : Mono S.f := hS.mono_f
  let a : V ⟶ liftCover S n y := pullback.lift v x hv
  have ha : a ≫ liftCoverMap S n y = x := pullback.lift_snd _ _ _
  have hav : a ≫ liftVector S n y = v := pullback.lift_fst _ _ _
  have hr : a ≫ residualCycle S hS n y = z := by
    apply (cancel_mono (cyclesMap S.f (n + 1))).1
    rw [Category.assoc, residualCycle_f, coverResidual, Preadditive.comp_sub,
      ← Category.assoc, hav, ← Category.assoc, ha, hz]
  calc
    _ = (a ≫ liftCoverMap S n y) ≫ obstruction S hS n y := by rw [ha]
    _ = _ := by rw [Category.assoc, obstruction_projection, ← Category.assoc, hr]

/-- An actual longer primitive has zero obstruction after its original transition. -/
@[reassoc (attr := simp)]
theorem transition_obstruction : transition S.g n y ≫ obstruction S hS n y = 0 := by
  have h := obstruction_readout S hS n y (transition S.g n y)
    (primitiveVector S.X₂ n y) 0 (transition_vector S.g n y).symm (by
      simp only [zero_comp, transition_base_assoc, primitive_condition, sub_self])
  simpa only [zero_comp] using h

/-- Vanishing obstruction is exactly liftability of a specified primitive after a cover. -/
theorem obstruction_eq_zero_iff_lift_after_epi {V : C}
    (x : V ⟶ primitiveObject S.X₃ n (y ≫ cyclesMap S.g (n + 1))) :
    x ≫ obstruction S hS n y = 0 ↔
      ∃ (W : C) (e : W ⟶ V) (_ : Epi e)
        (v : W ⟶ primitiveObject S.X₂ n y), e ≫ x = v ≫ transition S.g n y := by
  constructor
  · intro hx
    haveI : Mono S.f := hS.mono_f
    haveI : Epi (liftCoverMap S n y) := liftCoverMap_epi S hS n y
    obtain ⟨V₁, a, ha, w, hw⟩ :=
      surjective_up_to_refinements_of_epi (liftCoverMap S n y) x
    haveI : Epi a := ha
    let z := w ≫ residualCycle S hS n y
    have hz : z ≫ S.X₁.homologyπ (n + 1) = 0 := by
      calc
        _ = w ≫ liftCoverMap S n y ≫ obstruction S hS n y := by
          rw [z, Category.assoc, ← obstruction_projection]
        _ = (a ≫ x) ≫ obstruction S hS n y := by rw [← Category.assoc, ← hw]
        _ = 0 := by rw [Category.assoc, hx, comp_zero]
    let T := ShortComplex.mk (S.X₁.toCycles n (n + 1)) (S.X₁.homologyπ (n + 1))
      (S.X₁.toCycles_comp_homologyπ n (n + 1))
    have hT : T.Exact := T.exact_of_g_is_cokernel
      (S.X₁.homologyIsCokernel n (n + 1)
        ((ComplexShape.up ℤ).prev_eq' (by rfl)))
    obtain ⟨W, b, hb, l, hl⟩ := hT.exact_up_to_refinements z hz
    haveI : Epi b := hb
    let v₀ := b ≫ w ≫ liftVector S n y - l ≫ S.f.f n
    let e := b ≫ a
    have hcycle : v₀ ≫ S.X₂.toCycles n (n + 1) =
        e ≫ x ≫ primitiveBase S.X₃ n (y ≫ cyclesMap S.g (n + 1)) ≫ y := by
      have hbase : w ≫ liftCoverMap S n y ≫
          primitiveBase S.X₃ n (y ≫ cyclesMap S.g (n + 1)) ≫ y =
          a ≫ x ≫ primitiveBase S.X₃ n (y ≫ cyclesMap S.g (n + 1)) ≫ y := by
        rw [← Category.assoc, ← Category.assoc, ← hw, Category.assoc, Category.assoc]
      have hz' : (b ≫ z) ≫ cyclesMap S.f (n + 1) =
          (b ≫ w ≫ liftVector S n y) ≫ S.X₂.toCycles n (n + 1) -
            b ≫ a ≫ x ≫ primitiveBase S.X₃ n (y ≫ cyclesMap S.g (n + 1)) ≫ y := by
        simp only [z, Category.assoc, residualCycle_f, coverResidual,
          Preadditive.comp_sub, hbase, Category.assoc]
      have hl' : (l ≫ S.f.f n) ≫ S.X₂.toCycles n (n + 1) =
          (b ≫ z) ≫ cyclesMap S.f (n + 1) := by
        calc
          _ = (l ≫ S.X₁.toCycles n (n + 1)) ≫ cyclesMap S.f (n + 1) := by
            rw [Category.assoc, ← toCycles_naturality S.f n, Category.assoc]
          _ = _ := by simpa only [T] using congrArg (fun t => t ≫ cyclesMap S.f (n + 1)) hl.symm
      dsimp only [v₀, e]
      rw [Preadditive.sub_comp, hl', hz']
      abel
    let v : W ⟶ primitiveObject S.X₂ n y := pullback.lift v₀
      (e ≫ x ≫ primitiveBase S.X₃ n (y ≫ cyclesMap S.g (n + 1))) hcycle
    have he : Epi e := by dsimp only [e]; exact epi_comp b a
    have hv : e ≫ x = v ≫ transition S.g n y := by
      apply pullback.hom_ext
      · change (e ≫ x) ≫ primitiveVector S.X₃ n (y ≫ cyclesMap S.g (n + 1)) =
          (v ≫ transition S.g n y) ≫ primitiveVector S.X₃ n (y ≫ cyclesMap S.g (n + 1))
        rw [Category.assoc, transition_vector, ← Category.assoc]
        have hvv : v ≫ primitiveVector S.X₂ n y = v₀ := pullback.lift_fst _ _ _
        have hfg : S.f.f n ≫ S.g.f n = 0 := by
          simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
            HomologicalComplex.congr_hom S.zero n
        rw [hvv]
        simp only [v₀, e, Preadditive.sub_comp, Category.assoc,
          hfg, comp_zero, sub_zero, liftVector_projection]
        simpa only [Category.assoc] using
          congrArg (fun t => b ≫ t ≫ primitiveVector S.X₃ n
            (y ≫ cyclesMap S.g (n + 1))) hw
      · change (e ≫ x) ≫ primitiveBase S.X₃ n (y ≫ cyclesMap S.g (n + 1)) =
          (v ≫ transition S.g n y) ≫ primitiveBase S.X₃ n (y ≫ cyclesMap S.g (n + 1))
        rw [Category.assoc, transition_base]
        exact (pullback.lift_snd _ _ _).symm
    exact ⟨W, e, he, v, hv⟩
  · rintro ⟨W, e, he, v, hv⟩
    haveI := he
    apply (cancel_epi e).1
    rw [comp_zero, ← Category.assoc, hv, Category.assoc, transition_obstruction, comp_zero]

/-- This exactness uses actual primitive maps, not an assumed epi transition. -/
theorem primitive_transition_exact :
    (ShortComplex.mk (transition S.g n y) (obstruction S hS n y)
      (transition_obstruction S hS n y)).Exact := by
  apply (ShortComplex.exact_iff_exact_up_to_refinements _).mpr
  intro V x hx
  exact (obstruction_eq_zero_iff_lift_after_epi S hS n y x).1 hx

/-- Epimorphic extension of primitive objects is equivalent to vanishing of the computed map. -/
theorem transition_epi_iff_obstruction_zero :
    Epi (transition S.g n y) ↔ obstruction S hS n y = 0 := by
  constructor
  · intro ht
    haveI := ht
    apply (cancel_epi (transition S.g n y)).1
    rw [comp_zero, transition_obstruction]
  · intro h
    obtain ⟨W, e, he, v, hv⟩ :=
      (obstruction_eq_zero_iff_lift_after_epi S hS n y (𝟙 _)).1 (by rw [h, comp_zero])
    haveI := he
    rw [Category.comp_id] at hv
    exact epi_of_epi_fac hv.symm

/-- A kernel cycle is a longer primitive with zero base parameter. -/
def kernelCycleInclusion : S.X₁.cycles n ⟶ primitiveObject S.X₂ n y :=
  pullback.lift (S.X₁.iCycles n ≫ S.f.f n) 0 (by
    apply (cancel_mono (S.X₂.iCycles (n + 1))).1
    calc
      _ = S.X₁.iCycles n ≫ S.f.f n ≫ S.X₂.d n (n + 1) := by
        rw [Category.assoc, Category.assoc, toCycles_i]
      _ = S.X₁.iCycles n ≫ S.X₁.d n (n + 1) ≫ S.f.f (n + 1) := by
        rw [← S.f.comm, ← Category.assoc]
      _ = _ := by simp only [Category.assoc, iCycles_d_assoc, zero_comp])

@[reassoc (attr := simp)]
theorem kernelCycleInclusion_vector : kernelCycleInclusion S n y ≫
    primitiveVector S.X₂ n y = S.X₁.iCycles n ≫ S.f.f n := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem kernelCycleInclusion_base : kernelCycleInclusion S n y ≫
    primitiveBase S.X₂ n y = 0 := pullback.lift_snd _ _ _

include hS in
theorem kernelCycleInclusion_mono : Mono (kernelCycleInclusion S n y) := by
  haveI : Mono S.f := hS.mono_f
  haveI : Mono (kernelCycleInclusion S n y ≫ primitiveVector S.X₂ n y) := by
    rw [kernelCycleInclusion_vector]
    infer_instance
  exact mono_of_mono _ (primitiveVector S.X₂ n y)

@[reassoc]
theorem kernelCycleInclusion_transition :
    kernelCycleInclusion S n y ≫ transition S.g n y = 0 := by
  have hfg : S.f.f n ≫ S.g.f n = 0 := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
      HomologicalComplex.congr_hom S.zero n
  apply pullback.hom_ext
  · change (kernelCycleInclusion S n y ≫ transition S.g n y) ≫
        primitiveVector S.X₃ n (y ≫ cyclesMap S.g (n + 1)) = 0 ≫ _
    simp only [Category.assoc, transition_vector, kernelCycleInclusion_vector_assoc,
      hfg, comp_zero, zero_comp]
  · change (kernelCycleInclusion S n y ≫ transition S.g n y) ≫
        primitiveBase S.X₃ n (y ≫ cyclesMap S.g (n + 1)) = 0 ≫ _
    simp only [Category.assoc, transition_base, kernelCycleInclusion_base, zero_comp]

/-- The first part of the primitive-extension sequence is exact on the original cycle object. -/
theorem kernelCycleInclusion_exact :
    (ShortComplex.mk (kernelCycleInclusion S n y) (transition S.g n y)
      (kernelCycleInclusion_transition S n y)).Exact := by
  haveI : Mono S.f := hS.mono_f
  apply (ShortComplex.exact_iff_exact_up_to_refinements _).mpr
  intro V a ha
  have hb : a ≫ primitiveBase S.X₂ n y = 0 := by
    calc
      _ = (a ≫ transition S.g n y) ≫
          primitiveBase S.X₃ n (y ≫ cyclesMap S.g (n + 1)) := by
        rw [Category.assoc, transition_base]
      _ = 0 := by rw [ha, zero_comp]
  have hg : (a ≫ primitiveVector S.X₂ n y) ≫ S.g.f n = 0 := by
    calc
      _ = (a ≫ transition S.g n y) ≫
          primitiveVector S.X₃ n (y ≫ cyclesMap S.g (n + 1)) := by
        rw [Category.assoc, transition_vector, Category.assoc]
      _ = 0 := by rw [ha, zero_comp]
  have hd : (a ≫ primitiveVector S.X₂ n y) ≫ S.X₂.d n (n + 1) = 0 := by
    calc
      _ = (a ≫ primitiveVector S.X₂ n y ≫ S.X₂.toCycles n (n + 1)) ≫
          S.X₂.iCycles (n + 1) := by rw [Category.assoc, Category.assoc, toCycles_i]
      _ = (a ≫ primitiveBase S.X₂ n y ≫ y) ≫ S.X₂.iCycles (n + 1) := by
        rw [primitive_condition]
      _ = 0 := by rw [← Category.assoc a, hb, zero_comp, zero_comp]
  let c := S.X₂.liftCycles (a ≫ primitiveVector S.X₂ n y) (n + 1)
    ((ComplexShape.up ℤ).next_eq' (by rfl)) hd
  have hc : c ≫ cyclesMap S.g n = 0 := by
    apply (cancel_mono (S.X₃.iCycles n)).1
    rw [zero_comp, Category.assoc, cyclesMap_i, ← Category.assoc, c, liftCycles_i]
    exact hg
  let z := (HomologicalComplex.cycles_left_exact S hS.exact n).lift c hc
  have hz : z ≫ cyclesMap S.f n = c :=
    (HomologicalComplex.cycles_left_exact S hS.exact n).lift_f c hc
  have hza : z ≫ kernelCycleInclusion S n y = a := by
    apply pullback.hom_ext
    · change (z ≫ kernelCycleInclusion S n y) ≫ primitiveVector S.X₂ n y =
        a ≫ primitiveVector S.X₂ n y
      calc
        _ = z ≫ S.X₁.iCycles n ≫ S.f.f n := by rw [Category.assoc, kernelCycleInclusion_vector]
        _ = (z ≫ cyclesMap S.f n) ≫ S.X₂.iCycles n := by
          rw [Category.assoc, cyclesMap_i, Category.assoc]
        _ = _ := by rw [hz, c, liftCycles_i]
    · change (z ≫ kernelCycleInclusion S n y) ≫ primitiveBase S.X₂ n y =
        a ≫ primitiveBase S.X₂ n y
      rw [Category.assoc, kernelCycleInclusion_base, comp_zero, hb]
  exact ⟨V, 𝟙 V, inferInstance, z, by simpa only [Category.id_comp] using hza.symm⟩

/-- The kernel of the primitive transition is the actual cycle object of the left complex. -/
def kernelCycleInclusion_isKernel :
    IsLimit (KernelFork.ofι (kernelCycleInclusion S n y)
      (kernelCycleInclusion_transition S n y)) := by
  haveI : Mono (kernelCycleInclusion S n y) := kernelCycleInclusion_mono S hS n y
  exact (kernelCycleInclusion_exact S hS n y).fIsKernel

/-- When the prescribed cycle is zero, a quotient primitive is an actual quotient cycle. -/
def zeroQuotientCycle (U : C) :
    primitiveObject S.X₃ n ((0 : U ⟶ S.X₂.cycles (n + 1)) ≫
      cyclesMap S.g (n + 1)) ⟶ S.X₃.cycles n :=
  S.X₃.liftCycles (primitiveVector S.X₃ n (0 ≫ cyclesMap S.g (n + 1)))
    (n + 1) ((ComplexShape.up ℤ).next_eq' (by rfl)) (by
      calc
        _ = (primitiveVector S.X₃ n (0 ≫ cyclesMap S.g (n + 1)) ≫
            S.X₃.toCycles n (n + 1)) ≫ S.X₃.iCycles (n + 1) := by
          rw [Category.assoc, toCycles_i]
        _ = (primitiveBase S.X₃ n (0 ≫ cyclesMap S.g (n + 1)) ≫
            (0 ≫ cyclesMap S.g (n + 1))) ≫ S.X₃.iCycles (n + 1) := by
          rw [primitive_condition]
        _ = 0 := by simp only [zero_comp, comp_zero])

@[reassoc]
theorem zeroQuotientCycle_i (U : C) : zeroQuotientCycle S n U ≫ S.X₃.iCycles n =
    primitiveVector S.X₃ n ((0 : U ⟶ S.X₂.cycles (n + 1)) ≫
      cyclesMap S.g (n + 1)) := liftCycles_i _ _ _ _ _

/-- For zero prescribed cycle, the computed obstruction is the original native connecting
map of S, with its positive sign. No comparison of maps is an input. -/
theorem obstruction_zero_eq_native_connecting (U : C) :
    obstruction S hS n (0 : U ⟶ S.X₂.cycles (n + 1)) =
      zeroQuotientCycle S n U ≫ S.X₃.homologyπ n ≫ hS.δ n (n + 1) (by rfl) := by
  haveI : Epi (liftCoverMap S n (0 : U ⟶ S.X₂.cycles (n + 1))) :=
    liftCoverMap_epi S hS n 0
  let e := liftCoverMap S n (0 : U ⟶ S.X₂.cycles (n + 1))
  let x₃ := e ≫ primitiveVector S.X₃ n (0 ≫ cyclesMap S.g (n + 1))
  let x₂ := liftVector S n (0 : U ⟶ S.X₂.cycles (n + 1))
  let z := residualCycle S hS n (0 : U ⟶ S.X₂.cycles (n + 1))
  have hx₃ : x₃ ≫ S.X₃.d n (n + 1) = 0 := by
    calc
      _ = (e ≫ primitiveVector S.X₃ n (0 ≫ cyclesMap S.g (n + 1)) ≫
          S.X₃.toCycles n (n + 1)) ≫ S.X₃.iCycles (n + 1) := by
        rw [x₃, Category.assoc, Category.assoc, toCycles_i]
      _ = (e ≫ primitiveBase S.X₃ n (0 ≫ cyclesMap S.g (n + 1)) ≫
          (0 ≫ cyclesMap S.g (n + 1))) ≫ S.X₃.iCycles (n + 1) := by
        rw [primitive_condition]
      _ = 0 := by simp only [zero_comp, comp_zero]
  have hx₂ : x₂ ≫ S.g.f n = x₃ := liftVector_projection S n 0
  have hx₁ : (z ≫ S.X₁.iCycles (n + 1)) ≫ S.f.f (n + 1) =
      x₂ ≫ S.X₂.d n (n + 1) := by
    calc
      _ = z ≫ cyclesMap S.f (n + 1) ≫ S.X₂.iCycles (n + 1) := by
        rw [Category.assoc, cyclesMap_i, ← Category.assoc]
      _ = _ := by
        rw [← Category.assoc, z, residualCycle_f, coverResidual]
        simp only [comp_zero, sub_zero, Category.assoc, toCycles_i, x₂]
  have hδ := hS.δ_eq n (n + 1) (by rfl) x₃ hx₃ x₂ hx₂
    (z ≫ S.X₁.iCycles (n + 1)) hx₁ ((ComplexShape.up ℤ).next (n + 1)) rfl
  have h₃ : S.X₃.liftCycles x₃ (n + 1) ((ComplexShape.up ℤ).next_eq' (by rfl)) hx₃ =
      e ≫ zeroQuotientCycle S n U := by
    apply (cancel_mono (S.X₃.iCycles n)).1
    rw [liftCycles_i, Category.assoc, zeroQuotientCycle_i]
  have h₁ (hc : (z ≫ S.X₁.iCycles (n + 1)) ≫
      S.X₁.d (n + 1) ((ComplexShape.up ℤ).next (n + 1)) = 0) :
      S.X₁.liftCycles (z ≫ S.X₁.iCycles (n + 1))
        ((ComplexShape.up ℤ).next (n + 1)) rfl hc = z := by
    apply (cancel_mono (S.X₁.iCycles (n + 1))).1
    rw [liftCycles_i]
  rw [h₃, h₁] at hδ
  apply (cancel_epi e).1
  calc
    _ = z ≫ S.X₁.homologyπ (n + 1) := obstruction_projection S hS n 0
    _ = _ := by simpa only [Category.assoc] using hδ.symm

section Naturality

variable {T : ShortComplex (CochainComplex C ℤ)} (φ : S ⟶ T) {V : C}
    (y' : V ⟶ T.X₂.cycles (n + 1)) (b : U ⟶ V)
    (hy : y ≫ cyclesMap φ.τ₂ (n + 1) = b ≫ y')

/-- The right-hand square of an actual short-complex map gives the quotient primitive map. -/
def quotientPrimitiveMap :
    primitiveObject S.X₃ n (y ≫ cyclesMap S.g (n + 1)) ⟶
      primitiveObject T.X₃ n (y' ≫ cyclesMap T.g (n + 1)) :=
  primitiveMap φ.τ₃ n _ _ b (by
    rw [Category.assoc, ← cyclesMap_comp, ← φ.comm₂₃, cyclesMap_comp,
      ← Category.assoc, hy, Category.assoc])

/-- Naturality is earned from the original degree lifts and residuals. Neither the base map
nor any component of the short-complex map is required to be mono, epi or invertible. -/
@[reassoc]
theorem obstruction_naturality (hT : T.ShortExact) :
    quotientPrimitiveMap S n y φ y' b hy ≫ obstruction T hT n y' =
      obstruction S hS n y ≫ homologyMap φ.τ₁ (n + 1) := by
  haveI : Epi (liftCoverMap S n y) := liftCoverMap_epi S hS n y
  let e := liftCoverMap S n y
  let v := liftVector S n y
  let z := residualCycle S hS n y
  let q := quotientPrimitiveMap S n y φ y' b hy
  have hright : φ.τ₂.f n ≫ T.g.f n = S.g.f n ≫ φ.τ₃.f n := by
    simpa only [HomologicalComplex.comp_f] using
      HomologicalComplex.congr_hom φ.comm₂₃ n
  have hv : (v ≫ φ.τ₂.f n) ≫ T.g.f n =
      (e ≫ q) ≫ primitiveVector T.X₃ n (y' ≫ cyclesMap T.g (n + 1)) := by
    rw [Category.assoc, hright, ← Category.assoc, v, liftVector_projection]
    simp only [q, quotientPrimitiveMap, Category.assoc, primitiveMap_vector, e]
  have hleft : cyclesMap φ.τ₁ (n + 1) ≫ cyclesMap T.f (n + 1) =
      cyclesMap S.f (n + 1) ≫ cyclesMap φ.τ₂ (n + 1) := by
    rw [← cyclesMap_comp, φ.comm₁₂, cyclesMap_comp]
  have hz : (z ≫ cyclesMap φ.τ₁ (n + 1)) ≫ cyclesMap T.f (n + 1) =
      (v ≫ φ.τ₂.f n) ≫ T.X₂.toCycles n (n + 1) -
        (e ≫ q) ≫ primitiveBase T.X₃ n (y' ≫ cyclesMap T.g (n + 1)) ≫ y' := by
    calc
      _ = (z ≫ cyclesMap S.f (n + 1)) ≫ cyclesMap φ.τ₂ (n + 1) := by
        rw [Category.assoc, hleft, Category.assoc]
      _ = coverResidual S n y ≫ cyclesMap φ.τ₂ (n + 1) := by rw [z, residualCycle_f]
      _ = (v ≫ φ.τ₂.f n) ≫ T.X₂.toCycles n (n + 1) -
          e ≫ primitiveBase S.X₃ n (y ≫ cyclesMap S.g (n + 1)) ≫ b ≫ y' := by
        simp only [coverResidual, Preadditive.sub_comp, Category.assoc,
          toCycles_naturality φ.τ₂ n, hy, v, e]
      _ = _ := by simp only [q, quotientPrimitiveMap, Category.assoc, primitiveMap_base]
  have h := obstruction_readout T hT n y' (e ≫ q) (v ≫ φ.τ₂.f n)
    (z ≫ cyclesMap φ.τ₁ (n + 1)) hv hz
  apply (cancel_epi e).1
  calc
    _ = (e ≫ q) ≫ obstruction T hT n y' := by rw [Category.assoc]
    _ = (z ≫ cyclesMap φ.τ₁ (n + 1)) ≫ T.X₁.homologyπ (n + 1) := h
    _ = (z ≫ S.X₁.homologyπ (n + 1)) ≫ homologyMap φ.τ₁ (n + 1) := by
      rw [Category.assoc, ← homologyπ_naturality, Category.assoc]
    _ = _ := by rw [z, ← obstruction_projection, e, Category.assoc]

end Naturality

end CochainComplex.PrimitiveExtension
