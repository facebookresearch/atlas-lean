/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.FiberTransport
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-! # Tests for transport of actual fibers -/

open TopCat TopCat.FiberTransport CategoryTheory ContinuousMap Set Topology
open scoped MonoidalCategory

noncomputable section
namespace MathlibExtTest.FiberTransport

private abbrev T := AddCircle (1 : ℝ)
private def wrap : TopCat.of ℝ ⟶ TopCat.of T :=
  ofHom ⟨fun r : ℝ ↦ (r : T), AddCircle.continuous_mk' 1⟩
private theorem cov : IsCoveringMap wrap := AddCircle.isCoveringMap_coe _
private theorem wrap_lifts (W : TopCat.{0}) : HasLiftingProperty (ι₀ (X := W)) wrap := by
  constructor; intro a b sq
  let H : C(unitInterval × W, T) := b.hom.comp ⟨fun z ↦ (z.2, I.homeomorph.symm z.1),
    continuous_snd.prodMk (I.homeomorph.symm.continuous.comp continuous_fst)⟩
  have h₀ (w : W) : H (0, w) = wrap (a w) := (ConcreteCategory.congr_hom sq.w w).symm
  let L := cov.liftHomotopy H a.hom h₀
  let l : W ⊗ I ⟶ TopCat.of ℝ := ofHom (L.comp ⟨fun z ↦ (I.homeomorph z.2, z.1),
    (I.homeomorph.continuous.comp continuous_snd).prodMk continuous_fst⟩)
  exact CommSq.HasLift.mk' ⟨l, ConcreteCategory.hom_ext _ _ (cov.liftHomotopy_zero H a.hom h₀),
    ConcreteCategory.hom_ext _ _ fun z ↦ congrFun (cov.liftHomotopy_lifts H a.hom h₀)
      (I.homeomorph z.2, z.1)⟩

private abbrev F := wrap ⁻¹' {(0 : T)}
private abbrev wind (n : ℤ) : Path (0 : T) 0 := AddCircle.zsmulLoop 1 0 n

-- Around the circle the chosen endpoint map translates the actual real lift by its winding
-- number. In particular the inverse orientation gives subtraction, not the same transport.
private theorem translated (n : ℤ) (x : F) :
    (endpoint wrap wrap_lifts (wind n) x).val = x.val + n := by
  rw [endpoint_eq_coveringMonodromy wrap wrap_lifts cov]
  let L : C(unitInterval, ℝ) := ⟨fun t ↦ x.val + n * (t : ℝ), by fun_prop⟩
  have projects : wrap ∘ L = wind n := by
    funext t; change ((x.val + n * (t : ℝ) : ℝ) : T) = _
    rw [AddCircle.coe_add, show (x.val : T) = 0 from x.2, zero_add]
    change ((n * (t : ℝ) : ℝ) : T) = (((n • ((t : ℝ) * 1)) + 0 : ℝ) : T)
    simp [zsmul_eq_mul]
  have e := cov.monodromy_eq_apply_one (γ := wind n) (e := x) (Γ := L) projects (by simp [L])
  simpa [L] using e

private theorem two_mem : (2 : ℝ) ∈ F := by
  change ((2 : ℝ) : T) = 0
  rw [show (2 : ℝ) = 1 + 1 by norm_num, AddCircle.coe_add, AddCircle.coe_period 1, zero_add]

example : (endpoint wrap wrap_lifts (wind 3) ⟨2, two_mem⟩).val = 5 ∧
    (endpoint wrap wrap_lifts (wind (-3)) ⟨2, two_mem⟩).val = -1 := by
  constructor <;> rw [translated] <;> norm_num

-- This is a nonidentity automorphism *in the homotopy category*. A homotopy of maps on
-- the discrete fiber cannot disguise the displacement on the point over zero.
example : monodromy wrap wrap_lifts 0 (FundamentalGroup.fromPath (.mk (wind 1))) ≠ 1 := by
  intro he
  have h := congrArg (fun e : Aut (toHo.obj (TopCat.of F)) ↦ e.asIso.hom) he
  rw [monodromy_hom] at h
  obtain ⟨K⟩ := (CategoryTheory.Quotient.functor_map_eq_iff homotopyRel
    (TopCat.ofHom (endpoint wrap wrap_lifts (wind 1))) (𝟙 (TopCat.of F))).mp h
  let u : F := ⟨0, rfl⟩
  let : DiscreteTopology F := (cov 0).discreteTopology_fiber
  have k := K.evalAt u
  have e := (TotallyDisconnectedSpace.eq_of_continuous k k.continuous 0 1)
  rw [k.source, k.target] at e
  have := congrArg Subtype.val e
  change (endpoint wrap wrap_lifts (wind 1) u).val = 0 at this
  rw [translated] at this; norm_num [u] at this

private abbrev proj : TopCat.of (ℝ × ℝ) ⟶ TopCat.of ℝ := ofHom ContinuousMap.fst
private theorem proj_lifts (W : TopCat.{0}) : HasLiftingProperty (ι₀ (X := W)) proj := by
  constructor; intro a b sq
  let l := ofHom (b.hom.prodMk (ContinuousMap.snd.comp (a.hom.comp .fst)))
  exact CommSq.HasLift.mk' ⟨l, ConcreteCategory.hom_ext _ _ fun w ↦
    Prod.ext (ConcreteCategory.congr_hom sq.w w).symm rfl, rfl⟩

-- For a nondiscrete fiber a lift of a constant base path can shift every point by one.
-- Its endpoint map is not the identity, but nevertheless represents the identity morphism.
example : let A := proj ⁻¹' {(0 : ℝ)}
    ∃ g : C(A, A), g ≠ .id A ∧ toHo.map (ofHom g) = 𝟙 (toHo.obj (TopCat.of A)) := by
  intro A
  let L : C(unitInterval × A, ℝ × ℝ) := ⟨fun z ↦ (z.2.val.1, z.2.val.2 + z.1), by fun_prop⟩
  let g : C(A, A) := ⟨fun x ↦ ⟨L (1, x), x.2⟩,
    (L.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨g, ?_, ?_⟩
  · intro e; have he := congrArg (fun f : C(A, A) ↦ (f ⟨(0, 0), rfl⟩).val.2) e
    norm_num [g, L] at he
  · have e := functor_map_eq_of_lift proj proj_lifts (Path.refl 0) g L
      (fun x ↦ Prod.ext rfl (add_zero _)) (fun _ ↦ rfl) (fun _ x ↦ x.2)
    exact e.symm.trans ((functor proj proj_lifts).map_id (.mk 0))

end MathlibExtTest.FiberTransport
