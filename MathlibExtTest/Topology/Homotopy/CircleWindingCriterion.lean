/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.CircleWindingCriterion
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! # Absolute winding versus a nonzero obstruction at two marked endpoints -/

open Function Set ContinuousMap AddCircle.Phase CategoryTheory
open scoped unitInterval

noncomputable section
namespace CirclePhaseTest

private abbrev T := AddCircle (3 : ℝ)
private instance three_pos : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩
private instance interval_pathConnected : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩)
private instance interval_locallyPathConnected : LocallyPathConnectedSpace I :=
  (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
private instance circle_locallyPathConnected : LocallyPathConnectedSpace T :=
  (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (3 : ℝ))).locallyPathConnectedSpace
private abbrev castMap : C(ℝ, T) := ⟨(↑), QuotientAddGroup.continuous_mk⟩
private def twoTurns : C(I, T) := castMap.comp ⟨fun t => 6 * t.val, by fun_prop⟩
private abbrev zmap : C(I, T) := 0
private abbrev ends : Set I := {0, 1}
private lemma wrap_six : ((6 : ℝ) : T) = 0 :=
  (AddCircle.coe_eq_zero_iff 3).mpr ⟨2, by norm_num⟩
private lemma ends_eq : EqOn zmap twoTurns ends := by
  intro t ht; rcases ht with h | h
  · change t = 0 at h; subst t; change (0 : T) = ((6 * (0 : ℝ) : ℝ) : T); simp
  · change t = 1 at h; subst t; change (0 : T) = ((6 * (1 : ℝ) : ℝ) : T); simpa using wrap_six.symm

private lemma turns_winding : AddCircle.windingNumber (.of (.mk
    (differenceLoop zmap twoTurns Path.id (ends_eq (by simp)) (ends_eq (by simp))))) = 2 := by
  let L : C(I, ℝ) := ⟨fun t => 6 * t.val, by fun_prop⟩
  apply Int.cast_injective (α := ℝ)
  rw [AddCircle.windingNumber_eq_div _ L (by
    funext t; rw [differenceLoop_apply]; change _ = (L t : T) - 0; rw [sub_zero]; rfl)]
  norm_num [L]

-- The period is three, not one. The endpoint values match and the maps are freely
-- homotopic and even homotopic fixing the final endpoint alone. Fixing both is impossible.
example : zmap.Homotopic twoTurns ∧ zmap.HomotopicRel twoTurns {1} ∧
    ¬ zmap.HomotopicRel twoTurns ends := by
  have one : zmap.HomotopicRel twoTurns {1} := by
    apply (homotopicRel_iff ..).mpr
    let L : C(I, ℝ) := ⟨fun t => 6 * t.val - 6, by fun_prop⟩
    refine ⟨L, fun t => ?_, fun t ht => ?_⟩
    · change ((6 * t.val - 6 : ℝ) : T) = ((6 * t.val : ℝ) : T) - 0
      rw [AddCircle.coe_sub, wrap_six]
    · obtain rfl : t = 1 := ht; norm_num [L]
  refine ⟨one.homotopic, one, fun h => ?_⟩
  have e := (homotopicRel_iff_paths _ _ _ ends_eq (a := 0) (by simp)).mp h 1 (by simp) Path.id
  rw [turns_winding] at e; norm_num at e

-- Fixing a representative at the right endpoint chooses a particular lift of the
-- two-turn map. Its values at the left endpoint and midpoint are forced, not just residues.
example :
    ∃ L : C(I, ℝ), (∀ t, (L t : T) = twoTurns t) ∧ L 1 = -3 ∧ L 0 = -9 ∧
      L ⟨1 / 2, by constructor <;> norm_num⟩ = -6 := by
  let : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩
  have hw : winding twoTurns 1 = 1 := by
    apply MonoidHom.ext; intro γ; rw [show γ = 1 from Subsingleton.elim .., map_one]; rfl
  have h₁ : ((-3 : ℝ) : T) = twoTurns 1 := by
    change ((-(3 : ℝ) : ℝ) : T) = ((6 * 1 : ℝ) : T)
    rw [mul_one, wrap_six, AddCircle.coe_neg, AddCircle.coe_period, neg_zero]
  obtain ⟨L, ⟨hL₁, hL⟩, unique⟩ := (unique_lift_iff twoTurns 1 (-3) h₁).mpr hw
  let M : C(I, ℝ) := ⟨fun t => 6 * t.val - 9, by fun_prop⟩
  have hm : M = L := unique M ⟨by norm_num [M], funext fun t => by
    change ((6 * t.val - 9 : ℝ) : T) = ((6 * t.val : ℝ) : T)
    rw [AddCircle.coe_sub, show ((9 : ℝ) : T) = 0 from
      (AddCircle.coe_eq_zero_iff 3).mpr ⟨3, by norm_num⟩, sub_zero]⟩
  exact ⟨L, congrFun hL, hL₁, by rw [← hm]; norm_num [M], by rw [← hm]; norm_num [M]⟩

-- Identity and reflection have different windings despite agreeing at zero. Explicitly
-- the signed difference along the standard generator has winding −2.
private abbrev ident : C(T, T) := ContinuousMap.id T
private abbrev reflMap : C(T, T) := -ident
private abbrev loop : Path (0 : T) 0 := (AddCircle.zsmulLoop 3 0 1).cast rfl rfl
private abbrev gen : FundamentalGroup T 0 := .of (.mk loop)
private lemma id_value : (winding ident 0 gen).toAdd = 1 := by
  change AddCircle.windingNumber (.of (.mk (loop.map ident.continuous))) = 1
  have e : loop.map ident.continuous = AddCircle.zsmulLoop 3 0 1 := by ext; rfl
  rw [e]; exact AddCircle.windingNumber_zsmulLoop 0 1
private lemma reflection_value : (winding reflMap 0 gen).toAdd = -1 := by
  change AddCircle.windingNumber (.of (.mk (loop.map reflMap.continuous))) = -1
  let L : C(I, ℝ) := ⟨fun t => -(t.val * 3), by fun_prop⟩
  apply Int.cast_injective (α := ℝ)
  rw [AddCircle.windingNumber_eq_div _ L (by
    funext t; change ((-(t.val * 3) : ℝ) : T) = -(AddCircle.zsmulLoop 3 0 1 t)
    rw [AddCircle.coe_neg]; apply congrArg Neg.neg
    change ((t.val * 3 : ℝ) : T) = (((1 : ℤ) • (t.val * 3 : ℝ) + 0 : ℝ) : T); simp)]
  norm_num [L]

example : (winding (reflMap - ident) 0 gen).toAdd = -2 ∧ ¬ident.Homotopic reflMap := by
  refine ⟨?_, fun h => ?_⟩
  · rw [winding_sub, id_value, reflection_value]; norm_num
  · have e := congrArg (fun k : FundamentalGroup T 0 →* Multiplicative ℤ => (k gen).toAdd)
      ((homotopic_iff_winding_eq _ _ 0).mp h)
    change (winding ident 0 gen).toAdd = (winding reflMap 0 gen).toAdd at e
    rw [id_value, reflection_value] at e; norm_num at e

-- The identity itself has no real phase, but the difference with a nonzero rotation does.
example : let rot := ident + ContinuousMap.const T ((1 : ℝ) : T)
    ident.Homotopic rot ∧ ¬ ∃ L : C(T, ℝ), ∀ x, (L x : T) = ident x := by
  intro rot
  refine ⟨(homotopic_iff ..).mpr ⟨ContinuousMap.const T (1 : ℝ), fun x => ?_⟩, ?_⟩
  · change _ = (x + ((1 : ℝ) : T)) - x; abel
  · rintro ⟨L, hL⟩
    have hf := AddCircle.windingNumber_eq_div loop (L.comp loop.toContinuousMap)
      (funext fun t => hL _)
    have h : AddCircle.windingNumber (.of (.mk loop)) = 1 := AddCircle.windingNumber_zsmulLoop 0 1
    rw [h] at hf; change ((1 : ℤ) : ℝ) = (L (loop 1) - L (loop 0)) / 3 at hf
    rw [loop.source, loop.target, sub_self, zero_div] at hf; norm_num at hf

-- Connectedness matters for the specified-lift test. On two components the zero map is
-- homotopic to itself relative to everything, although a chosen lift has different values.
example : let f : C(Bool, T) := 0
    ∃ L : C(Bool, ℝ), (∀ b, (L b : T) = f b - f b) ∧ L false ≠ L true ∧
      f.HomotopicRel f univ := by
  intro f
  let L : C(Bool, ℝ) := ⟨fun b => if b then 3 else 0, continuous_of_discreteTopology⟩
  refine ⟨L, ?_, by norm_num [L], ⟨HomotopyRel.refl f univ⟩⟩
  intro b; cases b
  · simp [L]
  · simpa only [L, ContinuousMap.coe_mk, ite_true, sub_self] using AddCircle.coe_period (3 : ℝ)

-- The textbook result is about the geometric unit circle, not just an additive quotient.
example : let f : C(ℝ, Circle) := ⟨Circle.exp, Circle.exp.continuous⟩
    f.Nullhomotopic ∧ f Real.pi ≠ f 0 := by
  intro f; refine ⟨nullhomotopic_circle_of_finite (0 : ℝ) f, ?_⟩
  change Circle.exp Real.pi ≠ Circle.exp 0; rw [Circle.exp_zero]; exact Circle.exp_pi_ne_one

end CirclePhaseTest
