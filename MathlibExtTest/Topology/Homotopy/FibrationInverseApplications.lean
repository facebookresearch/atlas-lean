/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.FibrationInverseApplications
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.Normed.Group.AddCircle

/-! # Tests for inverse rectification over a fixed base -/

noncomputable section

open CategoryTheory ContinuousMap Set Topology TopCat.FibrationInverse
open scoped MonoidalCategory unitInterval NNReal

namespace FibrationInverseTest

private abbrev R := TopCat.of ℝ
private abbrev P := TopCat.of (ℝ × ℝ)
private abbrev p : P ⟶ R := TopCat.ofHom ContinuousMap.fst
private abbrev wrong : C(ℝ, ℝ × ℝ) := ⟨fun x => (x + 5, 17), by fun_prop⟩

private lemma liftsFst {Y : Type} [TopologicalSpace Y] (W : TopCat.{0}) :
    HasLiftingProperty (TopCat.ι₀ (X := W))
      (TopCat.ofHom ContinuousMap.fst : TopCat.of (ℝ × Y) ⟶ R) := by
  constructor; intro a b sq
  let l : W ⊗ TopCat.I ⟶ TopCat.of (ℝ × Y) := TopCat.ofHom (⟨fun z => (b z, (a z.1).2),
    b.hom.continuous.prodMk ((continuous_snd.comp a.hom.continuous).comp continuous_fst)⟩ :
    C((W ⊗ TopCat.I : TopCat), ℝ × Y))
  exact CommSq.HasLift.mk' ⟨l, ConcreteCategory.hom_ext _ _ fun x =>
    Prod.ext (ConcreteCategory.congr_hom sq.w x).symm (by rfl), rfl⟩

private def projection : (ℝ × ℝ) ≃ₕ ℝ :=
  ⟨ContinuousMap.fst, wrong, ⟨Homotopy.affine _ _⟩, ⟨Homotopy.affine _ _⟩⟩

-- The prescribed inverse lies over 7 at input 2. The rectified inverse lies over 2,
-- and keeps that coordinate throughout the homotopy, including at height -9.
example : (wrong 2).1 = 7 ∧ ∃ k : C(ℝ, ℝ × ℝ), wrong.Homotopic k ∧ (k 2).1 = 2 ∧
    ∃ H : Homotopy (k.comp ContinuousMap.fst) (.id (ℝ × ℝ)), ∀ t, (H (t, (2, -9))).1 = 2 := by
  obtain ⟨k, hk, h, ⟨H⟩, _⟩ := rectify_inverse p (𝟙 R) liftsFst (fun _ => inferInstance)
    projection.toFun (fun _ => rfl) wrong projection.left_inv projection.right_inv
  exact ⟨by norm_num [wrong], k, hk, h 2, H.toHomotopy, fun t => H.prop t (2, -9)⟩

-- The square map is not injective. Two different base labels over 4 must not be
-- identified by the induced equivalence or its homotopies.
example : let a : R ⟶ R := TopCat.ofHom ⟨fun x : ℝ => x ^ 2, by fun_prop⟩
    let U := {z : ℝ × (ℝ × ℝ) // a z.1 = z.2.1}
    let V := {z : ℝ × ℝ // a z.1 = z.2}
    ∃ (e : U ≃ₕ V) (u v : U), (e u).val = (2, 4) ∧ (e v).val = (-2, 4) ∧
      (e.invFun (e u)).val.1 = 2 ∧ (e.invFun (e v)).val.1 = -2 := by
  intro a U V
  obtain ⟨e, h, k, _, _⟩ := equivalence_after_base_change p (𝟙 R) liftsFst
    (fun _ => inferInstance) projection (fun _ => rfl) a
  let u : U := ⟨(2, (4, 13)), by norm_num [a]⟩
  let v : U := ⟨(-2, (4, -8)), by norm_num [a]⟩
  exact ⟨e, u, v, h u, h v, (k _).trans (congrArg Prod.fst (h u)),
    (k _).trans (congrArg Prod.fst (h v))⟩

-- All continuous self-maps of the line are ordinary homotopy equivalences. Over
-- the circle covering, only homeomorphisms can occur: a map cannot merge 0 and 1.
example (f : C(ℝ, ℝ)) (h : ∀ x, (f x : UnitAddCircle) = (x : UnitAddCircle)) : f 0 ≠ f 1 := by
  let c : R ⟶ TopCat.of UnitAddCircle := TopCat.ofHom
    ⟨fun x : ℝ => (x : UnitAddCircle), (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous⟩
  let e : ℝ ≃ₕ ℝ := ⟨f, .id _, ⟨Homotopy.affine _ _⟩, ⟨Homotopy.affine _ _⟩⟩
  have cov : IsCoveringMap c := AddCircle.isCoveringMap_coe (1 : ℝ)
  exact fun eq => zero_ne_one ((isHomeomorph_of_covering c c cov cov e h).injective eq)

-- The total-space map from a point to the line is an ordinary equivalence, but
-- the point over 0 has no lift at 1. Lifting for the target alone is not enough.
example : let i : C(Unit, ℝ) := .const _ 0
    (∃ e : Unit ≃ₕ ℝ, e.toFun = i) ∧ ¬ ∃ k : C(ℝ, Unit), ∀ x, i (k x) = x := by
  intro i; constructor
  · exact ⟨⟨i, .const _ (), ⟨(Homotopy.refl (.id Unit)).cast (by ext) rfl⟩,
      ⟨Homotopy.affine _ _⟩⟩, rfl⟩
  · rintro ⟨k, h⟩; exact zero_ne_one (h 1)

-- Forgetting which copy of the line one is in has a homotopy right inverse but
-- no homotopy left inverse. The one-sided conclusion must preserve the chosen sheet.
example : let D := TopCat.of (ℝ × Bool)
    let π : D ⟶ R := TopCat.ofHom ContinuousMap.fst
    let g : C(ℝ, ℝ × Bool) := ⟨fun y => (y + 5, true), by fun_prop⟩
    (∃ k : C(ℝ, ℝ × Bool), g.Homotopic k ∧ k 2 = (2, true)) ∧
    ¬ ∃ j : C(ℝ, ℝ × Bool), (j.comp π.hom).Homotopic (.id (ℝ × Bool)) := by
  intro D π g
  have constant (v : C(I, Bool)) : v 0 = v 1 :=
    (isPreconnected_range v.continuous).subsingleton (mem_range_self 0) (mem_range_self 1)
  constructor
  · obtain ⟨k, ⟨H⟩, hk, _⟩ := rectify_right_inverse π (𝟙 R) (liftsFst (Y := Bool))
      (fun _ => inferInstance) π.hom (fun _ => rfl) g ⟨Homotopy.affine _ _⟩
    refine ⟨k, ⟨H⟩, Prod.ext (hk 2) ?_⟩
    let v := ContinuousMap.snd.comp (H.evalAt 2).toContinuousMap
    exact (congrArg Prod.snd (H.apply_one 2)).symm.trans
      ((constant v).symm.trans (show (H (0, 2)).2 = true from congrArg Prod.snd (H.apply_zero 2)))
  · rintro ⟨j, ⟨J⟩⟩
    have h (b : Bool) : (j 0).2 = b :=
      (congrArg Prod.snd (J.apply_zero (0, b))).symm.trans
        ((constant (ContinuousMap.snd.comp (J.evalAt (0, b)).toContinuousMap)).trans
          (congrArg Prod.snd (J.apply_one (0, b))))
    exact Bool.false_ne_true ((h false).symm.trans (h true))

-- Lifting for the source alone is not enough either. The fold has the positive
-- section as ordinary homotopy inverse, but no vertical homotopy can connect the
-- negative lift of 1 to the positive lift: it would cross 0 without leaving |x|=1.
private abbrev fold : C(ℝ, ℝ≥0) :=
  ⟨fun x => ⟨|x|, abs_nonneg x⟩, continuous_abs.subtype_mk _⟩
private abbrev positive : C(ℝ≥0, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

example : (fold.comp positive).Homotopic (.id ℝ≥0) ∧ (positive.comp fold).Homotopic (.id ℝ) ∧
    ¬ ∃ k : C(ℝ, ℝ≥0), (∀ x, k x = fold x) ∧
      (positive.comp k).HomotopicWith (.id ℝ) (fun a => ∀ x, fold (a x) = fold x) := by
  refine ⟨⟨(Homotopy.refl (.id ℝ≥0)).cast ?_ rfl⟩, ⟨Homotopy.affine _ _⟩, ?_⟩
  · ext x; exact (abs_of_nonneg x.2).symm
  · rintro ⟨k, hk, ⟨H⟩⟩
    let v := (H.toHomotopy.evalAt (-1)).toContinuousMap
    have zero : v 0 = 1 := by
      change H (0, -1) = 1; rw [H.apply_zero]; change (k (-1) : ℝ) = 1
      rw [hk]; change |(-1 : ℝ)| = 1; norm_num
    have one : v 1 = -1 := H.apply_one _
    obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 v.continuous
      (show (0 : ℝ) ∈ Icc (v 1) (v 0) by rw [zero, one]; constructor <;> norm_num)
    have e := congrArg ((↑) : ℝ≥0 → ℝ) (H.prop t (-1))
    change |v t| = |(-1 : ℝ)| at e; rw [ht] at e; norm_num at e

end FibrationInverseTest
