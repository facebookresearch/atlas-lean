/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.FiberBundle.StiefelProjection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Rotating a forgotten column, two possible normals, and overlong extensions -/

open Set Topology Topology.Stiefel
open scoped InnerProductSpace RealInnerProductSpace
noncomputable section
namespace StiefelProjectionTest
private abbrev E := EuclideanSpace ℝ (Fin 3)
private def axis (i : Fin 3) : E := EuclideanSpace.single i 1
private theorem dot (i j : Fin 3) : ⟪axis i, axis j⟫_ℝ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single i j
private def spin (t : ℝ) : E := Real.cos t • axis 1 + Real.sin t • axis 2
private theorem spin_inner (t : ℝ) : ⟪spin t, spin t⟫_ℝ = 1 := by
  simp only [spin, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, dot]
  norm_num; nlinarith [Real.sin_sq_add_cos_sq t]
private abbrev o : Frame E (Fin 1) := ⟨fun _ ↦ axis 0, orthonormal_subsingleton_iff.mpr
  (fun _ ↦ EuclideanSpace.orthonormal_single.norm_eq_one (0 : Fin 3))⟩
private abbrev F := {z : Frame E (Fin 1 ⊕ Fin 1) // forgetTail z = o}
private def orbit (t : ℝ) : F := by
  let v : Fin 1 ⊕ Fin 1 → E := Sum.elim (fun _ ↦ axis 0) (fun _ ↦ spin t)
  refine ⟨⟨v, orthonormal_iff_ite.mpr ?_⟩, Subtype.ext (funext fun i ↦ forgetTail_apply _ i)⟩
  rintro (i | i) (j | j)
  · simpa only [v, Sum.elim_inl, Subsingleton.elim i j, ite_true, ite_eq_left rfl] using (dot 0 0)
  · simp [v, spin, inner_add_right, real_inner_smul_right, dot]
  · simp [v, spin, inner_add_left, real_inner_smul_left, dot]
  · simpa only [v, Sum.elim_inr, Subsingleton.elim i j, ite_true, ite_eq_left rfl] using
      (spin_inner t)
private theorem orbit_continuous : Continuous orbit := by
  apply Continuous.subtype_mk; apply Continuous.subtype_mk; apply continuous_pi
  rintro (i | i)
  · exact continuous_const
  · change Continuous spin; unfold spin; fun_prop

-- At the chart center the fiber coordinate reads the specified vector without
-- a sign or permutation. Vary it halfway around the circle while fixing the base.
example : ∃ e : Bundle.Trivialization
    (Frame (Submodule.span ℝ (range o.val))ᗮ (Fin 1)) (forgetTail (L := Fin 1)),
    o ∈ e.baseSet ∧ ∀ t, (((e (orbit t).val).2.val 0).val : E) = spin t := by
  obtain ⟨e, he, h⟩ := exists_chart o (Fin 1)
  exact ⟨e, he, fun t ↦ by rw [h (orbit t), fiberHomeomorph_apply]; rfl⟩

example : ¬ IsCoveringMap (forgetTail (E := E) (J := Fin 1) (L := Fin 1)) := by
  intro hc; let : DiscreteTopology F := (hc o).discreteTopology_fiber
  have e := orbit_continuous.isConst_of_preconnectedSpace 0 Real.pi
  have v := congrArg (fun z : F ↦ z.val.val (Sum.inr 0) 1) e
  change spin 0 1 = spin Real.pi 1 at v
  norm_num [spin, axis] at v

-- In contrast to the rotating fiber, at codimension one there are exactly two
-- completions; an attempt to add a second further column is impossible.
example (b : Frame E (Fin 2)) :
    Nat.card {v : Frame E (Fin 2 ⊕ Fin 1) // forgetTail v = b} = 2 ∧
      b ∉ range (forgetTail (L := Fin 2)) := by
  have H := double_cover (E := E) (m := 2) (by simp) |>.2 b
  obtain ⟨e, he⟩ := H
  exact ⟨(Nat.card_congr (e.preimageSingletonHomeomorph he).toEquiv).trans (by simp),
    fun h ↦ by have := (mem_range_iff b 2).mp h; norm_num at this⟩

end StiefelProjectionTest
