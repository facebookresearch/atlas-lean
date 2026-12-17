/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Constructions.SumProd
import Mathlib.Tactic.Linarith
import MathlibExt.Analysis.Convex.BrouwerFixedPoint

/-! # The Poincaré–Miranda theorem on a rectangle -/

@[expose] public section

namespace MathlibExt.Topology.PoincareMiranda

open Set

private theorem eq_zero_of_clamp_eq {a b x u : ℝ} (h : max a (min b (x - u)) = x)
    (ha : a ≤ x) (hb : x ≤ b) (hu₁ : x = a → u ≤ 0) (hu₂ : x = b → 0 ≤ u) : u = 0 := by
  rcases lt_trichotomy u 0 with hu | hu | hu
  · have hxb : x < b := lt_of_le_of_ne hb (fun h => hu.not_ge (hu₂ h))
    have H : x < min b (x - u) := lt_min hxb (by linarith)
    exact (H.not_ge ((le_max_right ..).trans_eq h)).elim
  · exact hu
  · have hax : a < x := lt_of_le_of_ne ha (fun h => hu.not_ge (hu₁ h.symm))
    have H : max a (min b (x - u)) < x :=
      max_lt hax ((min_le_right ..).trans_lt (by linarith))
    exact (H.ne h).elim

/-- **Poincaré–Miranda on a closed rectangle.** Let `a ≤ b` coordinatewise in the real plane.
Let `F` be continuous on the rectangle `[a,b]`, with its first component nonpositive on the left
side and nonnegative on the right, and its second component nonpositive on the bottom side and
nonnegative on the top. Then the two components vanish at a common point of the rectangle.
Either or both side lengths may be zero.

Sources: Brouwer's fixed-point theorem for compact convex sets
(`MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint`), applied to the clamped map
`x ↦ x - F x` as in the proof of Scottish Book Problem 136. -/
theorem exists_common_zero {a b : ℝ × ℝ} (hab : a ≤ b)
    (F : ↥(Icc a b) → ℝ × ℝ) (hc : Continuous F)
    (h₁ : ∀ x, x.val.1 = a.1 → (F x).1 ≤ 0)
    (h₂ : ∀ x, x.val.1 = b.1 → 0 ≤ (F x).1)
    (h₃ : ∀ x, x.val.2 = a.2 → (F x).2 ≤ 0)
    (h₄ : ∀ x, x.val.2 = b.2 → 0 ≤ (F x).2) :
    ∃ x, F x = 0 := by
  let clamp (x : ℝ × ℝ) : ℝ × ℝ :=
    (max a.1 (min b.1 x.1), max a.2 (min b.2 x.2))
  have hmem (x : ℝ × ℝ) : clamp x ∈ Icc a b :=
    ⟨⟨le_max_left .., le_max_left ..⟩,
      ⟨max_le hab.1 (min_le_left ..), max_le hab.2 (min_le_left ..)⟩⟩
  have hclamp : Continuous clamp := by unfold clamp; fun_prop
  let step (x : ℝ × ℝ) := clamp (x - F ⟨clamp x, hmem x⟩)
  have hstep : Continuous step := by
    exact hclamp.comp (continuous_id.sub (hc.comp (hclamp.subtype_mk hmem)))
  have hconv : Convex ℝ (Icc a b) := by
    convert (convex_Icc (𝕜 := ℝ) a.1 b.1).prod (convex_Icc (𝕜 := ℝ) a.2 b.2) using 1
    ext x
    simp only [mem_Icc, Set.mem_prod, Prod.le_def]
    tauto
  obtain ⟨x, hx, hfix⟩ :=
    MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint isCompact_Icc hconv
      ⟨a, le_rfl, hab⟩ hstep.continuousOn (fun x _ => hmem (x - F ⟨clamp x, hmem x⟩))
  have heq : clamp x = x :=
    Prod.ext
      (by change max a.1 (min b.1 x.1) = x.1; rw [min_eq_right hx.2.1, max_eq_right hx.1.1])
      (by change max a.2 (min b.2 x.2) = x.2; rw [min_eq_right hx.2.2, max_eq_right hx.1.2])
  have hsub : (⟨clamp x, hmem x⟩ : ↥(Icc a b)) = ⟨x, hx⟩ :=
    Subtype.ext heq
  change clamp (x - F ⟨clamp x, hmem x⟩) = x at hfix
  rw [hsub] at hfix
  refine ⟨⟨x, hx⟩, Prod.ext ?_ ?_⟩
  · exact eq_zero_of_clamp_eq (congrArg Prod.fst hfix) hx.1.1 hx.2.1 (h₁ ⟨x, hx⟩) (h₂ ⟨x, hx⟩)
  · exact eq_zero_of_clamp_eq (congrArg Prod.snd hfix) hx.1.2 hx.2.2 (h₃ ⟨x, hx⟩) (h₄ ⟨x, hx⟩)

end MathlibExt.Topology.PoincareMiranda
