/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.TemplateContacts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.Convex

open MathlibExt.Analysis.Convex

private def site (i : Bool) : ℝ := if i then 0 else -1
private def lower (i : Bool) : ℝ := if i then 0 else 2
private noncomputable def shape (i : Bool) (y : ℝ) : ℝ := if i then max 0 y else 0

-- Each template on its own fits below max 2 y. Together the constant template
-- forces the hinge up by two units, including beyond both contact sites.
example (R : ℝ) :
    (∃ f : ℝ → ℝ, ConvexOn ℝ Set.univ f ∧ LipschitzWith 1 f ∧ f ≤ (fun y => max 2 (R + y)) ∧
      IsLeast {h : ℝ → ℝ | (∀ i, lower i ≤ h (site i)) ∧
        ∀ i y, h (site i) + (shape i y - shape i (site i)) ≤ h y} f) ↔ 2 ≤ R := by
  have hc (i : Bool) : ConvexOn ℝ Set.univ (shape i) := by
    cases i
    · exact convexOn_const 0 convex_univ
    · exact (convexOn_const 0 convex_univ).sup (convexOn_id convex_univ)
  have hk (i : Bool) : LipschitzWith 1 (shape i) := by
    cases i
    · exact (LipschitzWith.const 0).weaken zero_le
    · change LipschitzWith 1 (fun z : ℝ => max 0 z)
      simpa using (LipschitzWith.const (α := ℝ) (0 : ℝ)).max LipschitzWith.id
  rw [exists_least_template_contact_iff site shape lower (fun y => max 2 (R + y)) 1 hc hk]
  constructor
  · intro h
    have hpath := h (fun n => if n = 0 then false else true) 1 2
    norm_num [site, lower, shape, le_max_iff] at hpath
    linarith
  · intro h p n y
    let F (z : ℝ) := 2 + max 0 z
    have hl (i : Bool) : lower i ≤ F (site i) := by cases i <;> norm_num [lower, site, F]
    have ht (i : Bool) (z : ℝ) : F (site i) + (shape i z - shape i (site i)) ≤ F z := by
      cases i
      · norm_num [site, shape, F]
      · simp [site, shape, F]
    refine (template_contact_path_le site shape lower F hl ht p n y).trans ?_
    unfold F
    rcases le_total y 0 with hy | hy
    · rw [max_eq_left hy, add_zero]
      exact le_max_left _ _
    · rw [max_eq_right hy]
      exact le_max_of_le_right (add_le_add_left h _)

end MathlibExtTest.Analysis.Convex
