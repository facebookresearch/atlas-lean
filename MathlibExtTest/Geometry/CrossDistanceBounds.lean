/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.CrossDistanceBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Geometry

open MathlibExt.Geometry

-- With the origins between 6 and 7 apart, moving the endpoints by 2 and 3
-- gives the whole closed interval [1,12]. The lower band matters here.
example (r : ℝ) :
    (∃ F : ℝ → ℝ → ℝ, IsCrossDistance F ∧ (6 ≤ F 0 0 ∧ F 0 0 ≤ 7) ∧ F 2 3 = r) ↔
      1 ≤ r ∧ r ≤ 12 := by
  have h := exists_crossDistance_at_iff (fun _ : Unit => (0 : ℝ)) (fun _ => (0 : ℝ))
    (fun _ => 6) (fun _ => 7) 2 3 r
  simp only [forall_const] at h
  rw [h]
  norm_num [Real.dist_eq]
  constructor
  · rintro ⟨_, h₁, h₂, _⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

-- With only an upper bound of one at the origins, the discrepancy between
-- distances five and two forces a lower endpoint of two, not zero.
example (r : ℝ) :
    (∃ F : ℝ → ℝ → ℝ, IsCrossDistance F ∧ (0 ≤ F 0 0 ∧ F 0 0 ≤ 1) ∧ F 5 2 = r) ↔
      2 ≤ r ∧ r ≤ 8 := by
  have h := exists_crossDistance_at_iff (fun _ : Unit => (0 : ℝ)) (fun _ => (0 : ℝ))
    (fun _ => 0) (fun _ => 1) 5 2 r
  simp only [forall_const] at h
  rw [h]
  norm_num [Real.dist_eq]
  constructor
  · rintro ⟨_, _, h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

-- Fixing the origins together allows either 1 or -1 on the left to coincide
-- with 1 on the right, but not both. There is a greatest fit and no least fit.
example : ∃ G, IsGreatest {F : ℝ → ℝ → ℝ | IsCrossDistance F ∧ F 0 0 = 0} G ∧
    ¬ ∃ H, IsLeast {F : ℝ → ℝ → ℝ | IsCrossDistance F ∧ F 0 0 = 0} H := by
  have best := (isGreatest_crossDistance_iff (fun _ : Unit => (0 : ℝ)) (fun _ => (0 : ℝ))
    (fun _ => 0) (fun _ => 0)).2 (by simp)
  have realize (x : ℝ) (hx : |x| = 1) :
      ∃ F : ℝ → ℝ → ℝ, IsCrossDistance F ∧ F 0 0 = 0 ∧ F x 1 = 0 := by
    obtain ⟨F, hf, hb, e⟩ := (exists_crossDistance_at_iff (fun _ : Unit => (0 : ℝ))
      (fun _ => (0 : ℝ)) (fun _ => 0) (fun _ => 0) x 1 0).2 (by norm_num [Real.dist_eq, hx])
    exact ⟨F, hf, le_antisymm (hb ()).2 (hb ()).1, e⟩
  refine ⟨_, ⟨⟨best.1.1, le_antisymm (best.1.2 ()).2 (best.1.2 ()).1⟩, ?_⟩, ?_⟩
  · rintro F ⟨hf, he⟩
    have mem : F ∈ {f : ℝ → ℝ → ℝ | IsCrossDistance f ∧ ∀ _i : Unit, 0 ≤ f 0 0 ∧ f 0 0 ≤ 0} :=
      ⟨hf, by simp [he]⟩
    exact best.2 mem
  · rintro ⟨H, h⟩
    obtain ⟨P, hp, ep, zp⟩ := realize 1 (by norm_num)
    obtain ⟨Q, hq, eq, zq⟩ := realize (-1) (by norm_num)
    have pm : P ∈ {F : ℝ → ℝ → ℝ | IsCrossDistance F ∧ F 0 0 = 0} := ⟨hp, ep⟩
    have qm : Q ∈ {F : ℝ → ℝ → ℝ | IsCrossDistance F ∧ F 0 0 = 0} := ⟨hq, eq⟩
    have up : H 1 1 ≤ P 1 1 := h.2 pm 1 1
    have uq : H (-1) 1 ≤ Q (-1) 1 := h.2 qm (-1) 1
    have hdist := (h.1.1 1 (-1) 1 1).2
    norm_num [Real.dist_eq] at hdist
    linarith only [up, uq, zp, zq, hdist]

-- The isometric identification of the two copies is a pseudometric gluing.
example : ∃ M : PseudoMetricSpace (ℝ ⊕ ℝ), ∀ x y : ℝ,
    @dist _ M.toDist (.inl x) (.inr y) = dist x y := by
  have h : IsCrossDistance (fun x y : ℝ => dist x y) := by
    intro x z y w
    rw [abs_sub_le_iff]
    exact ⟨by linarith only [dist_triangle4 x z w y, dist_comm w y],
      by linarith only [dist_triangle4 x y w z, dist_comm w z],
      by linarith only [dist_triangle4 y x z w, dist_comm x y]⟩
  obtain ⟨M, _, _, e⟩ := (isCrossDistance_iff_pseudoMetric _).1 h
  exact ⟨M, e⟩

end MathlibExtTest.Geometry
