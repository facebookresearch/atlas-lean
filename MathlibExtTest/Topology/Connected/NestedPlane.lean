/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Connected.NestedPlane
import Mathlib.Tactic

/-! # An unbounded but nonrepresentable plane set and a one-dimensional obstruction -/

open Set Metric Bornology NestedPlane
namespace NestedPlaneTest

-- Unboundedness of the entire set is not enough. The line y = 0, together with the single
-- point (0,2), has one unbounded component and an isolated (hence bounded) component.
private def marked : Set (ℝ × ℝ) := (univ ×ˢ {0}) ∪ {(0, 2)}

private lemma marked_height {S : Set (ℝ × ℝ)} (hs : IsPreconnected S) (sub : S ⊆ marked)
    (h : (0, 2) ∈ S) : S ⊆ {(0, 2)} := by
  intro p hp; rcases sub hp with low | top
  · have iv := (hs.image Prod.snd continuous_snd.continuousOn).ordConnected
    have lo : (0 : ℝ) ∈ Prod.snd '' S := ⟨p, hp, low.2⟩
    have hi : (2 : ℝ) ∈ Prod.snd '' S := ⟨(0, 2), h, rfl⟩
    obtain ⟨q, hq, eq⟩ := iv.out lo hi (show (1 : ℝ) ∈ Icc 0 2 by norm_num)
    rcases sub hq with line | point
    · change q.2 = 1 at eq; have : q.2 = 0 := line.2; linarith
    · rcases point with rfl; norm_num at eq
  · exact top

example : ¬ IsBounded marked ∧ ¬ ∃ F : ℕ → Set (ℝ × ℝ), Antitone F ∧
    (∀ n, IsClosed (F n) ∧ IsConnected (F n)) ∧ (⋂ n, F n) = marked := by
  have hc : IsClosed marked := (isClosed_univ.prod isClosed_singleton).union isClosed_singleton
  have hm : ((0, 2) : ℝ × ℝ) ∈ marked := Or.inr rfl
  constructor
  · intro hb; obtain ⟨r, hr⟩ := hb.subset_ball (0 : ℝ × ℝ)
    have hp := hr (show ((|r| + 1, 0) : ℝ × ℝ) ∈ marked from Or.inl ⟨trivial, rfl⟩)
    rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs] at hp
    linarith [le_abs_self r, le_abs_self (|r| + 1), hp.1]
  · intro rep
    rcases (representable_iff hc).mp rep with conn | all
    · have zero := marked_height conn.isPreconnected Subset.rfl hm
        (show ((0, 0) : ℝ × ℝ) ∈ marked from Or.inl ⟨trivial, rfl⟩)
      have := congrArg Prod.snd (show ((0, 0) : ℝ × ℝ) = (0, 2) from zero); norm_num at this
    · exact all _ hm (isBounded_singleton.subset (marked_height isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) (mem_connectedComponentIn hm)))

-- The empty set is also representable, with nonempty stages.
example : ∃ F : ℕ → Set (ℝ × ℝ), Antitone F ∧ (∀ n, IsClosed (F n) ∧ IsConnected (F n)) ∧
    (⋂ n, F n) = ∅ := (representable_iff isClosed_empty).mpr (Or.inr (by simp))

-- The plane in the sufficiency theorem matters. Both rays in the real line are unbounded;
-- nevertheless their union cannot even be an arbitrary nonempty intersection of intervals
-- with the middle point missing.
example : ¬ ∃ F : ℕ → Set ℝ, (∀ n, IsPreconnected (F n)) ∧
    (⋂ n, F n) = Iic (-1) ∪ Ici 1 := by
  rintro ⟨F, conn, eq⟩
  have left : (-1 : ℝ) ∈ ⋂ n, F n := eq ▸ Or.inl le_rfl
  have right : (1 : ℝ) ∈ ⋂ n, F n := eq ▸ Or.inr le_rfl
  have mid : (0 : ℝ) ∈ ⋂ n, F n := mem_iInter.mpr fun n =>
    (conn n).ordConnected.out (mem_iInter.mp left n) (mem_iInter.mp right n) (by norm_num)
  rw [eq] at mid; norm_num at mid

end NestedPlaneTest
