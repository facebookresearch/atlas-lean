/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Order.LeftContinuousRepresentative

open Set Function Filter Topology Real

-- A decreasing function is covered, without negating the conclusion's left limit.
example : {x : ℝ | leftLim (fun t : ℝ => -t) x ≠ -x}.Countable := by
  apply countable_leftLim_ne_of_monotone_or_antitone
  exact Or.inr fun _ _ h => neg_le_neg h

-- The result also covers the closed interval with a genuine left endpoint.
example : ∃ g : Icc (0 : ℝ) 1 → ℝ, {x | g x ≠ x.1}.Countable ∧
    ∀ x : Icc (0 : ℝ) 1, (∃ y : Icc (0 : ℝ) 1, y < x) → Tendsto g (𝓝[<] x) (𝓝 (g x)) :=
  exists_leftContinuous_representative (f := Subtype.val) (Or.inl fun _ _ h => h)

-- Changing a left-continuous function at just the origin cannot produce a different
-- left-continuous function.
example {f : ℝ → ℝ} (hf : ∀ x, Tendsto f (𝓝[<] x) (𝓝 (f x))) (h : ∀ x ≠ 0, f x = 2) :
    f 0 = 2 := by
  have hs : {x | f x ≠ 2} ⊆ ({0} : Set ℝ) := by
    intro x hx
    by_contra hn
    exact hx (h x hn)
  have he := eq_of_leftContinuous_of_countable_ne (g := fun _ => 2) hf
    (fun _ => tendsto_const_nhds) (Set.Countable.mono hs (countable_singleton _))
  exact congrFun he 0
