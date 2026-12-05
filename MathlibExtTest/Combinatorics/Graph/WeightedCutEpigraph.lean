/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Graph.WeightedCutEpigraph

/-! # Boundary tests for weighted multiway cuts -/

open WeightedMultiwayCut Finset

noncomputable section

namespace WeightedMultiwayCutTest

-- The two endpoints are distinct but receive equal labels. A zero-weight edge can
-- have slack even in a global optimum, and even if one also asks for a binary `z`.
example :
    let l : Unit → Bool := fun _ => false
    let r : Unit → Bool := fun _ => true
    let f : Bool → Bool := fun _ => false
    ∃ z : Unit → ℝ, OneHot (row f) ∧ Epigraph l r (row f) z ∧
      (∀ (x : Bool → Bool → ℝ) (y : Unit → ℝ), OneHot x → Epigraph l r x y →
        (∑ e, (0 : ℝ) * z e) ≤ ∑ e, (0 : ℝ) * y e) ∧
      separation (f (l ())) (f (r ())) < z () := by
  dsimp only
  refine ⟨fun _ => 1, (oneHot_iff _).mpr ⟨_, rfl⟩, ?_, ?_, ?_⟩
  · apply (epigraph_row_iff ..).mpr
    simp [separation]
  · simp
  · simp [separation]

private def leftEnd (e : Bool) : Option Bool := if e then some false else none

private def rightEnd (e : Bool) : Option Bool := if e then some true else some false

private def weights (a b : ℝ) (e : Bool) : ℝ := if e then b else a

private def label (middle : Bool) : Option Bool → Bool
  | none => false
  | some false => middle
  | some true => true

private theorem path_cost (a b : ℝ) (f : Option Bool → Bool) (hs : f none = false)
    (ht : f (some true) = true) :
    cost leftEnd rightEnd (weights a b) f = if f (some false) then a else b := by
  cases hm : f (some false) <;>
    simp [cost, Fintype.sum_bool, leftEnd, rightEnd, weights, separation, hs, ht, hm]

-- On a path with forced opposite terminal labels, the cheaper edge is the unique
-- place to cut: choosing only the number of crossing edges cannot distinguish the choices.
example (a b : ℝ) (hab : a < b) :
    cost leftEnd rightEnd (weights a b) (label true) = a ∧
      ∀ f : Option Bool → Bool, f none = false → f (some true) = true →
        (cost leftEnd rightEnd (weights a b) f ≤ a ↔ f (some false) = true) := by
  constructor
  · exact path_cost a b (label true) rfl rfl
  · intro f hs ht
    rw [path_cost a b f hs ht]
    cases h : f (some false) <;> simp [not_le.mpr hab]

-- Distinct positive vertex charges fit two exact quotas before contraction. The one
-- quotient vertex carries their sum, not their mean, and cannot realize both quotas.
example (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    let q : Bool → Unit := fun _ => ()
    let charge : Unit → Bool → ℝ := fun _ v => if v then b else a
    fiberWeight q (charge ()) () = a + b ∧
      Quotas charge charge charge (row (id : Bool → Bool)) ∧
      ¬ ∃ g : Unit → Bool, Quotas (fun t => fiberWeight q (charge t)) charge charge (row g) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [fiberWeight, Fintype.sum_bool, add_comm]
  · intro t k
    cases k <;> simp [row, Fintype.sum_bool, Set.mem_Icc]
  · rintro ⟨g, hg⟩
    cases he : g () with
    | false =>
      have hn := (hg () true).1
      exact (not_le_of_gt (ha.trans hab)) (by simpa [row, he] using hn)
    | true =>
      have hn := (hg () false).1
      exact (not_le_of_gt ha) (by simpa [row, he] using hn)

-- Without a label, a nonempty vertex type has no one-hot matrix. With no vertices,
-- even the empty label type permits the empty labeling.
example : ¬ ∃ x : Unit → Empty → ℝ, OneHot x := by
  rintro ⟨x, hx⟩
  obtain ⟨f, _⟩ := (oneHot_iff x).mp hx
  exact (f ()).elim

example : OneHot (row (id : Empty → Empty)) :=
  (oneHot_iff _).mpr ⟨id, rfl⟩

-- Opposite orientations contribute to one and the same block-pair weight.
example (a b : ℝ) :
    fiberWeight (fun e : Bool => if e then blockPair true false else blockPair false true)
      (weights a b) (false, true) = a + b := by
  have h₁ : blockPair true false = (false, true) := by decide
  have h₂ : blockPair false true = (false, true) := by decide
  simp [fiberWeight, Fintype.sum_bool, weights, h₁, h₂, add_comm]

end WeightedMultiwayCutTest
