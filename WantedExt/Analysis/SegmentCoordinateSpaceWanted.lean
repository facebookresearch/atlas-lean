/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Analysis.Real.Sqrt

namespace MathlibExt.Analysis.SegmentCoordinateSpace

open UniformSpace

noncomputable section

private def squaredTests (V : Type*) [PartialOrder V] (u : V →₀ ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (S : Fin n → Finset V),
    (∀ i, IsChain (· ≤ ·) (S i : Set V) ∧ (S i : Set V).OrdConnected) ∧
    Pairwise (fun i j => Disjoint (S i) (S j)) ∧
    r = ∑ i, (∑ v ∈ S i, u v) ^ 2}

private def nonemptyTests (V : Type*) [PartialOrder V] (u : V →₀ ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (S : Fin n → Finset V),
    0 < n ∧ (∀ i, (S i).Nonempty) ∧
    (∀ i, IsChain (· ≤ ·) (S i : Set V) ∧ (S i : Set V).OrdConnected) ∧
    Pairwise (fun i j => Disjoint (S i) (S j)) ∧
    r = Real.sqrt (∑ i, (∑ v ∈ S i, u v) ^ 2)}

private def completedUnit (V : Type*) [NormedAddCommGroup (V →₀ ℝ)] (v : V) :
    Completion (V →₀ ℝ) :=
  (Finsupp.single v 1 : V →₀ ℝ)

/-- **Coordinate space of a segment-norm completion.** On an arbitrary partial order, the
square root of the supremum of squared disjoint-segment tests is a real vector-space norm
for the standard scalar multiplication on finitely supported real vectors.
Segments are finite chains convex in the ambient order; empty segments and the empty indexed
family are allowed. The squared supremum is bounded by the square of the sum of absolute
supported coordinates, and singleton tests bound coordinate evaluation. Only for nonempty
orders is the norm also the supremum of square roots over positive-size families of nonempty
segments.

In the completion for this norm, the coordinate units are the images of `Finsupp.single v 1`.
Coordinate evaluations extend continuously and real-linearly for the standard scalar action,
with operator norm at most one. The coordinate space is their norm-closed real span in the
continuous dual, with its inherited operator norm.

Sources: OpenAI, *math*, at commit `3344da59991ed94f9ba711217b29c1d760badfa6`:
[segments](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/ForestSpace/Segments.lean#L17-L29),
[squared-test norm](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/ForestSpace/Norm.lean#L16-L28),
[nonempty refinement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/ForestSpace/Norm.lean#L252-L259),
[completion](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/ForestSpace/Completion.lean#L132-L155),
and [coordinate span](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/ForestSpace/Polar.lean#L172-L207). -/
theorem_wanted exists_segmentCoordinateSpace (V : Type*) [PartialOrder V] :
    ∃ p : AddGroupNorm (V →₀ ℝ),
      ∃ hsmul : ∀ (c : ℝ) (u : V →₀ ℝ), p (c • u) = |c| * p u,
      (∀ u : V →₀ ℝ, p u = Real.sqrt (sSup (squaredTests V u))) ∧
      (∀ u : V →₀ ℝ,
        0 ∈ squaredTests V u ∧ BddAbove (squaredTests V u) ∧
          sSup (squaredTests V u) ≤ (∑ v ∈ u.support, |u v|) ^ 2) ∧
      (∀ (u : V →₀ ℝ) (v : V), |u v| ≤ p u) ∧
      (Nonempty V → ∀ u : V →₀ ℝ, p u = sSup (nonemptyTests V u)) ∧
      (letI : NormedAddCommGroup (V →₀ ℝ) := p.toNormedAddCommGroup
       letI : NormedSpace ℝ (V →₀ ℝ) :=
         { Finsupp.module V ℝ with
           norm_smul_le := by
             intro c u
             change p (c • u) ≤ ‖c‖ * p u
             rw [hsmul c u, Real.norm_eq_abs] }
       let J := Completion (V →₀ ℝ)
       let e : V → J := completedUnit V
       ∃ eStar : V → (J →L[ℝ] ℝ),
         (∀ (v : V) (u : V →₀ ℝ), eStar v (u : J) = u v) ∧
         (∀ v : V, ‖eStar v‖ ≤ 1) ∧
         (∀ (v w : V), eStar v (e w) = (Finsupp.single w (1 : ℝ)) v) ∧
         ∃ X : Submodule ℝ (J →L[ℝ] ℝ),
           X = (Submodule.span ℝ (Set.range eStar)).topologicalClosure ∧
           IsClosed (X : Set (J →L[ℝ] ℝ)))

end

end MathlibExt.Analysis.SegmentCoordinateSpace
