/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Metrizable.Basic

@[expose] public section

namespace MathlibExt.Topology.DugundjiExtensionWanted

/-- **Dugundji extension theorem.** A continuous map from a nonempty closed subset of a
metrizable space to a real locally convex topological vector space has a continuous extension
whose image lies in the ordinary real convex hull of the original image. Consequently, the
extension stays in any convex set containing the original image, even if that set is not closed.
The target need not be Hausdorff, complete, normed, or first countable.

Source: J. Dugundji, [*An extension of Tietze's theorem*]
(https://msp.org/pjm/1951/1-3/pjm-v1-n3-p04-s.pdf), Pacific Journal of Mathematics **1**
(1951), 353–367, Theorem 4.1, Corollary 4.2, and the direct proof in §4.3. -/
theorem_wanted dugundjiExtension
    (X : Type*) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    (A : Set X) (hA : IsClosed A) (hne : A.Nonempty) (f : A → E) (hf : Continuous f) :
    ∃ g : X → E, Continuous g ∧ (∀ a : A, g a = f a) ∧
      Set.range g ⊆ convexHull ℝ (Set.range f)

end MathlibExt.Topology.DugundjiExtensionWanted
