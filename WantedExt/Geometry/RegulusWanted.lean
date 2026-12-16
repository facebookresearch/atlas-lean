/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Topology.Defs.Basic
public import MathlibExt.Geometry.LinesInEuclideanThreeSpaceShared

@[expose] public section

namespace WantedExt.Geometry.RegulusWanted

open MathlibExt.Geometry.LinesInEuclideanThreeSpaceShared

/-- **Regulus.** For three pairwise skew lines $\ell_1, \ell_2, \ell_3$ in $\mathbb{R}^3$, the
regulus they determine is the closure of the union of all lines that meet each of $\ell_1$,
$\ell_2$ and $\ell_3$. Pairwise skew means disjoint and nonparallel, meeting means having
nonempty intersection, and the closure is taken in the Euclidean topology.

Source: L. Guth and N. H. Katz, *On the Erdős distinct distance problem in the plane*,
§1, pp. 2–3, https://arxiv.org/pdf/1011.4105v3#page=2. -/
public def_wanted regulus (l₁ l₂ l₃ : AffineSubspace ℝ E3)
    (h₁ : IsLine l₁) (h₂ : IsLine l₂) (h₃ : IsLine l₃)
    (h₁₂ : Disjoint (l₁ : Set E3) (l₂ : Set E3) ∧ ¬ l₁.Parallel l₂)
    (h₁₃ : Disjoint (l₁ : Set E3) (l₃ : Set E3) ∧ ¬ l₁.Parallel l₃)
    (h₂₃ : Disjoint (l₂ : Set E3) (l₃ : Set E3) ∧ ¬ l₂.Parallel l₃) :
    {R : Set E3 // R = closure {x : E3 | ∃ l : AffineSubspace ℝ E3,
      IsLine l ∧ x ∈ l ∧
      ((l : Set E3) ∩ (l₁ : Set E3)).Nonempty ∧
      ((l : Set E3) ∩ (l₂ : Set E3)).Nonempty ∧
      ((l : Set E3) ∩ (l₃ : Set E3)).Nonempty}}

end WantedExt.Geometry.RegulusWanted
