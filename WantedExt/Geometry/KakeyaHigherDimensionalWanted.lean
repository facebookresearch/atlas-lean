/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The higher-dimensional Kakeya set conjecture
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Geometry.KakeyaHigherDimensionalWanted

open Metric

/-- Euclidean `n`-space. -/
abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A set is Kakeya if it contains a translated unit line segment in every direction. -/
def IsKakeya {n : ℕ} (S : Set (Point n)) : Prop :=
  ∀ v : Point n, ‖v‖ = 1 → ∃ a : Point n, affineSegment ℝ a (a + v) ⊆ S

/-- **The Kakeya conjecture in dimensions at least four.** The *Kakeya conjecture in dimensions
at least four* asserts that for every integer $n\geq4$, every compact set $S\subseteq\mathbb R^n$
that contains a closed unit segment $[a,a+v]$ for every unit vector $v$ has Hausdorff dimension
$n$.

**The source's claims beyond the statement above.** Wang and Zahl state the conjecture for Hausdorff
and Minkowski dimension: "A Kakeya set is a compact subset of $\mathbb{R}^n$ that contains a unit
line segment pointing in every direction. The Kakeya conjecture asserts that such sets must have
Hausdorff and Minkowski dimension $n$." (Abstract)

Source: H. Wang and J. Zahl, 'Sticky Kakeya sets and the sticky Kakeya conjecture', J. Amer.
Math. Soc. 39(2) (2026), 515–585, Section 1, first paragraph, https://doi.org/10.1090/jams/1067
(arXiv:2210.09581), which states the Kakeya set conjecture in ℝⁿ for every n. -/
def conjecture : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ S : Set (Point n),
    IsCompact S → IsKakeya S → dimH S = n

/--
The Kakeya conjecture in dimensions at least four (`conjecture`): for every `n ≥ 4`, every compact
set `S ⊆ ℝⁿ` that contains a closed unit segment `[a, a + v]` for every unit vector `v`
(`IsKakeya`) has Hausdorff dimension `n`.

This is open. OpenAI's manuscript "Local smoothing for the Euclidean wave equation"
(25 October 2026, released in the openai/math repository, not peer reviewed) claims that every
subset of `ℝⁿ` containing a unit line segment in each direction has Hausdorff dimension `n`
(Corollary 9.1).

Source: H. Wang and J. Zahl, Sticky Kakeya sets and the sticky Kakeya conjecture, J. Amer. Math.
Soc. 39 (2026), no. 2, 515–585, https://doi.org/10.1090/jams/1067 (arXiv:2210.09581),
Section 1, first paragraph; OpenAI, Local smoothing for the Euclidean wave equation (manuscript,
25 October 2026), §1.1 and Corollary 9.1.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Geometry.KakeyaHigherDimensionalWanted
