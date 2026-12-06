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

The declaration states the Hausdorff-dimension part of this conjecture; the source's formulation
also asserts Minkowski dimension $n$.

Source: H. Wang and J. Zahl, 'Sticky Kakeya sets and the sticky Kakeya conjecture', J. Amer.
Math. Soc. 39(2) (2026), 515–585, Section 1, first paragraph, https://doi.org/10.1090/jams/1067
(arXiv:2210.09581), which states the Kakeya set conjecture in ℝⁿ for every n. -/
def conjecture : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ S : Set (Point n),
    IsCompact S → IsKakeya S → dimH S = n

/--
Claimed to hold (unrefereed): A kernel-checked Lean proof of a Mathlib-only statement that is strictly stronger
than the target (arbitrary sets, all n >= 2); correctness does not rest on the unrefereed prose.
The evidence used here is independent formal replay, not an expert certification of the
manuscript. This records only the registered targets as reported, unrefereed. Retained companion
definitions are not promoted to proved or wanted assertions; no external proof was replayed or
imported by this migration. Source: OpenAI, Local smoothing for the Euclidean wave equation
(manuscript, 25 Oct 2026), Corollary 9.1; also family 074 Every four-dimensional Kakeya set has
full Hausdorff dimension (Oct 2026),
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for KakeyaHigherDimensional,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
OpenAI announcement (26 Oct 2026),
https://openai.com/index/building-scientific-understanding-with-academic-communities/;
ademb10.com claim tracker, https://ademb10.com/claims/kakeya-all-dimensions; State of Proof
intake,
https://stateofproof.org/paper-watch/paper-2026-10-26-local-smoothing-for-the-euclidean-wave-equation;
Neal McBurnett (nealmcb), independent third-party tooling repo, independent replay of
LocalSmoothing (one Comparator config covering euclidean_local_smoothing, bochner_riesz,
spherical_restriction, kakeya_maximal, kakeya, stein_square),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Geometry/KakeyaHigherDimensional`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Geometry.KakeyaHigherDimensionalWanted
