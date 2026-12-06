/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Source record `OWR-13750336-006`
# The general Kakeya dimension conjecture: dim E ≥ dim D + 1

Oberwolfach Reports, Report 25/2023 (DOI 10.4171/OWR/2023/25).
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Geometry.KakeyaDirectionDimensionWanted

/-- The set of directions (unit vectors) in which `E` contains a unit line segment. -/
def segmentDirections {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ‖v‖ = 1 ∧ ∃ a : EuclideanSpace ℝ (Fin n), affineSegment ℝ a (a + v) ⊆ E}

/-- Oberwolfach Report 25/2023 (general Kakeya dimension conjecture): if `E ⊆ ℝⁿ` contains a unit
segment in every direction of a nonempty set `D`, then `dim_H E ≥ dim_H D + 1`. -/
def conjecture : Prop :=
  ∀ (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))), (segmentDirections E).Nonempty →
    dimH (segmentDirections E) + 1 ≤ dimH E

-- Carried source audit `OWR-13750336-006` (see the Moved/ record).

/--
The general Kakeya conjecture `conjecture`: for every `n` and every `E ⊆ ℝⁿ` whose set
`segmentDirections E` of unit-segment directions is nonempty,
`dimH (segmentDirections E) + 1 ≤ dimH E`.

This is open. Keleti and Máthé's General Kakeya conjecture (Conjecture 1.3) is this inequality
for line segments of any length; they proved it equivalent to the Kakeya conjecture
(Theorem 1.4), which they reported in 2023 as true for `n = 2` (Davies) and open for `n ≥ 3`.
Guth, Wang and Zahl have since published a proof of the Kakeya set conjecture in `ℝ³`. OpenAI's
manuscript "Local smoothing for the Euclidean wave equation" (25 October 2026, released in the
openai/math repository, not peer reviewed) claims that every subset of `ℝⁿ` containing a unit
line segment in each direction has Hausdorff dimension `n` (Corollary 9.1).

Source: Oberwolfach Report 25/2023, p. 1421 (General Kakeya Conjecture),
https://doi.org/10.4171/OWR/2023/25; T. Keleti and A. Máthé, Equivalences between different
forms of the Kakeya conjecture and duality of Hausdorff and packing dimensions for additive
complements, Israel J. Math., accepted 25 March 2025, in press, https://wrap.warwick.ac.uk/196450/
(arXiv:2203.15731v3, §1: Conjecture 1.3 and Theorem 1.4); R. O. Davies, Some remarks on the
Kakeya problem, Proc. Cambridge Philos. Soc. 69 (1971), 417–421,
https://doi.org/10.1017/S0305004100046867;
L. Guth, H. Wang and J. Zahl, 'A streamlined proof of the Kakeya set conjecture in ℝ³',
Mathematika 73(1) (2027), e70138, Remark 1.2 (from Theorem 1.1), https://doi.org/10.1112/mtk.70138
(arXiv:2601.14411); OpenAI, Local smoothing for the Euclidean wave equation (manuscript,
25 October 2026), Corollary 9.1.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Geometry.KakeyaDirectionDimensionWanted
