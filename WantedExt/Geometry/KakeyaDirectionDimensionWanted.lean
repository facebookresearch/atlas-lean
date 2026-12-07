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
Claimed to hold (unrefereed): Reported by the all-dimensional Kakeya theorem and Keleti–Máthé Theorem 1.4,
including arbitrary nonempty direction sets. The zero- and one-dimensional cases are elementary.
The exact registered inequality is externally established; its proof remains wanted in this
repository. This records external mathematics; no external Lean proof was replayed or imported
by this migration. Source: T. Keleti, A. Mathe, Equivalences between different forms of the
Kakeya conjecture and duality of Hausdorff and packing dimensions for additive complements,
arXiv:2203.15731 (v3); Conjecture 1.3, Theorem 1.4 and the Besicovitch-set definition in Section
1.1, read from the PDF, https://arxiv.org/abs/2203.15731v3; WRAP record: Israel Journal of
Mathematics, accepted 25 March 2025, peer reviewed, in press,
https://wrap.warwick.ac.uk/196450/; Entry SourceAudit primary excerpt (Oberwolfach Report
25/2023, p. 1421): 'the following form ... is also equivalent to the Kakeya conjecture: General
Kakeya Conjecture ...', https://doi.org/10.4171/owr/2023/25; OpenAI Comparator statement
`kakeya` (all n >= 2, arbitrary sets),
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Independent replay of the LocalSmoothing configuration at openai/math 7ef5c0cc5: nanoda
(independent kernel) pass in 460 s; Comparator with nanoda accepted,
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Geometry/KakeyaDirectionDimension`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Geometry.KakeyaDirectionDimensionWanted
