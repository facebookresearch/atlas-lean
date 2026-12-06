/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set

namespace OpenProblem32

/-- A set in Euclidean `n`-space is Kakeya when it contains a closed unit line
segment parallel to every direction. -/
def IsKakeya (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
    ∃ x : EuclideanSpace ℝ (Fin n), segment ℝ x (x + v) ⊆ K

/-- The statement that, for every `n`, every Kakeya set in Euclidean `n`-space (`IsKakeya`, with
no compactness or measurability assumption) has Hausdorff dimension `n`.

This is open. Keleti and Máthé proved this form of the Kakeya conjecture equivalent to its form
for compact sets, which they reported in 2023 as true for `n = 2` (Davies) and open for `n ≥ 3`.
Guth, Wang and Zahl have since published a proof of the Kakeya set conjecture in `ℝ³`. OpenAI's
manuscript "Local smoothing for the Euclidean wave equation" (25 October 2026, released in the
openai/math repository, not peer reviewed) claims this statement (Corollary 9.1).

Source: T. Keleti and A. Máthé, Equivalences between different forms of the Kakeya conjecture
and duality of Hausdorff and packing dimensions for additive complements, Israel J. Math.,
accepted 25 March 2025, in press, https://wrap.warwick.ac.uk/196450/ (arXiv:2203.15731v3,
abstract and §1); R. O. Davies, Some remarks on the Kakeya problem, Proc. Cambridge Philos.
Soc. 69 (1971), 417–421, https://doi.org/10.1017/S0305004100046867;
L. Guth, H. Wang and J. Zahl, 'A streamlined proof of the Kakeya set conjecture in ℝ³',
Mathematika 73(1) (2027), e70138, Remark 1.2 (from Theorem 1.1), https://doi.org/10.1112/mtk.70138
(arXiv:2601.14411); OpenAI, Local smoothing for the Euclidean wave equation (manuscript,
25 October 2026), Corollary 9.1. -/
def statement : Prop :=
  ∀ n : ℕ, ∀ K : Set (EuclideanSpace ℝ (Fin n)),
      IsKakeya n K → dimH K = (n : ENNReal)

end OpenProblem32
