/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Bayesian.Basic
public import CSLibExt.MachineLearning.Generative.BayesClassifier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.MinMax
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.UnitInterval

@[expose] public section

namespace Cslib.MachineLearning.OneNearestNeighbor

open MeasureTheory
open scoped ENNReal NNReal

/-- The unit cube with the inherited Euclidean metric and Borel sigma-algebra. -/
abbrev Cube (d : ℕ) :=
  {x : EuclideanSpace ℝ (Fin d) // ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- The first distance minimizer in the increasing enumeration of sample indices. -/
noncomputable def nearestIndex {d m : ℕ} [NeZero m]
    (points : Fin m → Cube d) (x : Cube d) : Fin m :=
  ((List.finRange m).argmin (fun i => dist x (points i))).getD 0

noncomputable def classify {d m : ℕ} [NeZero m]
    (S : Fin m → Cube d × Bool) (x : Cube d) : Bool :=
  (S (nearestIndex (fun i => (S i).1) x)).2

noncomputable def bayesClassifier {d : ℕ} (η : Cube d → unitInterval)
    (x : Cube d) : Bool :=
  if 1 / 2 < (η x : ℝ) then true else false

noncomputable def risk {d : ℕ} (D : Measure (Cube d × Bool))
    (h : Cube d → Bool) : ℝ :=
  (∫⁻ z, BayesClassifier.zeroOneLoss z.2 (h z.1) ∂D).toReal

/-- **Finite-sample bound for the 1-nearest-neighbor rule.** Let `d, m ≥ 1`, let `D` be
a probability distribution on the Euclidean Borel cube `[0, 1]^d` with binary labels,
and let `η : Cube d → [0, 1]` be a `c`-Lipschitz version of the conditional probability
of label one, for `c > 0`. The posterior-version condition is its integral identity on
every measurable feature set; Lipschitz continuity supplies measurability. Labels zero
and one are represented by `false` and `true`.

For `m` independent draws from `D`, the expected misclassification probability of the
1-nearest-neighbor classifier is at most twice that of the Bayes threshold classifier,
plus `4 c √d m^(-1/(d+1))`. The selected index depends only on sample features and is
the least distance-minimizing index. The risk integrates an independent test draw
from `D`. The Bayes threshold predicts zero when `η = 1/2` and uses the existing
`BayesClassifier.zeroOneLoss`.

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory
to Algorithms*, Cambridge University Press, 2014, §§19.1–19.2, Lemmas 19.1 and 19.2
and Theorem 19.3, with the least-index distance-tie convention specified here.
https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf -/
theorem_wanted expected_error_le {d m : ℕ} (hd : 0 < d) [NeZero m]
    (D : Measure (Cube d × Bool)) [IsProbabilityMeasure D]
    (η : Cube d → unitInterval) (c : ℝ≥0) (hc : 0 < c)
    (hLip : LipschitzWith c η)
    (hη : ∀ A : Set (Cube d), MeasurableSet A →
      D (A ×ˢ {true}) = ∫⁻ x in A, ENNReal.ofReal (η x : ℝ) ∂D.fst) :
    (∫ S : Fin m → Cube d × Bool, risk D (classify S)
      ∂(Measure.pi fun _ : Fin m => D)) ≤
      2 * risk D (bayesClassifier η) +
        4 * (c : ℝ) * Real.sqrt d * (m : ℝ) ^ (-1 / ((d : ℝ) + 1))

end Cslib.MachineLearning.OneNearestNeighbor

end
