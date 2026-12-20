/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace WantedExt.Geometry.SquaredRadiusVariationWanted

open MeasureTheory

def liftCenter {n : ℕ} (c : Fin n → ℝ) : Fin (n + 2) → ℝ :=
  Fin.addCases c (fun _ => 0)

noncomputable def varyingBall {k : ℕ} (c : Fin k → ℝ) (r s : ℝ) : Set (Fin k → ℝ) :=
  (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) ⁻¹'
    Metric.closedBall (WithLp.toLp 2 c) (Real.sqrt (r ^ 2 + s))

noncomputable def unionVolume {k m : ℕ} (c : Fin m → (Fin k → ℝ))
    (r : Fin m → ℝ) (s : ℝ) : ℝ :=
  (volume (⋃ i, varyingBall (c i) (r i) s)).toReal

noncomputable def intersectionVolume {k m : ℕ} (c : Fin m → (Fin k → ℝ))
    (r : Fin m → ℝ) (s : ℝ) : ℝ :=
  (volume (⋂ i, varyingBall (c i) (r i) s)).toReal

/-- **Squared-radius variation for centers in a flat subspace.** Let `n ≥ 1` and let
`m > 0` label a finite nonempty family of centers `c i ∈ ℝⁿ` with positive initial
radii `r i`. Embed each center into `ℝⁿ⁺²` by appending two zero coordinates, and set
`r i(s) = sqrt ((r i)² + s)`. For `k = n` and `k = n + 2`, let `U_k(c; s)` and
`I_k(c; s)` be the coordinate Lebesgue volumes of the union and common intersection
of the closed Euclidean `k`-balls with these centers and radii, regarded as real
numbers via `ENNReal.toReal`. For every `s > 0`, both derivatives exist and satisfy
`U'_{n+2}(c; s) = π U_n(c; s)` and `I'_{n+2}(c; s) = π I_n(c; s)`.
The parameter is a common increment of squared radii. The common intersection
may be empty.

Source: K. Bezdek and R. Connelly, *Pushing disks apart—the Kneser–Poulsen conjecture
in the plane*, J. reine angew. Math. 553 (2002), 221–236,
https://doi.org/10.1515/crll.2002.101, §4, Lemma 3; §6, equation (4); and §7,
Lemma 7, pp. 230–231. -/
theorem_wanted squaredRadiusVariation (n m : ℕ) (hn : 1 ≤ n) (hm : 0 < m)
    (c : Fin m → (Fin n → ℝ)) (r : Fin m → ℝ) (hr : ∀ i, 0 < r i)
    (s : ℝ) (hs : 0 < s) :
    HasDerivAt (unionVolume (fun i => liftCenter (c i)) r)
      (Real.pi * unionVolume c r s) s ∧
    HasDerivAt (intersectionVolume (fun i => liftCenter (c i)) r)
      (Real.pi * intersectionVolume c r s) s

end WantedExt.Geometry.SquaredRadiusVariationWanted
