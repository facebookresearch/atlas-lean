/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Measurable chromatic number of the plane
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.NullMeasurable

@[expose] public section

namespace WantedExt.Geometry.MeasurableChromaticNumberPlaneWanted

open MeasureTheory

/-- **Measurable proper coloring of the plane.** For a natural number $k$, a coloring
$c : \mathbb{R}^2 \to \{0, \ldots, k-1\}$ is a measurable proper coloring if $c(u) \ne c(v)$
for every pair of points $u, v$ at Euclidean distance one, and each color class
$c^{-1}(\{i\})$ is Lebesgue measurable.

Source: G. Ambrus, A. Csiszárik, M. Matolcsi, D. Varga and P. Zsámboki, *The density of
planar sets avoiding unit distances*, §1, pp. 1–2, definition of the measurable chromatic
number, https://arxiv.org/pdf/2207.14179v3#page=1; published in *Math. Program.* 207 (2024),
303–327, https://doi.org/10.1007/s10107-023-02012-9. -/
def IsMeasurableProperColoring (k : ℕ) (c : EuclideanSpace ℝ (Fin 2) → Fin k) : Prop :=
  (∀ u v : EuclideanSpace ℝ (Fin 2), dist u v = 1 → c u ≠ c v) ∧
    ∀ i : Fin k, NullMeasurableSet (c ⁻¹' {i}) volume

/-- **Measurable chromatic number of the plane.** The measurable chromatic number
$\chi_m(\mathbb{R}^2)$ is the least positive integer $k$ for which there is a measurable
proper coloring of the plane with $k$ colors: $k$ is positive, there exists a coloring
$c : \mathbb{R}^2 \to \{0, \ldots, k-1\}$ with $c(u) \ne c(v)$ for every pair of points $u, v$
at Euclidean distance one and with every color class $c^{-1}(\{i\})$ Lebesgue measurable,
and no smaller positive integer admits such a coloring.

Source: G. Ambrus, A. Csiszárik, M. Matolcsi, D. Varga and P. Zsámboki, *The density of
planar sets avoiding unit distances*, §1, pp. 1–2, definition of the measurable chromatic
number, https://arxiv.org/pdf/2207.14179v3#page=1; published in *Math. Program.* 207 (2024),
303–327, https://doi.org/10.1007/s10107-023-02012-9. -/
public def_wanted measurableChromaticNumberPlane :
    { k : ℕ // 0 < k ∧ (∃ c, IsMeasurableProperColoring k c) ∧
      ∀ j : ℕ, 0 < j → j < k → ¬ ∃ c, IsMeasurableProperColoring j c }

end WantedExt.Geometry.MeasurableChromaticNumberPlaneWanted
