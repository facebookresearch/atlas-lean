/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public section

namespace WantedExt.Geometry.UpperDensityWanted

/-- **Upper density of a measurable planar set.** Let $A \subseteq \mathbb{R}^2$ be Lebesgue
measurable (null measurable for area $\lambda$, hence possibly non-Borel) and let $x$ be a
fixed point of the plane. The upper density of $A$ is
$\overline{\delta}(A) = \limsup_{R \to \infty}
\lambda(A \cap B(x, R)) / \lambda(B(x, R))$, where $B(x, R)$ is the Euclidean disk of radius
$R$ about $x$ and $\lambda$ is area. The value is the same for every choice of centre:
for every point $y$ of the plane it also equals
$\limsup_{R \to \infty} \lambda(A \cap B(y, R)) / \lambda(B(y, R))$.

Source: G. Ambrus, A. Csiszárik, M. Matolcsi, D. Varga and P. Zsámboki, *The density of planar
sets avoiding unit distances*, §1, p. 2, definition preceding (1), specialized to the plane;
*Math. Program.* 207 (2024), 303–327, https://doi.org/10.1007/s10107-023-02012-9,
https://arxiv.org/pdf/2207.14179v3#page=2. -/
public def_wanted upperDensity (A : Set (EuclideanSpace ℝ (Fin 2)))
    (hA : MeasureTheory.NullMeasurableSet A MeasureTheory.volume)
    (x : EuclideanSpace ℝ (Fin 2)) :
    {r : ENNReal //
      r = Filter.limsup
        (fun R : ℝ => MeasureTheory.volume (A ∩ Metric.ball x R) /
          MeasureTheory.volume (Metric.ball x R)) Filter.atTop ∧
      ∀ y : EuclideanSpace ℝ (Fin 2),
        r = Filter.limsup
          (fun R : ℝ => MeasureTheory.volume (A ∩ Metric.ball y R) /
            MeasureTheory.volume (Metric.ball y R)) Filter.atTop}

end WantedExt.Geometry.UpperDensityWanted
