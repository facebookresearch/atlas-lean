/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Basic
public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import Domains.Biology.CancerGenomics.CahnHilliardDarcySolute

/-!
# Spherical mean on Euclidean space

For $n \ge 2$, the spherical mean averages a scalar function over spheres about a centre,
normalized by surface measure of the unit sphere.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.SphericalMeanWanted

open MeasureTheory
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.CahnHilliardDarcySolute (surfaceMeasure)

/-- **Spherical mean.** For $n \ge 2$, scalar $h : \mathbb{R}^n \to \mathbb{R}$,
centre $x \in \mathbb{R}^n$ and signed radius $r \in \mathbb{R}$, the spherical mean is
$M_r h(x) = \frac{1}{\sigma(S^{n-1})} \int_{S^{n-1}} h(x + r\omega)\,d\sigma(\omega)$
whenever the integrand is integrable, where $\sigma$ is surface measure on the unit sphere
$S^{n-1} \subset \mathbb{R}^n$ and $S^{n-1}$ is
`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`.

Here $\sigma$ is `surfaceMeasure` of the unit ball, i.e. the normalized $(n-1)$-dimensional
Hausdorff measure restricted to the frontier; the normalization uses $(\sigma(S^{n-1})).toReal$,
which is $0$ when $\sigma(S^{n-1})$ is $0$ or infinite. For $n \ge 2$ the source gives finite
positive mass, so the factor is $1/\sigma(S^{n-1})$ with total weight one. Scalar is taken as
real, following the real PDE setting.

Sources: B. K. Driver, [_Analysis Tools with Applications_, Part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=199),
UCSD lecture notes, June 9, 2003, §47.2, first display, p. 977 (signed parameter), and §47.4,
Theorem 47.6, p. 981 (arbitrary dimension and centre); B. K. Driver,
[_Analysis Tools with Applications_, Part 1](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=231),
§9.4, Definition 9.34, p. 217 (surface measure). -/
public def_wanted sphericalMean (n : ℕ) (hn : 2 ≤ n) :
    { M : (E n → ℝ) → ℝ → E n → ℝ //
      ∀ h r x,
        IntegrableOn (fun ω => h (x + r • ω))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
          (surfaceMeasure (Metric.ball (0 : E n) 1)) →
        M h r x = (1 / (surfaceMeasure (Metric.ball (0 : E n) 1)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) *
          ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            h (x + r • ω) ∂(surfaceMeasure (Metric.ball (0 : E n) 1)) }

end MathlibExt.Analysis.SphericalMeanWanted
