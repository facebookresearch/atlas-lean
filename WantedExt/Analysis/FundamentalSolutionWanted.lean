/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.CahnHilliardDarcySolute
public import WantedExt.Geometry.UlamWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

namespace WantedExt.Analysis.FundamentalSolutionWanted
/-!
# Free-space fundamental solution of the negative Laplacian

We state the radial function `Φ` used as the free-space fundamental solution for `-Δ` on
`ℝⁿ` (`n ≥ 1`), following Hunter (§2.6) and Driver (Chapter 43).
-/

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

noncomputable def surfaceArea (n : ℕ) : ℝ :=
  (Domains.Biology.CancerGenomics.CahnHilliardDarcySolute.surfaceMeasure
    (Metric.ball (0 : E n) 1)).real (MathlibExt.Geometry.UlamWanted.Ulam.S n)

/-- **Free-space fundamental solution of the negative Laplacian.** Let $n \ge 1$ and write
$s_{n-1}$ for the surface area of the unit sphere in $\mathbb{R}^n$. The radial function $\Phi$,
defined for $z \ne 0$ by $\Phi(z) = -\frac{1}{2}|z|$ when $n = 1$,
$\Phi(z) = -\frac{1}{2\pi}\log|z|$ when $n = 2$, and
$\Phi(z) = |z|^{2-n}/((n-2)s_{n-1})$ when $n \ge 3$.

Sources: John K. Hunter, *Notes on Partial Differential Equations*
(https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), §2.6, equations (2.12)–(2.13);
Bruce K. Driver, *Analysis Tools with Applications*
(https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf),
Chapter 43, Notation 43.3, equations (43.4)–(43.5). -/
public def_wanted fundamentalSolution (n : ℕ) (hn : 1 ≤ n) :
  { Φ : { z : E n // z ≠ 0 } → ℝ //
    ∀ z,
      Φ z =
        if n = 1 then -‖z.val‖ / 2
        else if n = 2 then -Real.log ‖z.val‖ / (2 * Real.pi)
        else ‖z.val‖ ^ ((2 : ℤ) - (n : ℤ)) / (((n - 2 : ℕ) : ℝ) * surfaceArea n) }

end WantedExt.Analysis.FundamentalSolutionWanted
