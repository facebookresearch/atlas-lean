/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.LiminfLimsup

/-!
# Density conjecture for planar sets avoiding a unit equilateral triangle

Records the conjecture that every Lebesgue-measurable (`NullMeasurableSet E volume`) planar set
avoiding three points at pairwise Euclidean distance $1$ has upper Banach density at most $1/2$
(optimization constant `100a`, $C_{100} = 1/2$).
-/

@[expose] public section

namespace MathlibExt.Geometry.UnitEquilateralTriangleDensityWanted

open MeasureTheory

/-- **Avoidance of unit equilateral triangles in $\mathbb{R}^2$.** A subset
$E \subseteq \mathbb{R}^2$ avoids unit equilateral triangles when no three points
$x, y, z \in E$ satisfy $\|x - y\| = \|y - z\| = \|z - x\| = 1$. -/
def AvoidsUnitEquilateralTriangle (E : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, ¬ (dist x y = 1 ∧ dist y z = 1 ∧ dist z x = 1)

/-- **Translated axis-aligned square $u + [0, L]^2$ in $\mathbb{R}^2$.** For
$u \in \mathbb{R}^2$ and $L \in \mathbb{R}$, `axisSquare u L` is the closed square
$\{p \in \mathbb{R}^2 : u_0 \le p_0 \le u_0 + L \land u_1 \le p_1 \le u_1 + L\}$. -/
def axisSquare (u : EuclideanSpace ℝ (Fin 2)) (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | u 0 ≤ p 0 ∧ p 0 ≤ u 0 + L ∧ u 1 ≤ p 1 ∧ p 1 ≤ u 1 + L}

/-- **Upper Banach density of a planar set.** For $E \subseteq \mathbb{R}^2$,
`upperBanachDensity E` is
$d^*(E) = \limsup_{L \to \infty} \sup_{u \in \mathbb{R}^2} \frac{|E \cap (u + [0, L]^2)|}{L^2}$
in $[0, \infty]$ (`ENNReal`), where $|\cdot|$ is two-dimensional Lebesgue measure (`volume`). -/
noncomputable def upperBanachDensity (E : Set (EuclideanSpace ℝ (Fin 2))) : ENNReal :=
  Filter.limsup
    (fun L : ℝ => ⨆ u : EuclideanSpace ℝ (Fin 2),
      volume (E ∩ axisSquare u L) / ENNReal.ofReal (L ^ 2))
    Filter.atTop

/-- **Planar unit-equilateral-triangle-avoiding density conjecture.** Every Lebesgue-measurable
subset $E \subseteq \mathbb{R}^2$ (`NullMeasurableSet E volume`) containing no three points
at pairwise Euclidean distance $1$ has upper Banach density at most $1/2$.

Alternating half-open horizontal strips of width $\sqrt{3}/2$ avoid unit equilateral triangles
and have density $1/2$ (Erdős, Graham, Montgomery, Rothschild, Spencer and Straus, 1973), so this
universal upper bound is equivalent to $C_{100} = 1/2$. As of 13 December 2026, *Optimization
Constants in Mathematics* (constant 100a, commit `e43a740f04d2439fee8818e1def909ad3f679ae9`)
records published upper bounds $2/3$ (elementary averaging) and $\approx 0.64355$ (Castro-Silva
et al., 2022), a 2026 workshop announcement and unrefereed preprint bound $9/16$ (Varga, 2026;
Czifra et al., arXiv:2611.23097, 2026, preprint), and December 2026 unrefereed computer-assisted
preprints down to $0.547646912173$, while $C_{100} = 1/2$ remains open; this `theorem_wanted`
target neither proves nor assumes it.

Source: P. Erdős, R. L. Graham, P. Montgomery, B. L. Rothschild, J. Spencer and E. G. Straus,
*Euclidean Ramsey theorems. I*, J. Combin. Theory Ser. A **14** (1973), 341–363; D. Castro-Silva,
F. M. de Oliveira Filho, L. Slot and F. Vallentin, *A recursive Lovász theta number for
simplex-avoiding sets*, Proc. Amer. Math. Soc. **150** (2022), 3307–3322,
https://doi.org/10.1090/proc/15940; D. Czifra, Á. Dúcz, P. Madarasi, D. Varga and P. Zsámboki,
*New bounds on simplex-avoiding sets in two dimensions*, arXiv:2611.23097 (2026, preprint);
D. Davis, P. Ivanisvili, T. Tao and contributors, *Optimization Constants in Mathematics* (2026),
constant 100a at commit `e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/100a.md. -/
public theorem_wanted unitEquilateralTriangleDensityConjecture
    (E : Set (EuclideanSpace ℝ (Fin 2))) (hE : NullMeasurableSet E volume)
    (hAvoid : AvoidsUnitEquilateralTriangle E) :
    upperBanachDensity E ≤ ENNReal.ofReal (1 / 2)

end MathlibExt.Geometry.UnitEquilateralTriangleDensityWanted
