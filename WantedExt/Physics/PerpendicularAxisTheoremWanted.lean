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
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Perpendicular-axis theorem for a plane lamina -/

namespace WantedExt.Physics

open MeasureTheory

/-- Let `μ` be a finite positive Borel measure on Euclidean three-space with finite second
moment, expressed by integrability of `r ↦ ‖r‖ ^ 2`. Coordinates `0`, `1`, and `2` are `x`, `y`,
and `z`. Define `Iₓ = ∫ (y² + z²) dμ`, `Iᵧ = ∫ (x² + z²) dμ`, and `I_z = ∫ (x² + y²) dμ`.
Then `Iₓ + Iᵧ - I_z = 2 * ∫ z² dμ ≥ 0`, and `I_z = Iₓ + Iᵧ` if and only if `μ` is concentrated
on the plane `z = 0`, meaning `μ {r | r 2 ≠ 0} = 0`. In particular, a plane lamina satisfies
the perpendicular-axis theorem.

The following references provide the planar implication. They do not prove the general
finite-measure residual identity or its converse stated here.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume I,
New Millennium Edition (Basic Books, 2010), Section 19-3,
https://www.feynmanlectures.caltech.edu/I_19.html; D. Tong, *Dynamics and Relativity*,
University of Cambridge, Section 5.4.2 ("A Disc"),
https://davidtong.org/pdfs/teaching/dynamics-and-relativity/dynrel.pdf. -/
public theorem_wanted perpendicularAxis_momentsOfInertia
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) [IsFiniteMeasure μ]
    (hsecond : Integrable (fun r : EuclideanSpace ℝ (Fin 3) => ‖r‖ ^ 2) μ) :
    let Iₓ : ℝ := ∫ r, (r 1) ^ 2 + (r 2) ^ 2 ∂μ
    let Iᵧ : ℝ := ∫ r, (r 0) ^ 2 + (r 2) ^ 2 ∂μ
    let I_z : ℝ := ∫ r, (r 0) ^ 2 + (r 1) ^ 2 ∂μ
    Iₓ + Iᵧ - I_z = 2 * ∫ r, (r 2) ^ 2 ∂μ ∧
    0 ≤ Iₓ + Iᵧ - I_z ∧
    (I_z = Iₓ + Iᵧ ↔ μ {r | r 2 ≠ 0} = 0)

end WantedExt.Physics
