/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Source record `OWR-822-002`
# LP bounds and universal optimality of the hexagonal lattice (Cohn–Kumar; OWR 17/2005)

H. Cohn (joint work with A. Kumar), *Universally optimal configurations of points on spheres*,
Oberwolfach Report 17/2005 (Discrete Geometry), pp. 939–942: "One can set up analogous linear
programming bounds for potential energy minimization in Euclidean space (along the lines of [CE]).
We conjecture that they prove universal optimality for the hexagonal lattice in `ℝ²`, the `E₈` root
lattice in `ℝ⁸`, and the Leech lattice in `ℝ²⁴`."

The `E₈` and Leech cases were proved by Cohn, Kumar, Miller, Radchenko and Viazovska (Ann. of Math.
196 (2022)); this file states the open hexagonal case. By the Cohn–Kumar linear programming bound,
an admissible `f : ℝ² → ℝ` with `f(x) ≤ e^{-α|x|²}` for `x ≠ 0` and `f̂ ≥ 0` gives `ρ f̂(0) - f(0)`
as a lower bound for the Gaussian energy per point of every periodic configuration of density `ρ`;
the bound proves optimality of the hexagonal lattice for the Gaussian `e^{-α r²}` exactly when some
such `f` attains the lattice's energy. Universal optimality is optimality for every Gaussian
(Bernstein's theorem).
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Geometry.OWR822Problem002Wanted

open FourierTransform

noncomputable section

/-- The plane `ℝ²` with the Euclidean norm. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The point `a (1, 0) + b (1/2, √3/2)` of the hexagonal lattice with minimal distance `1`. -/
def hexPoint (a b : ℤ) : Plane :=
  (a : ℝ) • !₂[1, 0] + (b : ℝ) • !₂[1 / 2, Real.sqrt 3 / 2]

/-- The number of points per unit area of the hexagonal lattice: `1 / (√3 / 2) = 2 / √3`. -/
def hexDensity : ℝ := 2 / Real.sqrt 3

/-- The Gaussian energy per point of the hexagonal lattice, `∑_{v ≠ 0} e^{-α |v|²}`. -/
def hexEnergy (α : ℝ) : ℝ :=
  ∑' ab : {ab : ℤ × ℤ // ab ≠ 0}, Real.exp (-α * ‖hexPoint ab.1.1 ab.1.2‖ ^ 2)

/-- Cohn–Elkies admissibility of `f : ℝ² → ℝ`: `f` is continuous and both `|f(x)|` and
`|f̂(x)|` are at most `C (1 + |x|)^{-2-δ}` for some `C` and `δ > 0`. -/
def IsAdmissible (f : Plane → ℝ) : Prop :=
  Continuous f ∧ ∃ C δ : ℝ, 0 < δ ∧ ∀ x : Plane,
    |f x| ≤ C * (1 + ‖x‖) ^ (-(2 + δ)) ∧
      ‖𝓕 (fun y => (f y : ℂ)) x‖ ≤ C * (1 + ‖x‖) ^ (-(2 + δ))

/-- `f` is a sharp linear programming auxiliary function for the Gaussian `e^{-α r²}` at the
hexagonal lattice: admissible, `f(x) ≤ e^{-α|x|²}` for `x ≠ 0`, `f̂` real and nonnegative
(`f̂(y) = ∫ f(x) e^{-2πi⟨x, y⟩} dx`), and `ρ f̂(0) - f(0)` equals the lattice energy per point. -/
def IsSharpAuxiliary (α : ℝ) (f : Plane → ℝ) : Prop :=
  IsAdmissible f ∧ (∀ x : Plane, x ≠ 0 → f x ≤ Real.exp (-α * ‖x‖ ^ 2)) ∧
    (∀ y : Plane, (𝓕 (fun x => (f x : ℂ)) y).im = 0 ∧ 0 ≤ (𝓕 (fun x => (f x : ℂ)) y).re) ∧
    hexDensity * (𝓕 (fun x => (f x : ℂ)) 0).re - f 0 = hexEnergy α

/-- Cohn–Kumar (OWR 17/2005), hexagonal case: the Euclidean linear programming bounds prove
universal optimality of the hexagonal lattice, i.e. for every `α > 0` there is a sharp
auxiliary function for the Gaussian `e^{-α r²}`. -/
def conjecture : Prop :=
  ∀ α : ℝ, 0 < α → ∃ f : Plane → ℝ, IsSharpAuxiliary α f

end

-- Carried source audit `OWR-822-002` (see the Moved/ record).

/--
Claimed to hold (unrefereed): Lean certificate implies the sharp LP auxiliary functions for every Gaussian by
standard Poisson summation and scaling. This records external mathematics; no external Lean
proof was replayed or imported by this migration. Source: OpenAI, An atomic certificate for
triangular-lattice universal optimality (preprint, Sep 26 2026; family 090),
https://raw.githubusercontent.com/openai/math/main/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf;
Published Lean statement and solution interface for OWR822Problem002,
https://raw.githubusercontent.com/openai/math/main/lean/ComparatorChallenges/AtomicGaussian.lean;
J. Reilly, Comparator and nanoda replay of the openai/math Lean corpus (Zenodo, Oct 2026),
https://zenodo.org/records/23505836; Post-Cutoff family tracker (read 31 Oct 2026),
https://postcutoff.com/science/openai-math/. Moved from
`OpenConjectures/Geometry/OWR822Problem002`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Geometry.OWR822Problem002Wanted
