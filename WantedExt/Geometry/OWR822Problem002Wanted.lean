/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# LP bounds and universal optimality of the hexagonal lattice (Cohn–Kumar; OWR 17/2005)

H. Cohn (joint work with A. Kumar), *Universally optimal configurations of points on spheres*,
Oberwolfach Report 17/2005 (Discrete Geometry), pp. 939–942: "One can set up analogous linear
programming bounds for potential energy minimization in Euclidean space (along the lines of [CE]).
We conjecture that they prove universal optimality for the hexagonal lattice in `ℝ²`, the `E₈` root
lattice in `ℝ⁸`, and the Leech lattice in `ℝ²⁴`."

The `E₈` and Leech cases were proved by Cohn, Kumar, Miller, Radchenko and Viazovska (Ann. of Math.
196 (2022)); this file states the hexagonal case. By the Cohn–Kumar linear programming bound,
an admissible `f : ℝ² → ℝ` with `f(x) ≤ e^{-α|x|²}` for `x ≠ 0` and `f̂ ≥ 0` gives `ρ f̂(0) - f(0)`
as a lower bound for the Gaussian energy per point of every periodic configuration of density `ρ`;
the bound proves optimality of the hexagonal lattice for the Gaussian `e^{-α r²}` exactly when some
such `f` attains the lattice's energy. Universal optimality is optimality for every Gaussian
(Bernstein's theorem).

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OWR-822-002`), CC BY 4.0.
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

/-- Cohn and Kumar's conjecture (OWR 17/2005), hexagonal case, as a statement: for every `α > 0`
there is a sharp linear programming auxiliary function for the Gaussian `e^{-α r²}` at the hexagonal
lattice (`IsSharpAuxiliary α f`). -/
def conjecture : Prop :=
  ∀ α : ℝ, 0 < α → ∃ f : Plane → ℝ, IsSharpAuxiliary α f

end

/--
`conjecture` in full, as a statement: for every `α > 0` there is `f : ℝ² → ℝ` with
`IsSharpAuxiliary α f`: `f` is continuous, `|f x|` and `‖f̂ x‖` are at most
`C (1 + ‖x‖) ^ (-(2 + δ))` for some `C` and `δ > 0`, `f x ≤ exp (-α ‖x‖²)` for `x ≠ 0`, `f̂` is real
and nonnegative, and `hexDensity * Re f̂(0) - f(0) = hexEnergy α`, where
`f̂(y) = ∫ f(x) e^{-2πi⟨x, y⟩} dx`, `hexDensity = 2 / √3` and
`hexEnergy α = ∑_{v ≠ 0} exp (-α ‖v‖²)` over the hexagonal lattice with minimal distance `1`.

Cohn, reporting joint work with Kumar in Oberwolfach Report 17/2005, wrote of these linear
programming bounds: "We conjecture that they prove universal optimality for the hexagonal lattice in
ℝ², …". Cohn and Kumar (2007, §9; read in arXiv:math/0607446v1) state as Conjecture 9.4: "Let n ∈
{2, 8, 24}, and let f : (0, ∞) → ℝ be completely monotonic and satisfy f(x) = O(|x|^{−n/2−ε}) as |x|
→ ∞ for some ε > 0. Then there exists a function h that satisfies the hypotheses of Proposition 9.3
and proves that Λ_n has the least f-potential energy of any periodic configuration in ℝⁿ with its
density", where Λ₂ is the hexagonal lattice. Cohn, Kumar, Miller, Radchenko and Viazovska (2022,
§1.2; arXiv:1902.05438v3, p. 7) write: "Despite the lack of proof, the A₂ root lattice (i.e., the
hexagonal lattice) is almost certainly universally optimal in ℝ². It is known to be universally
optimal among lattices [36], and proving its universal optimality in full generality is an important
open problem." There [36] is Montgomery (1988). In §1.3 (arXiv:1902.05438v3, p. 9) they write: "To
prove Theorem 1.4, we prove Conjecture 9.4 in [14] for eight and twenty-four dimensions. (The case
of two dimensions remains open.)" There [14] is Cohn and Kumar (2007). OpenAI's preprint "Universal
optimality of the triangular lattice" (OpenAI Math Release, 23 September 2026; unrefereed),
https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Universal-optimality-of-the-triangular-lattice-September-23-2026/paper.pdf,
states in §1 (p. 2): "The construction also supplies sharp auxiliary functions for every Gaussian.",
and adds of the per-potential form of Cohn and Kumar's conjecture: "That stronger per-potential
quantifier is not claimed here." OpenAI's preprint "An atomic certificate for triangular-lattice
universal optimality" (OpenAI Math Release, 26 September 2026; unrefereed) claims universal
optimality of the triangular lattice; its abstract states that "The proof constructs sharp Gaussian
Fourier minorants using an atomic interpolation certificate."

Source: H. Cohn, Universally optimal configurations of points on spheres (joint work with A. Kumar),
in Discrete Geometry, Oberwolfach Rep. 2(2) (2005), report 17/2005, 939–942,
https://doi.org/10.4171/OWR/2005/17; H. Cohn and A. Kumar, Universally optimal distribution of
points on spheres, J. Amer. Math. Soc. 20(1) (2007), 99–148, §9, Conjecture 9.4 (quoted from
arXiv:math/0607446v1), https://doi.org/10.1090/S0894-0347-06-00546-7; H. Cohn, A. Kumar, S. D.
Miller, D. Radchenko and M. Viazovska, Universal optimality of the E₈ and Leech lattices and
interpolation formulas, Ann. of Math. (2) 196(3) (2022), 983–1082, §§1.2–1.3,
https://doi.org/10.4007/annals.2022.196.3.3; H. L. Montgomery, Minimal theta functions, Glasgow
Math. J. 30(1) (1988), 75–85, https://doi.org/10.1017/S0017089500007047.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Geometry.OWR822Problem002Wanted
