/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Bound states of the finite square well -/

open Set Filter Topology MeasureTheory

namespace WantedExt.Physics

/-- The finite square well of depth $V_0$ and half-width $a$: $V(x) = -V_0$ for $|x| < a$, and
$V(x) = 0$ otherwise, including at the interfaces. -/
@[expose] public noncomputable def finiteSquareWellPotential (a V₀ x : ℝ) : ℝ :=
  if |x| < a then -V₀ else 0

/-- Square-integrable Schrödinger solutions, including zero, with matching first derivatives; the
equation holds at every $x \neq \pm a$. -/
@[expose] public def IsFiniteSquareWellSolution (m ħ a V₀ E : ℝ) (ψ : ℝ → ℂ) : Prop :=
  MemLp ψ 2 volume ∧ ContDiff ℝ 1 ψ ∧
    ∀ x : ℝ, x ≠ -a → x ≠ a →
      DifferentiableAt ℝ (deriv ψ) x ∧
        (-(ħ ^ 2 / (2 * m)) : ℂ) * deriv (deriv ψ) x +
          (finiteSquareWellPotential a V₀ x : ℂ) * ψ x = (E : ℂ) * ψ x

/-- A bound state is a nonzero square-integrable Schrödinger solution. -/
@[expose] public def IsFiniteSquareWellBoundState (m ħ a V₀ E : ℝ) (ψ : ℝ → ℂ) : Prop :=
  ψ ≠ 0 ∧ IsFiniteSquareWellSolution m ħ a V₀ E ψ

/-- The set of bound-state energies. -/
@[expose] public def finiteSquareWellEnergies (m ħ a V₀ : ℝ) : Set ℝ :=
  {E | ∃ ψ : ℝ → ℂ, IsFiniteSquareWellBoundState m ħ a V₀ E ψ}

/-- The dimensionless well depth $z_0 = a \sqrt{2 m V_0} / \hbar$. -/
@[expose] public noncomputable def finiteSquareWellDepthPhase (m ħ a V₀ : ℝ) : ℝ :=
  a * Real.sqrt (2 * m * V₀) / ħ

/-- The dimensionless interior wave number $z(E) = a \sqrt{2 m (E + V_0)} / \hbar$. -/
@[expose] public noncomputable def finiteSquareWellPhase (m ħ a V₀ E : ℝ) : ℝ :=
  a * Real.sqrt (2 * m * (E + V₀)) / ħ

/-- For positive mass `m`, reduced Planck constant `ħ`, half-width `a`, and depth `V₀`, the
finite square well has finitely many bound-state energies in `(-V₀, 0)`. At each energy its
square-integrable solutions form the complex scalar multiples of a nonzero real, even or odd
function. The even and odd energies satisfy the respective trigonometric matching conditions,
with their poles excluded. There are `⌈2 z₀ / π⌉` energies, in successive open intervals of width
`π / 2` in `z`, with alternating parity starting even. The ground state is even, and a second
state exists exactly when `z₀ > π / 2`.

The bound-state predicate requires global continuous differentiability and differentiability of
the first derivative away from both interfaces; the Schrödinger equation is imposed only there.
For each fixed level, with `m`, `ħ`, and `a` fixed and depth tending to infinity, a depth-dependent
selection of that level has `z` tending to its upper interval endpoint and its energy above the
well bottom tending to the corresponding infinite-well energy. Level indices are zero-based.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III,
New Millennium Edition, Sections 16-5–16-6,
https://www.feynmanlectures.caltech.edu/III_16.html#Ch16-S6;
D. Tong, *Lectures on Quantum Mechanics*, Section 2.3.1, Eqs. (2.32)–(2.38),
https://davidtong.org/teaching/quantum-mechanics/. -/
public theorem_wanted finite_square_well_bound_states {m ħ a V₀ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (ha : 0 < a) (hV₀ : 0 < V₀) :
    let S := finiteSquareWellEnergies m ħ a V₀
    let z₀ := finiteSquareWellDepthPhase m ħ a V₀
    let z := finiteSquareWellPhase m ħ a V₀
    let N := Nat.ceil (2 * z₀ / Real.pi)
    (∀ E ∈ S, E ∈ Ioo (-V₀) 0 ∧ z E ∈ Ioo 0 z₀) ∧
    (∀ E ∈ S, ∃ φ : ℝ → ℝ,
      IsFiniteSquareWellBoundState m ħ a V₀ E (fun x => (φ x : ℂ)) ∧
      (Function.Even φ ∨ Function.Odd φ) ∧
      ∀ ψ : ℝ → ℂ, IsFiniteSquareWellSolution m ħ a V₀ E ψ ↔
        ∃ c : ℂ, ψ = c • (fun x => (φ x : ℂ))) ∧
    (∀ E ∈ Ioo (-V₀) 0,
      ((∃ ψ : ℝ → ℂ, IsFiniteSquareWellBoundState m ħ a V₀ E ψ ∧ Function.Even ψ) ↔
        Real.cos (z E) ≠ 0 ∧ z E * Real.tan (z E) = Real.sqrt (z₀ ^ 2 - z E ^ 2)) ∧
      ((∃ ψ : ℝ → ℂ, IsFiniteSquareWellBoundState m ħ a V₀ E ψ ∧ Function.Odd ψ) ↔
        Real.sin (z E) ≠ 0 ∧ -(z E) * Real.cot (z E) = Real.sqrt (z₀ ^ 2 - z E ^ 2))) ∧
    (S.Finite ∧ S.ncard = N ∧ 1 ≤ N) ∧
    (∃ energies : Fin N → ℝ, StrictMono energies ∧ range energies = S ∧
      ∀ i : Fin N,
        z (energies i) ∈ Ioo ((i.val : ℝ) * Real.pi / 2)
          (((i.val : ℝ) + 1) * Real.pi / 2) ∧
        (i.val % 2 = 0 → ∃ ψ : ℝ → ℂ,
          IsFiniteSquareWellBoundState m ħ a V₀ (energies i) ψ ∧ Function.Even ψ) ∧
        (i.val % 2 = 1 → ∃ ψ : ℝ → ℂ,
          IsFiniteSquareWellBoundState m ħ a V₀ (energies i) ψ ∧ Function.Odd ψ)) ∧
    (∃ E ∈ S, (∀ E' ∈ S, E ≤ E') ∧ ∃ ψ : ℝ → ℂ,
      IsFiniteSquareWellBoundState m ħ a V₀ E ψ ∧ Function.Even ψ) ∧
    ((∃ E₁ ∈ S, ∃ E₂ ∈ S, E₁ < E₂) ↔ Real.pi / 2 < z₀) ∧
    (∀ E ∈ S, E + V₀ = ħ ^ 2 * z E ^ 2 / (2 * m * a ^ 2)) ∧
    (∀ i : ℕ, ∃ energy : ℝ → ℝ,
      (∀ depth : ℝ, 0 < depth →
        i < Nat.ceil (2 * finiteSquareWellDepthPhase m ħ a depth / Real.pi) →
        energy depth ∈ finiteSquareWellEnergies m ħ a depth ∧
        finiteSquareWellPhase m ħ a depth (energy depth) ∈
          Ioo ((i : ℝ) * Real.pi / 2) (((i : ℝ) + 1) * Real.pi / 2) ∧
        energy depth + depth =
          ħ ^ 2 * finiteSquareWellPhase m ħ a depth (energy depth) ^ 2 / (2 * m * a ^ 2)) ∧
      Tendsto (fun depth => finiteSquareWellPhase m ħ a depth (energy depth)) atTop
        (𝓝 (((i : ℝ) + 1) * Real.pi / 2)) ∧
      Tendsto (fun depth => energy depth + depth) atTop
        (𝓝 (ħ ^ 2 * (((i : ℝ) + 1) * Real.pi / 2) ^ 2 / (2 * m * a ^ 2))))

end WantedExt.Physics
