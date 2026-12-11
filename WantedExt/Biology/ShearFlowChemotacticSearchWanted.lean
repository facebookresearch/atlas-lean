/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PatternFormation.ShearFlowChemotacticSearch
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Large-shear limits for search on the square torus

The norms below are suprema over periodic lifts. The first entrance times use the actual paths,
not free parameters representing their expectations. Diffusivity `ν` corresponds to noise
`√(2ν)` in both dimensions, i.e. to the generator in (5.2) and (7.3).
-/

@[expose] public section

namespace ShearFlowSearch

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

/-- The supremum of the absolute value of a scalar field over its lift; this agrees with the
sup norm for a continuous periodic field, since its range is bounded.
Sources: Gong, He and Kiselev, *Random search in fluid flow aided by chemotaxis*,
arXiv:2107.02913v2, (4.10). -/
def fieldSup (f : ℝ × ℝ → ℝ) : ℝ := ⨆ z, |f z|

/-- A shear satisfies the target-level condition if its lift is `C²` and `L`-periodic, it
vanishes at `L/2`, and some `d > 0` bounds `|u′|` from below throughout `|y−L/2| ≤ 2δ`.
Sources: Gong, He and Kiselev, arXiv:2107.02913v2, Theorem 1, (4.5). -/
def TargetShear (L δ : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ Function.Periodic u L ∧ u (L / 2) = 0 ∧
    ∃ d > 0, ∀ y, |y - L / 2| ≤ 2 * δ → d ≤ |deriv u y|

/-- In a fundamental period `[0,L)` the shear has finitely many critical points, and at every
critical point its second derivative is nonzero. The definition is used for `C²` periodic `u`.
Sources: Gong, He and Kiselev, arXiv:2107.02913v2, Theorem 2. -/
def NondegenerateShear (L : ℝ) (u : ℝ → ℝ) : Prop :=
  {y ∈ Ico 0 L | deriv u y = 0}.Finite ∧ ∀ y, deriv u y = 0 → deriv (deriv u) y ≠ 0

/-- For `L > 0` (unit chemical diffusivity), there is a common positive constant such that,
for every positive target radius smaller than `L/2`, `C²` periodic target shear with finitely
many nondegenerate critical points, stationary `C²` periodic source supported vertically in
the target strip, and periodic classical solutions of (4.7) at every positive amplitude,
the following bounds hold for sufficiently large `A`. Horizontal derivatives of orders `0,1,2`
are bounded by `C |log A| / A^(2/3)` times the corresponding sup norm of the source fluctuation.
One vertical derivative with `0,1` horizontal derivatives is bounded by `C |log A|² / A^(1/6)`
times the sup norm of the corresponding differentiated source gradient, using Euclidean length.
Sources: Gong, He and Kiselev, arXiv:2107.02913v2, Theorem 2, (4.7)–(4.10), §6. -/
theorem_wanted chemical_fluctuation_bounds (L : ℝ) (hL : 0 < L) :
    ∃ C > (0 : ℝ), ∀ (δ : ℝ) (u : ℝ → ℝ) (n : ℝ × ℝ → ℝ) (c : ℝ → ℝ × ℝ → ℝ),
      0 < δ → δ < L / 2 → TargetShear L δ u → NondegenerateShear L u →
      ContDiff ℝ 2 n → DoublyPeriodic L n → (∀ z ∈ tsupport n, z.2 ∈ targetStrip L δ) →
      (∀ A > 0, ContDiff ℝ 2 (c A) ∧ DoublyPeriodic L (c A) ∧ ChemicalEquation A u n (c A)) →
      ∀ᶠ A in atTop,
        let g := fluctuation L n
        let f := fluctuation L (c A)
        (∀ i : ℕ, i ≤ 2 → fieldSup (dx^[i] f) ≤
          C * |Real.log A| * fieldSup (dx^[i] g) / A ^ (2 / 3 : ℝ)) ∧
        (∀ j : ℕ, j ≤ 1 → fieldSup (dx^[j] (dy f)) ≤ C * |Real.log A| ^ 2 *
          fieldSup (fun z => Real.sqrt ((dx^[j] (dx g) z) ^ 2 + (dx^[j] (dy g) z) ^ 2)) /
          A ^ (1 / 6 : ℝ))

/-- For positive period and diffusivity, `0 < δ < L/2`, and a `C²` periodic shear vanishing at
`L/2` with `|u′|` bounded below by a positive constant within `2δ` of that level, start anywhere
in the plane modulo the periods. For independent standard component Brownian motions on a
probability space, the passive trajectory has vertical position `y₀+√(2ν)B₂(t)` and horizontal
position `x₀+√(2ν)B₁(t)+A∫u(Y(s))ds`. Its expected first entrance time into the periodic disk
tends to that of the vertical process into the strip; the latter expectation is finite.
Sources: Gong, He and Kiselev, arXiv:2107.02913v2, Theorem 1, (4.1)–(4.6), (5.2)–(5.6). -/
theorem_wanted passive_search_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B₁ B₂ : ℝ≥0 → Ω → ℝ) (h₁ : IsBrownianReal B₁ P)
    (h₂ : IsBrownianReal B₂ P) (hi : IndepFun (fun ω t => B₁ t ω) (fun ω t => B₂ t ω) P)
    (L δ ν x₀ y₀ : ℝ) (hL : 0 < L) (hδ : 0 < δ) (hr : δ < L / 2) (hν : 0 < ν)
    (u : ℝ → ℝ) (hu : TargetShear L δ u) :
    let Y := fun (t : ℝ≥0) ω => y₀ + Real.sqrt (2 * ν) * B₂ t ω
    let X := fun (A : ℝ) (t : ℝ≥0) ω =>
      (x₀ + Real.sqrt (2 * ν) * B₁ t ω + A * ∫ s in 0..(t : ℝ), u (Y s.toNNReal ω), Y t ω)
    let T := expectedEntrance P Y (targetStrip L δ)
    T ≠ ⊤ ∧ Tendsto (fun A => expectedEntrance P (X A) (targetDisk L δ)) atTop (𝓝 T)

/-- For positive `L,ν`, `0<δ<L/2`, `χ≥0`, and any starting point, suppose the target shear is
`C²`, periodic, vanishes at `L/2`, is strictly monotone there as in (4.5), and has finitely
many nondegenerate critical points per period. Let `n` be a nonnegative `C²` periodic stationary
density of unit mass on one cell, supported in the periodic target disk. Take a bounded
nonnegative nondecreasing `C²` speed limiter on the nonnegative axis with `φ(0)=0`, periodic
classical solutions `c_A` of the chemical equation for `A>0`, and a `C²` periodic solution `m`
of `−m″+m=⟨n⟩`. On a probability space with independent standard Brownian coordinates, take
continuous solutions of the planar and effective equations driven by the indicated noises from
the same starting height. Then the expected disk entrance time tends to the finite expected
strip entrance time; their distance is eventually at most `C |log A|² / A^(1/6)` for some `C>0`.
Sources: Gong, He and Kiselev, arXiv:2107.02913v2, §§2, 4, Theorem 3, (4.11)–(4.14),
(7.3)–(7.4), (7.22), (7.27). -/
theorem_wanted chemotactic_search_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B₁ B₂ : ℝ≥0 → Ω → ℝ) (h₁ : IsBrownianReal B₁ P)
    (h₂ : IsBrownianReal B₂ P) (hi : IndepFun (fun ω t => B₁ t ω) (fun ω t => B₂ t ω) P)
    (L δ ν χ : ℝ) (hL : 0 < L) (hδ : 0 < δ) (hr : δ < L / 2) (hν : 0 < ν) (hχ : 0 ≤ χ)
    (u φ : ℝ → ℝ) (hu : TargetShear L δ u) (hd : NondegenerateShear L u)
    (hφ : ContDiffOn ℝ 2 φ (Ici 0)) (hz : φ 0 = 0) (hmono : MonotoneOn φ (Ici 0))
    (hbdd : BddAbove (φ '' Ici 0)) (n : ℝ × ℝ → ℝ) (hn : ContDiff ℝ 2 n)
    (hper : DoublyPeriodic L n) (hnn : ∀ z, 0 ≤ n z) (hsupp : tsupport n ⊆ targetDisk L δ)
    (hmass : (∫ y in 0..L, ∫ x in 0..L, n (x, y)) = 1) (c : ℝ → ℝ × ℝ → ℝ)
    (hc : ∀ A > 0, ContDiff ℝ 2 (c A) ∧ DoublyPeriodic L (c A) ∧ ChemicalEquation A u n (c A))
    (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m) (hmp : Function.Periodic m L)
    (hme : ∀ y, -deriv (deriv m) y + m y = horizontalMean L n y) (z₀ : ℝ × ℝ)
    (X : ℝ → ℝ≥0 → Ω → ℝ × ℝ) (Y : ℝ≥0 → Ω → ℝ)
    (hX : ∀ A > 0, DrivenSearch P ν z₀ (fun t ω => (B₁ t ω, B₂ t ω))
      (fun z => (A * u z.2, 0) + chemotacticVelocity φ χ (dx (c A) z, dy (c A) z)) (X A))
    (hY : DrivenSearch P ν z₀.2 B₂ (fun y => verticalVelocity φ χ (deriv m y)) Y) :
    let T := expectedEntrance P Y (targetStrip L δ)
    let S := fun A => expectedEntrance P (X A) (targetDisk L δ)
    T ≠ ⊤ ∧ Tendsto S atTop (𝓝 T) ∧ ∃ C > (0 : ℝ), ∀ᶠ A in atTop,
      let ε := ENNReal.ofReal (C * |Real.log A| ^ 2 / A ^ (1 / 6 : ℝ))
      S A ≤ T + ε ∧ T ≤ S A + ε

end

end ShearFlowSearch
