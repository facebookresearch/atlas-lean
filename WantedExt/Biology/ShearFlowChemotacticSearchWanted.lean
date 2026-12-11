/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PatternFormation.ShearFlowChemotacticSearch
public import WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted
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

open WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted (chemotaxisVelocity)

/-- For every planar Euclidean gradient `g`, every real sensitivity `χ` and every limiter `φ`,
the shear-search velocity evaluated at `(g₀,g₁)` is the coordinate pair of the flux-limited
velocity with radial profile `Ψ(r)=φ(χr)`. Both are zero when `g=0`, even if `φ(0)≠0`.
Sources: derived here from Gong, He and Kiselev, arXiv:2107.02913v2, (1.1b), and An, Kiselev
and Yao, *Reaction enhancement by flux-limited chemotaxis*, arXiv:2508.13704, §1.2. -/
theorem chemotacticVelocity_eq_fluxLimited_coordinates (φ : ℝ → ℝ) (χ : ℝ)
    (g : EuclideanSpace ℝ (Fin 2)) :
    let v := chemotaxisVelocity (fun r => φ (χ * r)) g
    chemotacticVelocity φ χ (g 0, g 1) = (v 0, v 1) := by
  have hr : Real.sqrt ((g 0) ^ 2 + (g 1) ^ 2) = ‖g‖ := by
    have hs := EuclideanSpace.real_norm_sq_eq g
    rw [Fin.sum_univ_two] at hs
    rw [← hs, Real.sqrt_sq (norm_nonneg g)]
  by_cases hz : ‖g‖ = 0
  · simp [chemotacticVelocity, chemotaxisVelocity, hr, hz]
  · simp only [chemotacticVelocity, chemotaxisVelocity, hr, ite_eq_right hz, PiLp.smul_apply,
      smul_eq_mul, Prod.mk.injEq]
    constructor <;> ring

/-- For `L > 0`, `0 < δ ≤ L/8`, let the `C²` periodic shear vanish at `L/2`, with `|u′|`
bounded below by a positive constant within `2δ` of that level and finitely many nondegenerate
critical points per period. There is `C > 0`, depending on `L, δ, u` at the unit chemical
diffusivity of (4.7), independent of the source and amplitude. For every stationary `C²`
periodic source supported vertically in the target strip and periodic classical solution family,
the following bounds hold for sufficiently large `A`. Horizontal derivatives of orders `0,1,2`
are bounded by `C |log A| / A^(2/3)` times the corresponding sup norm of the source fluctuation.
One vertical derivative with `0,1` horizontal derivatives is bounded by `C |log A|² / A^(1/6)`
times the sup norm of the corresponding differentiated source gradient, using Euclidean length.
Sources: Gong, He and Kiselev, arXiv:2107.02913v2, Theorem 2, (4.7)–(4.10); proof after (6.41)
and (6.44)–(6.46), pp. 31–32. -/
theorem_wanted chemical_fluctuation_bounds (L δ : ℝ) (hL : 0 < L) (hδ : 0 < δ)
    (hr : δ ≤ L / 8) (u : ℝ → ℝ) (hu : TargetShear L δ u) (hu₀ : u (L / 2) = 0)
    (hd : NondegenerateShear L u) :
    ∃ C > (0 : ℝ), ∀ (n : ℝ × ℝ → ℝ) (c : ℝ → ℝ × ℝ → ℝ),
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
    (u : ℝ → ℝ) (hu : TargetShear L δ u) (hu₀ : u (L / 2) = 0) :
    let Y := fun (t : ℝ≥0) ω => y₀ + Real.sqrt (2 * ν) * B₂ t ω
    let X := fun (A : ℝ) (t : ℝ≥0) ω =>
      (x₀ + Real.sqrt (2 * ν) * B₁ t ω + A * ∫ s in 0..(t : ℝ), u (Y s.toNNReal ω), Y t ω)
    let T := expectedEntrance P Y (targetStrip L δ)
    T ≠ ⊤ ∧ Tendsto (fun A => expectedEntrance P (X A) (targetDisk L δ)) atTop (𝓝 T)

/-- For positive `L,ν`, `0<δ≤L/8`, `χ≥0`, and any starting point, suppose the target shear is
`C²`, periodic, vanishes at `L/2`, is strictly monotone there as in (4.5), and has finitely
many nondegenerate critical points per period. Let `n` be a nonnegative `C²` periodic stationary
density of unit mass on one cell, supported in the periodic target disk. Take a bounded
nonnegative nondecreasing `C²` speed limiter on the nonnegative axis with `φ(0)=0`, periodic
classical solutions `c_A` of the chemical equation for `A>0`, and write `m=⟨c₁⟩` for the
horizontal mode at unit amplitude. On a probability space with independent standard Brownian
coordinates, consider continuous planar and effective search processes from each initial point
and height, driven by those noises. The expected disk entrance time tends to the finite expected
strip entrance time with pointwise error at most `C |log A|² / A^(1/6)` eventually. Outside the
closed target strip, (7.22) and (7.27) give one constant and threshold for all starting points.
Sources: Gong, He and Kiselev, arXiv:2107.02913v2, §§2, 4, Theorem 3, (4.11)–(4.14),
(7.3)–(7.4), (7.22), (7.27). -/
theorem_wanted chemotactic_search_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B₁ B₂ : ℝ≥0 → Ω → ℝ) (h₁ : IsBrownianReal B₁ P)
    (h₂ : IsBrownianReal B₂ P) (hi : IndepFun (fun ω t => B₁ t ω) (fun ω t => B₂ t ω) P)
    (L δ ν χ : ℝ) (hL : 0 < L) (hδ : 0 < δ) (hr : δ ≤ L / 8) (hν : 0 < ν) (hχ : 0 ≤ χ)
    (u φ : ℝ → ℝ) (hu : TargetShear L δ u) (hu₀ : u (L / 2) = 0)
    (hd : NondegenerateShear L u)
    (hφ : ContDiffOn ℝ 2 φ (Ici 0)) (hz : φ 0 = 0) (hmono : MonotoneOn φ (Ici 0))
    (hbdd : BddAbove (φ '' Ici 0)) (n : ℝ × ℝ → ℝ) (hn : ContDiff ℝ 2 n)
    (hper : DoublyPeriodic L n) (hnn : ∀ z, 0 ≤ n z) (hsupp : tsupport n ⊆ targetDisk L δ)
    (hmass : (∫ y in 0..L, ∫ x in 0..L, n (x, y)) = 1) (c : ℝ → ℝ × ℝ → ℝ)
    (hc : ∀ A > 0, ContDiff ℝ 2 (c A) ∧ DoublyPeriodic L (c A) ∧ ChemicalEquation A u n (c A))
    (X : (ℝ × ℝ) → ℝ → ℝ≥0 → Ω → ℝ × ℝ) (Y : ℝ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ z₀ A, 0 < A → DrivenSearch P ν z₀ (fun t ω => (B₁ t ω, B₂ t ω))
      (fun z => (A * u z.2, 0) + chemotacticVelocity φ χ (dx (c A) z, dy (c A) z)) (X z₀ A))
    (hY : ∀ y₀, DrivenSearch P ν y₀ B₂
      (fun y => verticalVelocity φ χ (deriv (horizontalMean L (c 1)) y)) (Y y₀)) :
    let T := fun y₀ => expectedEntrance P (Y y₀) (targetStrip L δ)
    let S := fun z₀ A => expectedEntrance P (X z₀ A) (targetDisk L δ)
    let bound := fun (C A : ℝ) (z₀ : ℝ × ℝ) =>
      let ε := ENNReal.ofReal (C * |Real.log A| ^ 2 / A ^ (1 / 6 : ℝ))
      S z₀ A ≤ T z₀.2 + ε ∧ T z₀.2 ≤ S z₀ A + ε
    (∀ z₀, T z₀.2 ≠ ⊤ ∧ Tendsto (S z₀) atTop (𝓝 (T z₀.2)) ∧
      ∃ C > (0 : ℝ), ∀ᶠ A in atTop, bound C A z₀) ∧
    ∃ C > (0 : ℝ), ∀ᶠ A in atTop, ∀ z₀, z₀.2 ∉ targetStrip L δ → bound C A z₀

end

end ShearFlowSearch
