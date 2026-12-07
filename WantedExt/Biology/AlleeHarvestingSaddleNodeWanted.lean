/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.EquilibriumStability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace WantedExt.Biology.AlleeHarvestingSaddleNodeWanted

open MathlibExt.Dynamics.EquilibriumStability

/-- The nondimensionalized harvested Allee vector field
`F(Y) = rY(βY-1)(1-Y) - λY`, Equation (4.1): `Y = X/K` rescales (1.4) by the
carrying capacity and `β = K/S > 1`. -/
noncomputable def harvField (r β lam Y : ℝ) : ℝ :=
  r * Y * (β * Y - 1) * (1 - Y) - lam * Y

/-- The critical harvesting rate `λc = r(β-1)²/(4β)`, the source's `m₁`: the
maximum of `r(X/S-1)(1-X/K)` at `X = (S+K)/2`. -/
noncomputable def critRate (r β : ℝ) : ℝ :=
  r * (β - 1) ^ 2 / (4 * β)

/-- The discriminant `(β+1)²-4β(1+λ/r)` of Equation (4.2): positive below the
critical rate, zero at it, negative above. -/
noncomputable def discr (r β lam : ℝ) : ℝ :=
  (β + 1) ^ 2 - 4 * β * (1 + lam / r)

/-- The harvested Allee threshold `Y₂ = ((β+1)-√disc)/(2β)`, the lower branch
of Equation (4.2). -/
noncomputable def eqLower (r β lam : ℝ) : ℝ :=
  ((β + 1) - Real.sqrt (discr r β lam)) / (2 * β)

/-- The harvested carrying state `Y₃ = ((β+1)+√disc)/(2β)`, the upper branch
of Equation (4.2). -/
noncomputable def eqUpper (r β lam : ℝ) : ℝ :=
  ((β + 1) + Real.sqrt (discr r β lam)) / (2 * β)

/-- The saddle-node merging point `Ym = (β+1)/(2β)` at the critical rate. -/
noncomputable def eqMerge (β : ℝ) : ℝ :=
  (β + 1) / (2 * β)

/-- `p` is a forward solution of `Ẏ = F(Y)` on `[0, ∞)`: for every `t ≥ 0`,
`p'(t) = F(p(t))`, the derivative at `t = 0` taken from the right. -/
def IsHarvSolution (r β lam : ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt p (harvField r β lam (p t)) (Set.Ici 0) t

/-- Local asymptotic stability of `a`: Lyapunov stable on all of `ℝ` and
attracting on some open interval around `a`, for the forward solutions
`IsHarvSolution r β lam`. -/
def IsAsymptoticallyStable (r β lam a : ℝ) : Prop :=
  IsLyapunovStable (IsHarvSolution r β lam) a Set.univ ∧
    ∃ rad : ℝ, 0 < rad ∧
      IsGloballyAttracting (IsHarvSolution r β lam) a
        (Set.Ioo (a - rad) (a + rad))

/-- **Saddle-node harvesting threshold under a strong Allee effect.** For the
nondimensionalized model `Ẏ = rY(βY-1)(1-Y) - λY` with `r > 0`, `β = K/S > 1`
and harvest rate `λ ≥ 0`, let `λc = r(β-1)²/(4β)`. If `λ < λc` there are three
equilibria `0 < Y₂ < Y₃` with `Y₂, Y₃` given by (4.2); `0` and `Y₃` are locally
asymptotically stable while `Y₂` is unstable; forward solutions starting below
`Y₂` go extinct and those starting above `Y₂` converge to `Y₃`; the gap is
`Y₃-Y₂ = √disc/β`. At `λ = λc` the positive equilibria merge at
`Ym = (β+1)/(2β)`. If `λ > λc`, `0` is the only equilibrium and every forward
solution goes extinct. On `[0, λc)` the lower branch increases and the upper
branch decreases in `λ`, closing the gap. Stability and basins are stated with
`MathlibExt.Dynamics.EquilibriumStability` for forward `HasDerivWithinAt`
solutions on `[0, ∞)`. The source's yield-versus-separation discussion
(maximizing `λY₃(λ)` narrows the gap, shortening the expected extinction time
under `εY dB` noise) is numerical and recorded here only as context.

Source: A. Tesfay, D. Tesfay, J. Brannan and J. Duan,
"A Logistic-Harvest Model with Allee Effect under Multiplicative Noise",
arXiv:2008.01692 (2020), https://doi.org/10.48550/arXiv.2008.01692,
Section 4.1 (Equations 4.1-4.2, equilibria and the critical harvesting rate)
and Section 4.2 (stochastic model, Equation 4.3). -/
theorem_wanted allee_harvesting_saddle_node (r β : ℝ) (hr : 0 < r)
    (hβ : 1 < β) :
    (∀ lam : ℝ, 0 ≤ lam → lam < critRate r β →
      (∀ Y : ℝ, harvField r β lam Y = 0 ↔
        Y = 0 ∨ Y = eqLower r β lam ∨ Y = eqUpper r β lam) ∧
      0 < eqLower r β lam ∧ eqLower r β lam < eqUpper r β lam ∧
      IsAsymptoticallyStable r β lam 0 ∧
      IsAsymptoticallyStable r β lam (eqUpper r β lam) ∧
      ¬ IsLyapunovStable (IsHarvSolution r β lam) (eqLower r β lam) Set.univ ∧
      IsGloballyAttracting (IsHarvSolution r β lam) 0
        (Set.Iio (eqLower r β lam)) ∧
      IsGloballyAttracting (IsHarvSolution r β lam) (eqUpper r β lam)
        (Set.Ioi (eqLower r β lam)) ∧
      eqUpper r β lam - eqLower r β lam =
        (1 / β) * Real.sqrt (discr r β lam)) ∧
    (eqLower r β (critRate r β) = eqMerge β ∧
      eqUpper r β (critRate r β) = eqMerge β) ∧
    (∀ Y : ℝ, harvField r β (critRate r β) Y = 0 ↔
      Y = 0 ∨ Y = eqMerge β) ∧
    (∀ lam : ℝ, critRate r β < lam →
      (∀ Y : ℝ, harvField r β lam Y = 0 ↔ Y = 0) ∧
      IsGloballyAttracting (IsHarvSolution r β lam) 0 Set.univ) ∧
    ∀ lam₁ lam₂ : ℝ, 0 ≤ lam₁ → lam₁ < lam₂ → lam₂ < critRate r β →
      eqLower r β lam₁ < eqLower r β lam₂ ∧
        eqUpper r β lam₂ < eqUpper r β lam₁

end WantedExt.Biology.AlleeHarvestingSaddleNodeWanted
