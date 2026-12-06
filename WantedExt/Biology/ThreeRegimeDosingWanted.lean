/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.LocalExtr

/-! # Three-regime dosing with Michaelis–Menten pharmacodynamics -/

@[expose] public section

namespace WantedExt.Biology.ThreeRegimeDosingWanted

/-- Control-dependent contribution from one saturating treatment channel. -/
noncomputable def channelObjective (a φ w : ℝ) : ℝ :=
  a * w + φ * w / (1 + w)

/-- Dose selected by the zero, interior, and maximum regimes. At a zero bound,
the two endpoint thresholds coincide and both endpoint prescriptions give zero. -/
noncomputable def optimalDose (a φ m : ℝ) : ℝ :=
  if -a ≤ φ then 0
  else if φ ≤ -a * (1 + m) ^ 2 then m
  else -1 + Real.sqrt (-φ / a)

/-- Feasibility, minimization, threshold cases, and the interior refinement for a channel.
The derivative identities are restricted to the admissible interval. Local-minimum
uniqueness quantifies over that interval, including its endpoints. -/
def ChannelMinimizerSpec (a φ m : ℝ) : Prop :=
  let w := optimalDose a φ m
  w ∈ Set.Icc 0 m ∧
  IsMinOn (channelObjective a φ) (Set.Icc 0 m) w ∧
  (-a ≤ φ → w = 0) ∧
  (-a * (1 + m) ^ 2 < φ ∧ φ < -a →
    w = -1 + Real.sqrt (-φ / a) ∧
    w ∈ Set.Ioo 0 m ∧
    HasDerivAt (channelObjective a φ) 0 w ∧
    0 < deriv (deriv (channelObjective a φ)) w ∧
    IsLocalMinOn (channelObjective a φ) (Set.Icc 0 m) w ∧
    ∀ q ∈ Set.Icc 0 m,
      IsLocalMinOn (channelObjective a φ) (Set.Icc 0 m) q → q = w) ∧
  (φ ≤ -a * (1 + m) ^ 2 → w = m) ∧
  (∀ q ∈ Set.Icc 0 m,
    HasDerivAt (channelObjective a φ) (a + φ / (1 + q) ^ 2) q ∧
    HasDerivAt (deriv (channelObjective a φ)) (-2 * φ / (1 + q) ^ 3) q)

/-- Hamiltonian at a fixed state and costate; `C` collects all terms independent of dose. -/
noncomputable def hamiltonian (C A B Φu Φv : ℝ) (dose : ℝ × ℝ) : ℝ :=
  C + channelObjective A Φu dose.1 + channelObjective B Φv dose.2

/-- Pointwise Hamiltonian minimization for chemotherapy and immunotherapy with
Michaelis–Menten saturation. The model has tumor burden `x`, immune density `y`,
antigen `z`, and dynamics
`x' = ξ*x*(1-x/x∞) - θ*x*y - α*x*u/(1+u)`,
`y' = a*(1-b*x)*y*z + γ - δ*y - κ*y*u/(1+u) + ν*y*v/(1+v)`, and
`z' = σ*x + ψ*x*u/(1+u) - μ*z`.
The running cost is `ℓ(x,y,z) + A*u + B*v`. Consequently,
`C = ℓ(x,y,z) + lamX*(ξ*x*(1-x/x∞)-θ*x*y) +
lamY*(a*(1-b*x)*y*z+γ-δ*y) + lamZ*(σ*x-μ*z)` is independent of the controls,
and the switching potentials are the expressions below.

For a channel with exposure weight `a > 0` and bound `m ≥ 0`, the minimizing
admissible dose is zero for `φ ≥ -a`, `-1 + sqrt(-φ/a)` for
`-a*(1+m)^2 < φ < -a`, and `m` for `φ ≤ -a*(1+m)^2`.
The interior dose is stationary, has strictly positive second derivative,
and is the unique local minimizer on the admissible interval.
The first and second derivatives are `a + φ/(1+w)^2` and `-2*φ/(1+w)^3`.
Each Hamiltonian slice differs from its channel objective by a constant,
so these derivatives are also the corresponding control partial derivatives.
Nonnegative bounds ensure nonempty admissible intervals; zero bounds are allowed.
No sign restriction is imposed on the switching potentials. The claim concerns
minimization at a fixed time, not optimality of an entire treatment schedule.

Sources: Bereket Sitotaw Kidane, Md Samiul Haque Motayed, and Shuo Wang,
"Optimal chemo–immunotherapy scheduling: A hybrid QPSO–SQP approach with
Michaelis–Menten pharmacodynamics", Discrete and Continuous Dynamical Systems - B
38 (2026), 280–302, https://doi.org/10.3934/dcdsb.2026072;
arXiv:2609.11213, https://doi.org/10.48550/arXiv.2609.11213,
Section 2 (model), Section 3, Proposition 1, Appendix A (adjoints), and
Appendix B (interior arcs). Locators refer to the arXiv version. -/
public theorem_wanted three_regime_pointwise_minimizers
    (C A B α κ ψ ν x y lamX lamY lamZ uMax vMax : ℝ)
    (hA : 0 < A) (hB : 0 < B) (huMax : 0 ≤ uMax) (hvMax : 0 ≤ vMax) :
    let Φu := -α * x * lamX - κ * y * lamY + ψ * x * lamZ
    let Φv := ν * y * lamY
    let uStar := optimalDose A Φu uMax
    let vStar := optimalDose B Φv vMax
    ChannelMinimizerSpec A Φu uMax ∧
    ChannelMinimizerSpec B Φv vMax ∧
    (uStar, vStar) ∈ (Set.Icc 0 uMax) ×ˢ (Set.Icc 0 vMax) ∧
    IsMinOn (hamiltonian C A B Φu Φv)
      ((Set.Icc 0 uMax) ×ˢ (Set.Icc 0 vMax)) (uStar, vStar)

end WantedExt.Biology.ThreeRegimeDosingWanted
