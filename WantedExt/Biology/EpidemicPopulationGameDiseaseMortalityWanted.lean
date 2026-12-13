/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIRSDiseaseMortality
public import MathlibExt.Dynamics.LaSalle
public import MathlibExt.GameTheory.EvolutionaryDynamicsModel
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ClusterPt

@[expose] public section

namespace WantedExt.Biology.EpidemicPopulationGameDiseaseMortalityWanted

open Set Filter Topology
open MathlibExt.Analysis.Convex.ConstrainedOptimization
open MathlibExt.GameTheory.EvolutionaryDynamicsModel
open Domains.Biology.Epidemiology.SIRSDiseaseMortality

/-- **Global stability of an epidemic population game with disease deaths.** Let there be
`N = n + 2` strategies, indexed in increasing order by `Fin N`, with strictly increasing
transmission rates `β` and strictly decreasing inherent costs `c`. Set `c̃ i = c i - c (N - 1)`
and `B(x) = βᵀx`, with population states in the simplex. Let the revision protocol `T` have
nonnegative rates bounded by a positive constant and be Lipschitz on the simplex times the
whole payoff space, with the product and vector sup norms. Assume Nash stationarity and
`IsDeltaPassive T S 𝓟`: nonnegative storage and dissipation, each vanishing exactly at rest
points, and at each `(x,p)` a derivative of `S` within the simplex times the whole payoff
space satisfying `DS(V,u) ≤ -𝓟(x,p) + uᵀV` for all `u`, where `V = meanDynamic T`.
Additionally, `𝓟` is Lipschitz on that whole domain and
`𝓟(x, αp) ≥ 𝓟(x,p)` for every `α ≥ 1`.

For the mortality-SIRS parameters assume `θ ≥ 0`, `0 < δ < γ`, `δ < ω` and `σ < β 0`,
where `σ = θ + γ + δ` and `ω = θ + ψ`; the real parameters `ζ` and `ψ` have no further
sign restrictions. Consecutive marginal cost ratios strictly decrease. Let `υ > 0` and
`0 < c* < c̃ 0`, with `c* ≠ c̃ i` for every strategy. There is a unique minimizer `x*` of
`B(x)` over simplex states with `c̃ᵀx ≤ c*`; it spends exactly `c*` and has positive weight
on precisely two adjacent strategies. Its endemic infection level is minimal among all
such feasible stationary populations.

For every reward vector `r*` equal to `c̃` on the support of `x*` (and on all strategies
when `N = 2`), and strictly less than `c̃` on unused strategies when `N > 2`, put
`β* = B(x*)`, `(I*,R*) = (endemicI params β*, endemicR params β*)`,
`r(q) = qβ + r*`, `p(q) = r(q) - c`, and
`𝒮(I,R,B) = lyapunov params B I R + (υ²/2)(B-β*)²`.
Thus its epidemic term is `Î_B log(Î_B/I) - (Î_B-I) + (a_B/2)(R̂_B-R)²`,
where `a_B = B/(γ + δ R̂_B)`. Set `G(I,R,B) = -∂B 𝒮(I,R,B)` and
`L(I,R,x,q) = 𝒮(I,R,B(x)) + S(x,p(q))`.
The coupled field is `((B(1-I-R)+δI-σ)I, γI-ωR+δRI, V(x,p(q)), G(I,R,B))`.
A forward trajectory satisfies these equations with derivatives within `[0,∞)`, including
right derivatives at zero, and its population remains in the simplex. The state space is
`Y = {(I,R,x,q) | 0<I≤1, 0≤R≤1-I, x∈simplex N, q∈ℝ}`.

The point `e* = (I*,R*,x*,0)` belongs to `Y` and is an equilibrium. On `Y`, `L ≥ 0` and
`L(y)=0` exactly when `y=e*`. From every initial state in `Y` a forward trajectory exists.
Every forward trajectory starting in `Y` stays there, has `e*` as a cluster point as
`t → ∞`, and has no other such cluster point. These are the stability conditions of
Definition 3, using cluster points as `t → ∞`.
Along every such trajectory, `(I,R,x,q,B) → (I*,R*,x*,0,β*)`,
`r(q(t))ᵀx(t) → c*`, and `t⁻¹ ∫₀ᵗ r(q(s))ᵀx(s) ds → c*`.
The same policy applies to every protocol satisfying the stated assumptions.

Source: J. Certório, N. C. Martins and R. J. La, "Epidemic Population Games With
Nonnegligible Disease Death Rate", IEEE Control Systems Letters 6 (2022), 3229–3234,
https://doi.org/10.1109/lcsys.2022.3183477; arXiv:2204.00953,
https://doi.org/10.48550/arXiv.2204.00953, Sections II–IV, Assumptions 1–4,
Definition 3, Theorem 1 and equations (18)–(23). -/
theorem_wanted global_asymptotic_stability
    (n : ℕ) (params : Parameters) (β c : Fin (n + 2) → ℝ) (cstar υ : ℝ)
    (T : (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ) →
      Fin (n + 2) → Fin (n + 2) → ℝ)
    (S dissipation : (Fin (n + 2) → ℝ) × (Fin (n + 2) → ℝ) → ℝ)
    (hβ : StrictMono β) (hc : StrictAnti c)
    (hTbounded : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ simplex (n + 2), ∀ p i j,
      0 ≤ T x p i j ∧ T x p i j ≤ M)
    (hTlip : ∃ K, LipschitzOnWith K
      (fun z : (Fin (n + 2) → ℝ) × (Fin (n + 2) → ℝ) => T z.1 z.2)
      (simplex (n + 2) ×ˢ univ))
    (hNS : IsNashStationary T) (hpassive : IsDeltaPassive T S dissipation)
    (hPlip : ∃ K, LipschitzOnWith K dissipation (simplex (n + 2) ×ˢ univ))
    (hhomogeneous : ∀ x ∈ simplex (n + 2), ∀ p : Fin (n + 2) → ℝ,
      ∀ α : ℝ, 1 ≤ α → dissipation (x, p) ≤ dissipation (x, α • p))
    (hθ : 0 ≤ params.θ) (hδ : 0 < params.δ)
    (hδγ : params.δ < params.γ) (hδω : params.δ < params.ω)
    (hσβ : params.σ < β 0)
    (hmarginal : ∀ i : Fin n,
      (c i.castSucc.castSucc - c i.castSucc.succ) /
          (β i.castSucc.succ - β i.castSucc.castSucc) >
        (c i.castSucc.succ - c i.succ.succ) / (β i.succ.succ - β i.castSucc.succ))
    (hυ : 0 < υ) (hcstar0 : 0 < cstar)
    (hcstar1 : cstar < c 0 - c (Fin.last (n + 1)))
    (hcstar_ne : ∀ i, cstar ≠ c i - c (Fin.last (n + 1))) :
    let ctilde : Fin (n + 2) → ℝ := fun i => c i - c (Fin.last (n + 1))
    let B : (Fin (n + 2) → ℝ) → ℝ := fun x => β ⬝ᵥ x
    let feasible : Set (Fin (n + 2) → ℝ) :=
      {x | x ∈ simplex (n + 2) ∧ ctilde ⬝ᵥ x ≤ cstar}
    ∃ xstar : Fin (n + 2) → ℝ,
      xstar ∈ feasible ∧ IsMinOn B feasible xstar ∧
      (∀ x ∈ feasible, IsMinOn B feasible x → x = xstar) ∧
      ctilde ⬝ᵥ xstar = cstar ∧
      (∃ i : Fin (n + 1), 0 < xstar i.castSucc ∧ 0 < xstar i.succ ∧
        ∀ j, j ≠ i.castSucc → j ≠ i.succ → xstar j = 0) ∧
      (∀ x ∈ feasible, endemicI params (B xstar) ≤ endemicI params (B x)) ∧
      ∀ rstar : Fin (n + 2) → ℝ,
        (∀ i, xstar i ≠ 0 ∨ n = 0 → rstar i = ctilde i) →
        (∀ i, 0 < n → xstar i = 0 → rstar i < ctilde i) →
        let βstar := B xstar
        let reward : ℝ → Fin (n + 2) → ℝ := fun q i => q * β i + rstar i
        let payoff : ℝ → Fin (n + 2) → ℝ := fun q i => reward q i - c i
        let storage : ℝ → ℝ → ℝ → ℝ := fun I R b =>
          lyapunov params b I R + υ ^ 2 / 2 * (b - βstar) ^ 2
        let G : ℝ → ℝ → ℝ → ℝ := fun I R b => -deriv (storage I R) b
        let Y : Set (ℝ × ℝ × (Fin (n + 2) → ℝ) × ℝ) :=
          {y | 0 < y.1 ∧ y.1 ≤ 1 ∧ 0 ≤ y.2.1 ∧ y.2.1 ≤ 1 - y.1 ∧
            y.2.2.1 ∈ simplex (n + 2)}
        let F : (ℝ × ℝ × (Fin (n + 2) → ℝ) × ℝ) →
            ℝ × ℝ × (Fin (n + 2) → ℝ) × ℝ := fun y =>
          ((B y.2.2.1 * (1 - y.1 - y.2.1) + params.δ * y.1 - params.σ) * y.1,
            params.γ * y.1 - params.ω * y.2.1 + params.δ * y.2.1 * y.1,
            meanDynamic T y.2.2.1 (payoff y.2.2.2), G y.1 y.2.1 (B y.2.2.1))
        let L : (ℝ × ℝ × (Fin (n + 2) → ℝ) × ℝ) → ℝ := fun y =>
          storage y.1 y.2.1 (B y.2.2.1) + S (y.2.2.1, payoff y.2.2.2)
        let e : ℝ × ℝ × (Fin (n + 2) → ℝ) × ℝ :=
          (endemicI params βstar, endemicR params βstar, xstar, 0)
        let solution : (ℝ → ℝ × ℝ × (Fin (n + 2) → ℝ) × ℝ) → Prop := fun z =>
          IsIntegralCurveOn z (fun _ => F) (Ici 0) ∧
            ∀ t, 0 ≤ t → (z t).2.2.1 ∈ simplex (n + 2)
        e ∈ Y ∧ F e = 0 ∧
        (∀ y ∈ Y, 0 ≤ L y ∧ (L y = 0 ↔ y = e)) ∧
        (∀ y₀ ∈ Y, ∃ z : ℝ → ℝ × ℝ × (Fin (n + 2) → ℝ) × ℝ,
          z 0 = y₀ ∧ solution z) ∧
        ∀ z : ℝ → ℝ × ℝ × (Fin (n + 2) → ℝ) × ℝ,
          solution z → z 0 ∈ Y →
          (∀ t, 0 ≤ t → z t ∈ Y) ∧
          MapClusterPt e atTop z ∧ (∀ y, MapClusterPt y atTop z → y = e) ∧
          Tendsto (fun t => ((z t).1, (z t).2.1, (z t).2.2.1, (z t).2.2.2,
              B (z t).2.2.1)) atTop
            (𝓝 (endemicI params βstar, endemicR params βstar, xstar, 0, βstar)) ∧
          Tendsto (fun t => reward (z t).2.2.2 ⬝ᵥ (z t).2.2.1) atTop (𝓝 cstar) ∧
          Tendsto (fun t => t⁻¹ * ∫ s in (0 : ℝ)..t,
            reward (z s).2.2.2 ⬝ᵥ (z s).2.2.1) atTop (𝓝 cstar)

end WantedExt.Biology.EpidemicPopulationGameDiseaseMortalityWanted
