/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.MetricSpace.Holder
public import WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted

/-!
# Wanted: threshold dynamics of the diffusive HCV model with Hattaf–Yousfi incidence

On a smooth bounded domain `Ω ⊂ ℝ³` with homogeneous Neumann boundary conditions, healthy
hepatocytes `H`, infected hepatocytes `I` and free virions `V` satisfy

`∂ₜH = D₁ ΔH + λ - d H - f(H, V) + ρ I`, `∂ₜI = D₂ ΔI + f(H, V) - (α + ρ) I`,
`∂ₜV = D₃ ΔV + (1 - ε) k I - μ V - u f(H, V)`,

with the Hattaf–Yousfi incidence `f(H, V) = (1 - η) β H V / (α₀ + α₁ H + α₂ V + α₃ H V)`
(`Params.incidence`, `Params.reaction`, `Params.IsClassicalSolution`). The statement
`Params.threshold_dynamics` gives global well-posedness for admissible initial data, the
spatially homogeneous equilibria, and their local and global stability in terms of `R₀`
(`Params.R0`) and `τ₀` (`Params.tau0`).

## References

* A. Nangue and B. Nde Tchiffo, *Global analysis of a spatiotemporal cellular model for the
  transmission of hepatitis C virus with Hattaf–Yousfi functional response*, arXiv:2111.03312v1
  (2021), system (5), Theorem 3, Equation (43), Theorems 4, 5, 6 and 8.
-/

@[expose] public section

open Laplacian Filter Topology
open scoped NNReal

namespace WantedExt.Biology.Epidemiology.DiffusiveHCVHattafYousfiWanted

open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted (IsSmoothBoundedDomain signedDist)

/-- Points of the liver domain: `ℝ³` with the Euclidean norm. -/
local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- **Parameters of the diffusive HCV model with Hattaf–Yousfi incidence.** The diffusion
coefficients `D₁, D₂, D₃ > 0`; the hepatocyte supply rate `λ > 0` (`lam`) and death rate `d > 0`;
the infection rate `β > 0`; the death rate `α > 0` of infected cells and their cure rate `ρ ≥ 0`;
the virion production rate `k > 0` and clearance rate `μ > 0`; the incidence constants
`α₀ > 0` and `α₁, α₂, α₃ ≥ 0`; the switch `u ∈ {0, 1}` for the loss of virions on entry; and the
drug efficacies `η, ε ∈ [0, 1)` blocking infection and virion production.

Source: A. Nangue and B. Nde Tchiffo, arXiv:2111.03312v1 (2021), Section 2, system (5). -/
structure Params where
  /-- The diffusion coefficient `D₁` of healthy hepatocytes. -/
  D₁ : ℝ
  /-- The diffusion coefficient `D₂` of infected hepatocytes. -/
  D₂ : ℝ
  /-- The diffusion coefficient `D₃` of virions. -/
  D₃ : ℝ
  /-- The supply rate `λ` of healthy hepatocytes. -/
  lam : ℝ
  /-- The death rate `d` of healthy hepatocytes. -/
  d : ℝ
  /-- The infection rate `β`. -/
  β : ℝ
  /-- The death rate `α` of infected hepatocytes. -/
  α : ℝ
  /-- The cure rate `ρ` of infected hepatocytes. -/
  ρ : ℝ
  /-- The virion production rate `k`. -/
  k : ℝ
  /-- The virion clearance rate `μ`. -/
  μ : ℝ
  /-- The constant term `α₀` of the incidence. -/
  α₀ : ℝ
  /-- The coefficient `α₁` of `H` in the incidence. -/
  α₁ : ℝ
  /-- The coefficient `α₂` of `V` in the incidence. -/
  α₂ : ℝ
  /-- The coefficient `α₃` of `H V` in the incidence. -/
  α₃ : ℝ
  /-- The switch `u ∈ {0, 1}` for the loss of virions on entry. -/
  u : ℝ
  /-- The efficacy `η` of the drug blocking infection. -/
  η : ℝ
  /-- The efficacy `ε` of the drug blocking virion production. -/
  ε : ℝ
  D₁_pos : 0 < D₁
  D₂_pos : 0 < D₂
  D₃_pos : 0 < D₃
  lam_pos : 0 < lam
  d_pos : 0 < d
  β_pos : 0 < β
  α_pos : 0 < α
  ρ_nonneg : 0 ≤ ρ
  k_pos : 0 < k
  μ_pos : 0 < μ
  α₀_pos : 0 < α₀
  α₁_nonneg : 0 ≤ α₁
  α₂_nonneg : 0 ≤ α₂
  α₃_nonneg : 0 ≤ α₃
  u_mem : u = 0 ∨ u = 1
  η_nonneg : 0 ≤ η
  η_lt_one : η < 1
  ε_nonneg : 0 ≤ ε
  ε_lt_one : ε < 1

namespace Params

variable (P : Params)

/-- **Hattaf–Yousfi incidence.** `f(H, V) = (1 - η) β H V / (α₀ + α₁ H + α₂ V + α₃ H V)`, with
Lean's convention `x / 0 = 0` (the denominator is positive for `H, V ≥ 0`).

Source: A. Nangue and B. Nde Tchiffo, arXiv:2111.03312v1 (2021), Section 2. -/
noncomputable def incidence (h v : ℝ) : ℝ :=
  (1 - P.η) * P.β * h * v / (P.α₀ + P.α₁ * h + P.α₂ * v + P.α₃ * h * v)

/-- **Reaction terms of the model.** At the state `w = (H, I, V)` (`w 0 = H`, `w 1 = I`,
`w 2 = V`): `(λ - d H - f(H, V) + ρ I, f(H, V) - (α + ρ) I, (1 - ε) k I - μ V - u f(H, V))`, with
`f = incidence`. Its zeros are the spatially homogeneous equilibria.

Source: A. Nangue and B. Nde Tchiffo, arXiv:2111.03312v1 (2021), system (5). -/
noncomputable def reaction (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![P.lam - P.d * w 0 - P.incidence (w 0) (w 2) + P.ρ * w 1,
    P.incidence (w 0) (w 2) - (P.α + P.ρ) * w 1,
    (1 - P.ε) * P.k * w 1 - P.μ * w 2 - P.u * P.incidence (w 0) (w 2)]

/-- **Healthy hepatocytes without infection.** `Λ = λ / d`. -/
noncomputable def Λ : ℝ := P.lam / P.d

/-- **Basic reproduction number.**
`R₀ = (1 - η)(1 - ε) k β Λ / ((α + ρ) (μ (α₀ + α₁ Λ) + u (1 - η) β Λ))`.

Source: A. Nangue and B. Nde Tchiffo, arXiv:2111.03312v1 (2021), Equation (43). -/
noncomputable def R0 : ℝ :=
  (1 - P.η) * (1 - P.ε) * P.k * P.β * P.Λ /
    ((P.α + P.ρ) * (P.μ * (P.α₀ + P.α₁ * P.Λ) + P.u * (1 - P.η) * P.β * P.Λ))

/-- **Threshold for the global stability of the uninfected state.**
`τ₀ = (1 - η)(1 - ε) k β Λ / (μ α₀ (α + ρ))`, which is at least `R₀`.

Source: A. Nangue and B. Nde Tchiffo, arXiv:2111.03312v1 (2021), Section 4.5. -/
noncomputable def tau0 : ℝ :=
  (1 - P.η) * (1 - P.ε) * P.k * P.β * P.Λ / (P.μ * P.α₀ * (P.α + P.ρ))

/-- **Spatially homogeneous equilibria.** The states `(H, I, V)` with `H, I, V ≥ 0` at which the
reaction terms vanish. -/
def homogeneousEquilibria : Set (Fin 3 → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ P.reaction w = 0}

/-- **Admissible initial data.** A function on `Ω` that is nonnegative and Hölder continuous on
`closure Ω`, differentiable within `closure Ω` at each boundary point, with zero derivative there
in the direction of the gradient of the signed distance to the boundary (the homogeneous Neumann
condition). -/
def IsAdmissibleDatum (Ω : Set E) (g : E → ℝ) : Prop :=
  (∀ x ∈ closure Ω, 0 ≤ g x) ∧
  (∃ C r : ℝ≥0, 0 < r ∧ r ≤ 1 ∧ HolderOnWith C r g (closure Ω)) ∧
  (∀ x ∈ frontier Ω, DifferentiableWithinAt ℝ g (closure Ω) x ∧
    fderivWithin ℝ g (closure Ω) x (gradient (signedDist Ω) x) = 0)

/-- **Classical solution with homogeneous Neumann conditions.** `H, I, V : Ω̄ × [0, ∞) → ℝ`
are continuous on `closure Ω × [0, ∞)`, twice continuously differentiable in space on `Ω` at
each time `t > 0`, satisfy the three equations `∂ₜH = D₁ ΔH + λ - d H - f(H, V) + ρ I`,
`∂ₜI = D₂ ΔI + f(H, V) - (α + ρ) I` and `∂ₜV = D₃ ΔV + (1 - ε) k I - μ V - u f(H, V)` at every
`x ∈ Ω` and `t > 0` (time derivatives as two-sided derivatives), are differentiable within
`closure Ω` at each boundary point with zero derivative in the direction of the gradient of the
signed distance (the Neumann condition) for `t > 0`, and take the initial data `H₀, I₀, V₀` on
`closure Ω` at `t = 0`.

Source: A. Nangue and B. Nde Tchiffo, arXiv:2111.03312v1 (2021), system (5). -/
def IsClassicalSolution (Ω : Set E) (H₀ I₀ V₀ : E → ℝ) (H I V : E × ℝ → ℝ) : Prop :=
  ContinuousOn H (closure Ω ×ˢ Set.Ici 0) ∧ ContinuousOn I (closure Ω ×ˢ Set.Ici 0) ∧
  ContinuousOn V (closure Ω ×ˢ Set.Ici 0) ∧
  (∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y => H (y, t)) Ω ∧
    ContDiffOn ℝ 2 (fun y => I (y, t)) Ω ∧ ContDiffOn ℝ 2 (fun y => V (y, t)) Ω) ∧
  (∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
    HasDerivAt (fun s => H (x, s))
      (P.D₁ * Δ (fun y => H (y, t)) x +
        P.reaction ![H (x, t), I (x, t), V (x, t)] 0) t ∧
    HasDerivAt (fun s => I (x, s))
      (P.D₂ * Δ (fun y => I (y, t)) x +
        P.reaction ![H (x, t), I (x, t), V (x, t)] 1) t ∧
    HasDerivAt (fun s => V (x, s))
      (P.D₃ * Δ (fun y => V (y, t)) x +
        P.reaction ![H (x, t), I (x, t), V (x, t)] 2) t) ∧
  (∀ x ∈ frontier Ω, ∀ t : ℝ, 0 < t →
    ∀ g ∈ ({H, I, V} : Set (E × ℝ → ℝ)),
      DifferentiableWithinAt ℝ (fun y => g (y, t)) (closure Ω) x ∧
        fderivWithin ℝ (fun y => g (y, t)) (closure Ω) x (gradient (signedDist Ω) x) = 0) ∧
  (∀ x ∈ closure Ω, H (x, 0) = H₀ x ∧ I (x, 0) = I₀ x ∧ V (x, 0) = V₀ x)

/-- **Uniform closeness to a homogeneous state.** At every point of `closure Ω`, each of `H`, `I`
and `V` at time `t` is within `r` of the matching component of `w`. -/
def IsUniformlyNear (Ω : Set E) (H I V : E × ℝ → ℝ) (t : ℝ) (w : Fin 3 → ℝ) (r : ℝ) : Prop :=
  ∀ x ∈ closure Ω, |H (x, t) - w 0| < r ∧ |I (x, t) - w 1| < r ∧ |V (x, t) - w 2| < r

/-- **Lyapunov stability of a homogeneous state, uniformly in space.** For every `ε > 0` there is
`r > 0` such that every classical solution with admissible initial data uniformly within `r` of
`w` stays uniformly within `ε` of `w` for all `t ≥ 0`. -/
def IsStable (Ω : Set E) (w : Fin 3 → ℝ) : Prop :=
  ∀ ε > 0, ∃ r > 0, ∀ H₀ I₀ V₀ : E → ℝ, IsAdmissibleDatum Ω H₀ → IsAdmissibleDatum Ω I₀ →
    IsAdmissibleDatum Ω V₀ → ∀ H I V : E × ℝ → ℝ, P.IsClassicalSolution Ω H₀ I₀ V₀ H I V →
      IsUniformlyNear Ω H I V 0 w r → ∀ t, 0 ≤ t → IsUniformlyNear Ω H I V t w ε

/-- **Uniform convergence to a homogeneous state.** For every `ε > 0`, the solution is
uniformly within `ε` of `w` at all large times. -/
def ConvergesUniformly (Ω : Set E) (H I V : E × ℝ → ℝ) (w : Fin 3 → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ t in atTop, IsUniformlyNear Ω H I V t w ε

/-- **Local asymptotic stability of a homogeneous state.** `w` is stable (`IsStable`), and there
is `r > 0` such that every classical solution with admissible initial data uniformly within `r`
of `w` converges to `w` uniformly in space. -/
def IsLocallyAsymptoticallyStable (Ω : Set E) (w : Fin 3 → ℝ) : Prop :=
  P.IsStable Ω w ∧ ∃ r > 0, ∀ H₀ I₀ V₀ : E → ℝ, IsAdmissibleDatum Ω H₀ →
    IsAdmissibleDatum Ω I₀ → IsAdmissibleDatum Ω V₀ → ∀ H I V : E × ℝ → ℝ,
      P.IsClassicalSolution Ω H₀ I₀ V₀ H I V → IsUniformlyNear Ω H I V 0 w r →
        ConvergesUniformly Ω H I V w

/-- **Global asymptotic stability for positive data.** `w` is stable (`IsStable`), and every
classical solution with admissible initial data that are positive on `closure Ω` converges to
`w` uniformly in space. -/
def IsGloballyAsymptoticallyStable (Ω : Set E) (w : Fin 3 → ℝ) : Prop :=
  P.IsStable Ω w ∧ ∀ H₀ I₀ V₀ : E → ℝ, IsAdmissibleDatum Ω H₀ → IsAdmissibleDatum Ω I₀ →
    IsAdmissibleDatum Ω V₀ → (∀ x ∈ closure Ω, 0 < H₀ x ∧ 0 < I₀ x ∧ 0 < V₀ x) →
      ∀ H I V : E × ℝ → ℝ, P.IsClassicalSolution Ω H₀ I₀ V₀ H I V → ConvergesUniformly Ω H I V w

/-- **Threshold dynamics of the diffusive HCV model with Hattaf–Yousfi incidence.** Let `Ω ⊂ ℝ³`
be a smooth bounded domain, and take the parameters of `Params` (`D₁, D₂, D₃, λ, d, β, α, k, μ,
α₀ > 0`; `α₁, α₂, α₃, ρ ≥ 0`; `u ∈ {0, 1}`; `η, ε ∈ [0, 1)`), with `Λ = λ / d`,
`R₀ = (1 - η)(1 - ε) k β Λ / ((α + ρ)(μ (α₀ + α₁ Λ) + u (1 - η) β Λ))` and
`τ₀ = (1 - η)(1 - ε) k β Λ / (μ α₀ (α + ρ))`. Initial data are admissible when nonnegative,
Hölder continuous on `closure Ω` and compatible with the Neumann condition
(`IsAdmissibleDatum`); stability is uniform in space, among classical solutions with admissible
data (`IsStable`, `IsLocallyAsymptoticallyStable`, `IsGloballyAsymptoticallyStable`). Then:

* (well-posedness) for admissible initial data there is a classical solution
  (`IsClassicalSolution`) that is nonnegative and bounded on `closure Ω × [0, ∞)`, and any two
  classical solutions with the same data agree on `closure Ω × [0, ∞)`;
* (homogeneous equilibria) if `R₀ ≤ 1`, the uninfected state `E₀ = (Λ, 0, 0)` is the only
  nonnegative spatially homogeneous equilibrium; if `R₀ > 1`, there is exactly one other,
  `E* = (H*, I*, V*)`, and it has `0 < H* < Λ`, `I* > 0` and `V* > 0`;
* (stability of `E₀`) `E₀` is locally asymptotically stable if `R₀ ≤ 1` and unstable (not
  stable) if `R₀ > 1`; it is globally asymptotically stable for positive data if `τ₀ < 1`;
* (stability of `E*`) if `u = 0`, `α₀ = 1`, `α₃ = α₁ α₂` and `R₀ > 1`, then `E*` is globally
  asymptotically stable for positive data.

The source proves the last item only under `u = 0`, `α₀ = 1` and `α₃ = α₁ α₂` (Section 4.7),
which the page omits; they are stated here. The source does not prove the existence of global
classical solutions for Hölder data (its Theorem 3 gives weak solutions in
`W(0, T, H¹(Ω), H¹(Ω)')` for `H₀ ∈ L^∞(Ω)` and `I₀, V₀ ∈ L²(Ω)`, and its Proposition 2 local mild
solutions for bounded continuous data), nor the uniform bound when `D₁ ≠ D₂` (its
Proposition 3 compares `D₁ ΔH + D₂ ΔI` with `max {D₁, D₂} Δ(H + I)`, which needs `D₁ = D₂`).
The source does not prove the case `R₀ = 1` of the local stability of `E₀`: its proof of
Theorem 5 needs the constant term `C` of the characteristic equation of the constant mode to be
positive, and `C = 0` when `R₀ = 1`.

Source: A. Nangue and B. Nde Tchiffo, *Global analysis of a spatiotemporal cellular model for the
transmission of hepatitis C virus with Hattaf–Yousfi functional response*, arXiv:2111.03312v1
(2021), Theorem 3, Remark 4, Equation (43), Theorems 4, 5, 6 and 8. -/
theorem_wanted threshold_dynamics {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) :
    (∀ H₀ I₀ V₀ : E → ℝ, IsAdmissibleDatum Ω H₀ → IsAdmissibleDatum Ω I₀ →
      IsAdmissibleDatum Ω V₀ →
      (∃ H I V : E × ℝ → ℝ, P.IsClassicalSolution Ω H₀ I₀ V₀ H I V ∧
        (∀ x ∈ closure Ω, ∀ t, 0 ≤ t → 0 ≤ H (x, t) ∧ 0 ≤ I (x, t) ∧ 0 ≤ V (x, t)) ∧
        ∃ M, ∀ x ∈ closure Ω, ∀ t, 0 ≤ t → |H (x, t)| ≤ M ∧ |I (x, t)| ≤ M ∧ |V (x, t)| ≤ M) ∧
      ∀ H I V H' I' V' : E × ℝ → ℝ, P.IsClassicalSolution Ω H₀ I₀ V₀ H I V →
        P.IsClassicalSolution Ω H₀ I₀ V₀ H' I' V' → ∀ x ∈ closure Ω, ∀ t, 0 ≤ t →
          H (x, t) = H' (x, t) ∧ I (x, t) = I' (x, t) ∧ V (x, t) = V' (x, t)) ∧
    (P.R0 ≤ 1 → P.homogeneousEquilibria = {![P.Λ, 0, 0]}) ∧
    (1 < P.R0 → ∃! w, w ∈ P.homogeneousEquilibria ∧ w ≠ ![P.Λ, 0, 0]) ∧
    (1 < P.R0 → ∀ w ∈ P.homogeneousEquilibria, w ≠ ![P.Λ, 0, 0] →
      0 < w 0 ∧ w 0 < P.Λ ∧ 0 < w 1 ∧ 0 < w 2) ∧
    (P.R0 ≤ 1 → P.IsLocallyAsymptoticallyStable Ω ![P.Λ, 0, 0]) ∧
    (1 < P.R0 → ¬ P.IsStable Ω ![P.Λ, 0, 0]) ∧
    (P.tau0 < 1 → P.IsGloballyAsymptoticallyStable Ω ![P.Λ, 0, 0]) ∧
    (P.u = 0 → P.α₀ = 1 → P.α₃ = P.α₁ * P.α₂ → 1 < P.R0 →
      ∀ w ∈ P.homogeneousEquilibria, w ≠ ![P.Λ, 0, 0] → P.IsGloballyAsymptoticallyStable Ω w)

end Params

end WantedExt.Biology.Epidemiology.DiffusiveHCVHattafYousfiWanted
