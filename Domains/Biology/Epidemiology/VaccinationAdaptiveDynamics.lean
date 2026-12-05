/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.SingularStrategyClassificationBranchingPoint
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Analysis.ODE.ScalarStability

/-!
# Equilibria and saddle-node bifurcations of the adaptive dynamics of a vaccination game

In the Bauch–Earn vaccination game an individual vaccinates with probability `P` while the
population uptake is `p`, and receives `E(P, p) = -r P - π(p) (1 - P)`, where `0 < r < 1` is the
relative risk of vaccination and `π(p)` the infection risk of an unvaccinated individual at uptake
`p` (`payoff`). When a fraction `ε ∈ [0, 1]` of the population plays `P` and the rest plays `Q`,
the uptake is `ε P + (1 - ε) Q`, and the adaptive dynamics of the strategy is
`Q̇ = ∂/∂P E(P, ε P + (1 - ε) Q)` at `P = Q` (`adaptiveField`), the fitness gradient
`WantedExt.Biology.Ecology.SingularStrategyClassificationWanted.fitnessGradient` of this payoff.
For a differentiable `π` it is `f(P) = π(P) - r - ε π'(P) (1 - P)` (`adaptiveField_eq`).

The risk function is non-increasing on `[0, 1]`, `π(0) = 1` and `π = 0` on `[p*, 1]`, where
`p* ≤ 1` is the herd-immunity threshold (`IsRiskFunction`). Then the dynamics has an equilibrium
in `(0, p*)`. For convex `π` it is unique, stable, a Nash equilibrium of the game against
residents playing it, and decreasing in `r` and increasing in `ε`. If all equilibria are
non-degenerate, they are odd in number and alternate between stable and unstable. The equilibrium
set is the rotated graph of `P ↦ π(P) - ε π'(P) (1 - P)` in `r` and, away from the zeros of
`π'(P) (1 - P)`, of `P ↦ (π(P) - r) / (π'(P) (1 - P))` in `ε`. When every equilibrium is
hyperbolic (`f' ≠ 0`), their number does not change for nearby parameters; near one equilibrium,
it persists where `f' ≠ 0` and undergoes a saddle-node bifurcation where `f' = 0 ≠ f''` (as `ε`
varies, also `π' ≠ 0`). When `π > 0` on `[0, p*)`, the equilibria tend to `p*` as `r → 0`.

## Main definitions

* `payoff r π P p`: the payoff `E(P, p) = -r P - π(p) (1 - P)`.
* `adaptiveField r ε π`: the adaptive dynamics field `Q ↦ ∂/∂P E(P, ε P + (1 - ε) Q)` at `P = Q`.
* `IsRiskFunction π pstar`: the standing assumptions on the risk function.

## Main results

* `equilibria_and_saddleNode_bifurcations`: the equilibria of the adaptive dynamics, their
  stability and Nash property, their dependence on `r` and `ε`, the bifurcation diagrams, the
  persistence of their number when all are hyperbolic, persistence and saddle-node bifurcations
  near one equilibrium, and the limits `r → 0` and `r → 1`.

## Implementation notes

`π` is a function on `ℝ`, and the assumptions constrain it on `[0, 1]` only; the results assume it
`C¹`, `C²` or `C³` where needed, and the main theorem smooth. An equilibrium is a zero of the field
in `[0, 1]`; it is called stable when the field has a negative derivative there and unstable when
it has a positive one (linearized stability). For the equilibrium of a convex `π`, the exponential
decay of nearby solutions is also proved, by Lyapunov's indirect method
(`MathlibExt.Analysis.ODE.ScalarStability.scalar_sign_decay_of_hasDerivAt`).

## References

* N. A. Balabanova and M. H. Duong, *Adaptive dynamics for individual payoff game-theoretic models
  of vaccination*, arXiv:2411.09519v3 (2024), Sections 2–4.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff
open WantedExt.Biology.Ecology.SingularStrategyClassificationWanted (fitnessGradient)

namespace Domains.Biology.Epidemiology.VaccinationAdaptiveDynamics

/-- **Payoff in the Bauch–Earn vaccination game.** With `P` read as an individual's vaccination
probability, `p` as the population uptake, `r` as the relative risk of vaccination and `π(p)` as
the infection risk of an unvaccinated individual at uptake `p`, the payoff is
`E(P, p) = -r P - π(p) (1 - P)`. The definition takes any real `r`, `P` and `p` and any function
`π : ℝ → ℝ`.

Source: N. A. Balabanova and M. H. Duong, *Adaptive dynamics for individual payoff game-theoretic
models of vaccination*, arXiv:2411.09519v3 (2024), Section 2.1, eqs. (2.1) and (2.3); eq. (2.1)
prints the first term as `-r p`, eq. (2.3) as `-r P`. -/
def payoff (r : ℝ) (π : ℝ → ℝ) (P p : ℝ) : ℝ := -r * P - π p * (1 - P)

/-- **Adaptive dynamics of the vaccination game.** When a fraction `ε` of the population plays `P`
and the rest plays `Q`, the uptake is `ε P + (1 - ε) Q`, and a `P`-strategist receives
`E(P, ε P + (1 - ε) Q)`. The adaptive dynamics is `Q̇ = adaptiveField r ε π Q`, where
`adaptiveField r ε π Q` is the fitness gradient `fitnessGradient s Q` of
`s Q P = E(P, ε P + (1 - ε) Q)`, the derivative of `P ↦ E(P, ε P + (1 - ε) Q)` at `P = Q`. It is
defined for all real `r`, `ε` and `Q` and every `π : ℝ → ℝ`; as `fitnessGradient` takes `deriv`, its
value is `0` where `P ↦ E(P, ε P + (1 - ε) Q)` is not differentiable at `Q`.

Source: N. A. Balabanova and M. H. Duong, *Adaptive dynamics for individual payoff game-theoretic
models of vaccination*, arXiv:2411.09519v3 (2024), Sections 2.2–2.3, eqs. (2.2)–(2.4) and (2.6). -/
noncomputable def adaptiveField (r ε : ℝ) (π : ℝ → ℝ) : ℝ → ℝ :=
  fitnessGradient fun Q P => payoff r π P (ε * P + (1 - ε) * Q)

/-- **Infection-risk function of the vaccination game.** `IsRiskFunction π pstar` holds when `π` is
non-increasing on `[0, 1]`, `π 0 = 1`, `π p = 0` for every `p ∈ [pstar, 1]`, and `pstar ≤ 1`;
`pstar` stands for the herd-immunity threshold `p*`, and the definition does not ask that `π > 0`
on `[0, pstar)`. Smoothness of `π` is not part of the definition.

Source: N. A. Balabanova and M. H. Duong, *Adaptive dynamics for individual payoff game-theoretic
models of vaccination*, arXiv:2411.09519v3 (2024), Section 3, assumptions 3–5 on `π`, with
`π(p) = 0` also at `p = p*`, and `p* ≤ 1`, which the source allows ("can be raised to 1");
assumption 1 (`π` smooth) is left to the results that use it, and assumption 2
(`0 < π(p) < 1` on `[0, 1]`) is not assumed. -/
structure IsRiskFunction (π : ℝ → ℝ) (pstar : ℝ) : Prop where
  antitoneOn : AntitoneOn π (Icc 0 1)
  map_zero : π 0 = 1
  eq_zero_of_mem : ∀ p ∈ Icc pstar 1, π p = 0
  pstar_le_one : pstar ≤ 1

variable {r ε pstar : ℝ} {π : ℝ → ℝ}

/-! ### Zeros of a real function with nonzero derivative -/

-- Proof-only: let `F₀` and `B` be `C¹` with `F₀ c = 0` and `F₀'(c) > 0`. For every `δ₀ > 0` there
-- are `δ ∈ (0, δ₀]` and `η > 0` such that, for `|μ| < η`, `F₀ - μ B` has exactly one zero in
-- `(c - δ, c + δ)` and a positive derivative there.
private theorem persistence_pos {F₀ B : ℝ → ℝ} {c δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hF : ContDiff ℝ 1 F₀)
    (hB : ContDiff ℝ 1 B) (h0 : F₀ c = 0) (h1 : 0 < deriv F₀ c) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ η > 0, ∀ μ, |μ| < η →
      (∃! x, x ∈ Ioo (c - δ) (c + δ) ∧ F₀ x - μ * B x = 0) ∧
      ∀ x ∈ Ioo (c - δ) (c + δ), 0 < deriv (fun y => F₀ y - μ * B y) x := by
  set d := deriv F₀ c with hd
  have hFd := hF.differentiable one_ne_zero
  have hBd := hB.differentiable one_ne_zero
  have hderiv : ∀ μ x, HasDerivAt (fun y => F₀ y - μ * B y) (deriv F₀ x - μ * deriv B x) x :=
    fun μ x => (hFd x).hasDerivAt.sub ((hBd x).hasDerivAt.const_mul μ)
  -- Near `c`, `F₀' > d / 2` and `|B'| ≤ M`.
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousAt_iff.1 (hF.continuous_deriv le_rfl).continuousAt
    (d / 2) (by linarith)
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.continuousAt_iff.1 (hB.continuous_deriv le_rfl).continuousAt
    1 one_pos
  set M := |deriv B c| + 1 with hM
  have hMpos : 0 < M := by positivity
  have hBM : ∀ x, dist x c < δ₂ → |deriv B x| ≤ M := fun x hx => by
    have := hδ₂' hx
    rw [Real.dist_eq] at this
    have := abs_sub_abs_le_abs_sub (deriv B x) (deriv B c)
    linarith
  set δ := min δ₀ (min δ₁ δ₂ / 2) with hδdef
  have hδpos : 0 < δ := lt_min hδ₀ (by positivity)
  have hδle : δ ≤ min δ₁ δ₂ / 2 := min_le_right _ _
  have hball : ∀ x ∈ Icc (c - δ) (c + δ), dist x c < δ₁ ∧ dist x c < δ₂ := fun x hx => by
    have h1 : |x - c| ≤ δ := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 : min δ₁ δ₂ / 2 < min δ₁ δ₂ := by have := lt_min hδ₁ hδ₂; linarith
    rw [Real.dist_eq]
    exact ⟨by linarith [min_le_left δ₁ δ₂], by linarith [min_le_right δ₁ δ₂]⟩
  -- For `|μ| < d / (4 M)`, the derivative of `F₀ - μ B` exceeds `d / 4` on `[c - δ, c + δ]`.
  have hpos : ∀ μ, |μ| < d / (4 * M) → ∀ x ∈ Icc (c - δ) (c + δ),
      d / 4 < deriv F₀ x - μ * deriv B x := by
    intro μ hμ x hx
    have h1 := hδ₁' (hball x hx).1
    rw [Real.dist_eq, abs_lt] at h1
    have h2 := hBM x (hball x hx).2
    have h3 : |μ * deriv B x| ≤ |μ| * M := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg μ)
    have h4 : |μ| * M < d / 4 := by
      rw [lt_div_iff₀ (by positivity)] at hμ; nlinarith
    have h5 := neg_abs_le (μ * deriv B x)
    have h6 := le_abs_self (μ * deriv B x)
    linarith [h1.1]
  have hstrict : ∀ μ, |μ| < d / (4 * M) →
      StrictMonoOn (fun y => F₀ y - μ * B y) (Icc (c - δ) (c + δ)) := fun μ hμ =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ => (hderiv μ x).continuousAt.continuousWithinAt) fun x hx => by
        rw [interior_Icc] at hx
        rw [(hderiv μ x).deriv]
        have := hpos μ hμ x (Ioo_subset_Icc_self hx)
        linarith
  have hd4 : 0 < d / (4 * M) := by positivity
  have hF0 := hstrict 0 (by rw [abs_zero]; exact hd4)
  have hlo : F₀ (c - δ) < 0 := by
    have := hF0 ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith : c - δ < c)
    simpa [h0] using this
  have hhi : 0 < F₀ (c + δ) := by
    have := hF0 ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : c < c + δ)
    simpa [h0] using this
  -- `η` also keeps the signs of `F₀ - μ B` at `c ± δ`.
  set K := max |B (c - δ)| |B (c + δ)| + 1 with hK
  have hKpos : 0 < K := by positivity
  set η := min (d / (4 * M)) (min (-F₀ (c - δ)) (F₀ (c + δ)) / K) with hη
  have hηpos : 0 < η := lt_min hd4 (div_pos (lt_min (by linarith) hhi) hKpos)
  refine ⟨δ, hδpos, min_le_left _ _, η, hηpos, fun μ hμ => ?_⟩
  have hμ1 : |μ| < d / (4 * M) := hμ.trans_le (min_le_left _ _)
  have hμ2 : |μ| * K < min (-F₀ (c - δ)) (F₀ (c + δ)) := by
    have := hμ.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ hKpos] at this
  have hBlo : |μ * B (c - δ)| < -F₀ (c - δ) := by
    rw [abs_mul]
    calc |μ| * |B (c - δ)| ≤ |μ| * K :=
          mul_le_mul_of_nonneg_left (by linarith [le_max_left |B (c - δ)| |B (c + δ)|])
            (abs_nonneg μ)
      _ < _ := hμ2.trans_le (min_le_left _ _)
  have hBhi : |μ * B (c + δ)| < F₀ (c + δ) := by
    rw [abs_mul]
    calc |μ| * |B (c + δ)| ≤ |μ| * K :=
          mul_le_mul_of_nonneg_left (by linarith [le_max_right |B (c - δ)| |B (c + δ)|])
            (abs_nonneg μ)
      _ < _ := hμ2.trans_le (min_le_right _ _)
  have hlo' : F₀ (c - δ) - μ * B (c - δ) < 0 := by linarith [neg_abs_le (μ * B (c - δ))]
  have hhi' : 0 < F₀ (c + δ) - μ * B (c + δ) := by linarith [le_abs_self (μ * B (c + δ))]
  have hcont : ContinuousOn (fun y => F₀ y - μ * B y) (Icc (c - δ) (c + δ)) :=
    fun x _ => (hderiv μ x).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo (by linarith) hcont ⟨hlo', hhi'⟩
  refine ⟨⟨x, ⟨hx, hx0⟩, fun y hy => ?_⟩, fun y hy => ?_⟩
  · exact (hstrict μ hμ1).injOn (Ioo_subset_Icc_self hy.1) (Ioo_subset_Icc_self hx)
      (hy.2.trans hx0.symm)
  · rw [(hderiv μ y).deriv]
    have := hpos μ hμ1 y (Ioo_subset_Icc_self hy)
    linarith

-- Proof-only: let `F₀` and `B` be `C¹` with `F₀ c = 0` and `F₀'(c) ≠ 0`. For every `δ₀ > 0` there
-- are `δ ∈ (0, δ₀]` and `η > 0` such that, for `|μ| < η`, `F₀ - μ B` has exactly one zero in
-- `(c - δ, c + δ)` and a derivative with the sign of `F₀'(c)` there.
private theorem persistence {F₀ B : ℝ → ℝ} {c δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hF : ContDiff ℝ 1 F₀)
    (hB : ContDiff ℝ 1 B) (h0 : F₀ c = 0) (h1 : deriv F₀ c ≠ 0) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ η > 0, ∀ μ, |μ| < η →
      (∃! x, x ∈ Ioo (c - δ) (c + δ) ∧ F₀ x - μ * B x = 0) ∧
      ∀ x ∈ Ioo (c - δ) (c + δ), 0 < deriv (fun y => F₀ y - μ * B y) x * deriv F₀ c := by
  rcases h1.lt_or_gt with hneg | hpos
  · have hneg' : 0 < deriv (fun y => -F₀ y) c := by rw [deriv.fun_neg]; linarith
    obtain ⟨δ, hδ, hδle, η, hη, h⟩ := persistence_pos hδ₀ hF.neg hB.neg (by simp [h0]) hneg'
    refine ⟨δ, hδ, hδle, η, hη, fun μ hμ => ⟨?_, fun x hx => ?_⟩⟩
    · obtain ⟨x, hx, hxu⟩ := (h μ hμ).1
      refine ⟨x, ⟨hx.1, by linarith [hx.2]⟩, fun y hy => hxu y ⟨hy.1, by linarith [hy.2]⟩⟩
    · have := (h μ hμ).2 x hx
      have heq : (fun y => -F₀ y - μ * -B y) = fun y => -(F₀ y - μ * B y) := by
        funext y; ring
      rw [heq, deriv.fun_neg] at this
      nlinarith
  · obtain ⟨δ, hδ, hδle, η, hη, h⟩ := persistence_pos hδ₀ hF hB h0 hpos
    exact ⟨δ, hδ, hδle, η, hη, fun μ hμ => ⟨(h μ hμ).1, fun x hx =>
      mul_pos ((h μ hμ).2 x hx) hpos⟩⟩

-- Proof-only: let `G` be differentiable near `c`, with `sign (G' x) = sign (c - x)` for `x` near
-- `c`. For every `δ₀ > 0` there are `δ ∈ (0, δ₀]` and `η > 0` such that, on `(c - δ, c + δ)`,
-- `G` takes each value in `(G c - η, G c)` exactly twice, once on each side of `c`, takes `G c`
-- only at `c` and takes no value in `(G c, G c + η)`, and `G' > 0` on `(c - δ, c)` and `G' < 0`
-- on `(c, c + δ)`.
private theorem fold_max {G : ℝ → ℝ} {c δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hdiff : ∀ᶠ x in 𝓝 c, DifferentiableAt ℝ G x)
    (hsign : ∀ᶠ x in 𝓝 c, SignType.sign (deriv G x) = SignType.sign (c - x)) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ η > 0,
      (∀ μ ∈ Ioo (G c - η) (G c), ∃ a ∈ Ioo (c - δ) c, ∃ b ∈ Ioo c (c + δ),
        {x ∈ Ioo (c - δ) (c + δ) | G x = μ} = {a, b}) ∧
      {x ∈ Ioo (c - δ) (c + δ) | G x = G c} = {c} ∧
      (∀ μ ∈ Ioo (G c) (G c + η), {x ∈ Ioo (c - δ) (c + δ) | G x = μ} = ∅) ∧
      (∀ x ∈ Ioo (c - δ) c, 0 < deriv G x) ∧ ∀ x ∈ Ioo c (c + δ), deriv G x < 0 := by
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.eventually_nhds_iff.1 (hdiff.and hsign)
  set δ := min δ₀ (δ₁ / 2) with hδdef
  have hδpos : 0 < δ := lt_min hδ₀ (by positivity)
  have hδle : δ ≤ δ₁ / 2 := min_le_right _ _
  have hin : ∀ x ∈ Icc (c - δ) (c + δ), dist x c < δ₁ := fun x hx => by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  have hdG : ∀ x ∈ Icc (c - δ) (c + δ), DifferentiableAt ℝ G x := fun x hx => (hδ₁' (hin x hx)).1
  have hcont : ContinuousOn G (Icc (c - δ) (c + δ)) :=
    fun x hx => (hdG x hx).continuousAt.continuousWithinAt
  have hleft : ∀ x ∈ Ioo (c - δ) c, 0 < deriv G x := fun x hx => by
    have := (hδ₁' (hin x ⟨hx.1.le, by linarith [hx.2]⟩)).2
    rwa [sign_pos (sub_pos.2 hx.2), sign_eq_one_iff] at this
  have hright : ∀ x ∈ Ioo c (c + δ), deriv G x < 0 := fun x hx => by
    have := (hδ₁' (hin x ⟨by linarith [hx.1], hx.2.le⟩)).2
    rwa [sign_neg (sub_neg.2 hx.1), sign_eq_neg_one_iff] at this
  have hmono : StrictMonoOn G (Icc (c - δ) c) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hcont.mono (Icc_subset_Icc le_rfl (by linarith))) fun x hx => by
        rw [interior_Icc] at hx; exact hleft x hx
  have hanti : StrictAntiOn G (Icc c (c + δ)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hcont.mono (Icc_subset_Icc (by linarith) le_rfl)) fun x hx => by
        rw [interior_Icc] at hx; exact hright x hx
  have hlo : G (c - δ) < G c := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hhi : G (c + δ) < G c := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  -- `G ≤ G c` on the interval, with equality only at `c`.
  have hle : ∀ x ∈ Ioo (c - δ) (c + δ), G x ≤ G c ∧ (x ≠ c → G x < G c) := fun x hx => by
    rcases lt_trichotomy x c with h | h | h
    · have := hmono ⟨hx.1.le, h.le⟩ ⟨by linarith, le_rfl⟩ h
      exact ⟨this.le, fun _ => this⟩
    · exact ⟨h ▸ le_rfl, fun h' => absurd h h'⟩
    · have := hanti ⟨le_rfl, by linarith⟩ ⟨h.le, hx.2.le⟩ h
      exact ⟨this.le, fun _ => this⟩
  set η := G c - max (G (c - δ)) (G (c + δ)) with hη
  have hηpos : 0 < η := by rw [hη, sub_pos]; exact max_lt hlo hhi
  refine ⟨δ, hδpos, min_le_left _ _, η, hηpos, fun μ hμ => ?_, ?_, fun μ hμ => ?_, hleft, hright⟩
  · have hμlo : G (c - δ) < μ := by linarith [hμ.1, le_max_left (G (c - δ)) (G (c + δ))]
    have hμhi : G (c + δ) < μ := by linarith [hμ.1, le_max_right (G (c - δ)) (G (c + δ))]
    obtain ⟨a, ha, haμ⟩ := intermediate_value_Ioo (by linarith)
      (hcont.mono (Icc_subset_Icc le_rfl (by linarith))) ⟨hμlo, hμ.2⟩
    obtain ⟨b, hb, hbμ⟩ := intermediate_value_Ioo' (by linarith)
      (hcont.mono (Icc_subset_Icc (by linarith) le_rfl)) ⟨hμhi, hμ.2⟩
    refine ⟨a, ha, b, hb, Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · rcases lt_trichotomy x c with h | h | h
      · exact Or.inl (hmono.injOn ⟨hx.1.1.le, h.le⟩ ⟨ha.1.le, ha.2.le⟩ (hx.2.trans haμ.symm))
      · rw [h] at hx; exact absurd hx.2 (ne_of_gt hμ.2)
      · exact Or.inr (hanti.injOn ⟨h.le, hx.1.2.le⟩ ⟨hb.1.le, hb.2.le⟩ (hx.2.trans hbμ.symm))
    · rcases hx with h | h
      · rw [h]; exact ⟨⟨ha.1, by linarith [ha.2]⟩, haμ⟩
      · rw [h]; exact ⟨⟨by linarith [hb.1], hb.2⟩, hbμ⟩
  · refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · by_contra hne
      exact absurd hx.2 ((hle x hx.1).2 hne).ne
    · rw [hx]; exact ⟨⟨by linarith, by linarith⟩, rfl⟩
  · refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have := (hle x hx.1).1
    rw [hx.2] at this
    linarith [hμ.1]


-- Proof-only: let `F₀` and `B` be `C²` with `F₀ c = 0`, `F₀'(c) = 0` and `F₀''(c) B(c) < 0`. For
-- every `δ₀ > 0` there are `δ ∈ (0, δ₀]` and `η > 0` such that `c` is the only zero of `F₀` in
-- `(c - δ, c + δ)` and, for `0 < |μ| < η`, `F₀ - μ B` has there exactly two zeros, one on each
-- side of `c` and with derivatives of opposite signs, when `μ F₀''(c) B(c) > 0`, and none when
-- `μ F₀''(c) B(c) < 0`.
private theorem saddleNode_neg {F₀ B : ℝ → ℝ} {c δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hF : ContDiff ℝ 2 F₀)
    (hB : ContDiff ℝ 2 B) (h0 : F₀ c = 0) (h1 : deriv F₀ c = 0)
    (hK : deriv (deriv F₀) c * B c < 0) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ η > 0, {x ∈ Ioo (c - δ) (c + δ) | F₀ x = 0} = {c} ∧
      ∀ μ, |μ| < η → μ ≠ 0 →
        (0 < μ * (deriv (deriv F₀) c * B c) → ∃ a ∈ Ioo (c - δ) c, ∃ b ∈ Ioo c (c + δ),
          {x ∈ Ioo (c - δ) (c + δ) | F₀ x - μ * B x = 0} = {a, b} ∧
          deriv (fun y => F₀ y - μ * B y) a * deriv (fun y => F₀ y - μ * B y) b < 0) ∧
        (μ * (deriv (deriv F₀) c * B c) < 0 →
          {x ∈ Ioo (c - δ) (c + δ) | F₀ x - μ * B x = 0} = ∅) := by
  have hBc : B c ≠ 0 := fun h => by rw [h, mul_zero] at hK; exact lt_irrefl _ hK
  have hC2F : ContDiff ℝ (1 + 1) F₀ := hF
  have hC2B : ContDiff ℝ (1 + 1) B := hB
  have hFd := hF.differentiable two_ne_zero
  have hBd := hB.differentiable two_ne_zero
  have hF'd : Differentiable ℝ (deriv F₀) := hC2F.deriv'.differentiable one_ne_zero
  have hB'd : Differentiable ℝ (deriv B) := hC2B.deriv'.differentiable one_ne_zero
  -- `B` keeps the sign of `B c` near `c`.
  have hBev : ∀ᶠ x in 𝓝 c, 0 < B x * B c := by
    have : Tendsto (fun x => B x * B c) (𝓝 c) (𝓝 (B c * B c)) :=
      (hB.continuous.continuousAt.tendsto).mul_const (B c)
    exact this.eventually (lt_mem_nhds (mul_self_pos.2 hBc))
  obtain ⟨δB, hδB, hδB'⟩ := Metric.eventually_nhds_iff.1 hBev
  -- `N = F₀' B - F₀ B'` has a simple zero at `c`, with derivative `F₀''(c) B(c)`.
  set N : ℝ → ℝ := fun x => deriv F₀ x * B x - F₀ x * deriv B x with hN
  have hNder : HasDerivAt N (deriv (deriv F₀) c * B c) c := by
    have := ((hF'd c).hasDerivAt.mul (hBd c).hasDerivAt).sub
      ((hFd c).hasDerivAt.mul (hB'd c).hasDerivAt)
    convert this using 1
    rw [h0, h1]; ring
  have hN0 : N c = 0 := by simp only [hN, h0, h1]; ring
  have hNsign : ∀ᶠ x in 𝓝 c, SignType.sign (N x) = SignType.sign (c - x) :=
    eventually_nhdsWithin_sign_eq_of_deriv_neg (by rw [hNder.deriv]; exact hK) hN0
  -- `G = F₀ / B` has derivative `N / B²` where `B ≠ 0`.
  set G : ℝ → ℝ := fun x => F₀ x / B x with hG
  have hGder : ∀ x, B x ≠ 0 → HasDerivAt G (N x / B x ^ 2) x := fun x hx =>
    (hFd x).hasDerivAt.div (hBd x).hasDerivAt hx
  have hBne : ∀ᶠ x in 𝓝 c, B x ≠ 0 := hBev.mono fun x hx h => by rw [h, zero_mul] at hx; linarith
  have hdiff : ∀ᶠ x in 𝓝 c, DifferentiableAt ℝ G x :=
    hBne.mono fun x hx => (hGder x hx).differentiableAt
  have hsign : ∀ᶠ x in 𝓝 c, SignType.sign (deriv G x) = SignType.sign (c - x) := by
    filter_upwards [hBne, hNsign] with x hx hx'
    rw [(hGder x hx).deriv, ← hx']
    have hpow : 0 < B x ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hx))
    rcases lt_trichotomy (N x) 0 with h | h | h
    · rw [sign_neg h, sign_neg (div_neg_of_neg_of_pos h hpow)]
    · rw [h, zero_div]
    · rw [sign_pos h, sign_pos (div_pos h hpow)]
  obtain ⟨δ, hδ, hδle, η, hη, hpair, hsingle, hnone, hleft, hright⟩ :=
    fold_max (lt_min hδ₀ hδB) hdiff hsign
  have hδle₀ : δ ≤ δ₀ := hδle.trans (min_le_left _ _)
  have hBU : ∀ x ∈ Ioo (c - δ) (c + δ), 0 < B x * B c := fun x hx => hδB' (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hδle.trans (min_le_right δ₀ δB)])
  have hBU' : ∀ x ∈ Ioo (c - δ) (c + δ), B x ≠ 0 := fun x hx h => by
    have := hBU x hx; rw [h, zero_mul] at this; exact lt_irrefl _ this
  have hGc : G c = 0 := by simp only [hG, h0, zero_div]
  -- On the interval, the zeros of `F₀ - μ B` are the solutions of `G = μ`.
  have hzero : ∀ μ, {x ∈ Ioo (c - δ) (c + δ) | F₀ x - μ * B x = 0} =
      {x ∈ Ioo (c - δ) (c + δ) | G x = μ} := fun μ => Set.ext fun x => by
    refine ⟨fun hx => ⟨hx.1, ?_⟩, fun hx => ⟨hx.1, ?_⟩⟩
    · simp only [hG]; rw [div_eq_iff (hBU' x hx.1)]; linarith [hx.2]
    · have := hx.2; simp only [hG] at this; rw [div_eq_iff (hBU' x hx.1)] at this; linarith
  -- At a zero of `F₀ - μ B`, the derivative times `B` is `N`.
  have hderN : ∀ μ x, F₀ x - μ * B x = 0 →
      deriv (fun y => F₀ y - μ * B y) x * B x = N x := fun μ x hx => by
    have hh : HasDerivAt (fun y => F₀ y - μ * B y) (deriv F₀ x - μ * deriv B x) x :=
      (hFd x).hasDerivAt.sub ((hBd x).hasDerivAt.const_mul μ)
    rw [hh.deriv]
    simp only [hN]
    have : F₀ x = μ * B x := by linarith
    rw [this]; ring
  have hNleft : ∀ x ∈ Ioo (c - δ) c, 0 < N x := fun x hx => by
    have h := hleft x hx
    rw [(hGder x (hBU' x ⟨hx.1, by linarith [hx.2]⟩)).deriv] at h
    have hpow : 0 < B x ^ 2 := by
      have := hBU' x ⟨hx.1, by linarith [hx.2]⟩
      exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 this))
    by_contra hc
    push Not at hc
    exact absurd h (not_lt.2 (div_nonpos_of_nonpos_of_nonneg hc hpow.le))
  have hNright : ∀ x ∈ Ioo c (c + δ), N x < 0 := fun x hx => by
    have h := hright x hx
    rw [(hGder x (hBU' x ⟨by linarith [hx.1], hx.2⟩)).deriv] at h
    have hpow : 0 < B x ^ 2 := by
      have := hBU' x ⟨by linarith [hx.1], hx.2⟩
      exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 this))
    by_contra hc
    push Not at hc
    exact absurd h (not_lt.2 (div_nonneg hc hpow.le))
  refine ⟨δ, hδ, hδle₀, η, hη, ?_, fun μ hμ hμ0 => ⟨fun hpos => ?_, fun hneg => ?_⟩⟩
  · have h := hzero 0
    simp only [zero_mul, sub_zero] at h
    rw [h]
    exact hGc ▸ hsingle
  · -- `μ < 0`: two zeros.
    have hμneg : μ < 0 := by
      by_contra h; push Not at h; nlinarith
    have hμmem : μ ∈ Ioo (G c - η) (G c) := by
      rw [hGc]; constructor <;> [linarith [neg_abs_le μ]; exact hμneg]
    obtain ⟨a, ha, b, hb, hab⟩ := hpair μ hμmem
    refine ⟨a, ha, b, hb, by rw [hzero, hab], ?_⟩
    have haz : F₀ a - μ * B a = 0 := by
      have : a ∈ {x ∈ Ioo (c - δ) (c + δ) | F₀ x - μ * B x = 0} := by
        rw [hzero, hab]; exact Or.inl rfl
      exact this.2
    have hbz : F₀ b - μ * B b = 0 := by
      have : b ∈ {x ∈ Ioo (c - δ) (c + δ) | F₀ x - μ * B x = 0} := by
        rw [hzero, hab]; exact Or.inr rfl
      exact this.2
    have hNa := hNleft a ha
    have hNb := hNright b hb
    have hBa := hBU a ⟨ha.1, by linarith [ha.2]⟩
    have hBb := hBU b ⟨by linarith [hb.1], hb.2⟩
    have hBab : 0 < B a * B b := by
      have := mul_pos hBa hBb
      have hc2 : 0 < B c * B c := mul_self_pos.2 hBc
      nlinarith
    have hprod := hderN μ a haz
    have hprod' := hderN μ b hbz
    by_contra hcon
    push Not at hcon
    have := mul_nonneg hcon hBab.le
    nlinarith [mul_neg_of_pos_of_neg hNa hNb]
  · -- `μ > 0`: no zero.
    have hμpos : 0 < μ := by
      by_contra h; push Not at h
      have := lt_of_le_of_ne h hμ0
      nlinarith
    rw [hzero]
    exact hnone μ ⟨by rw [hGc]; exact hμpos, by rw [hGc]; linarith [le_abs_self μ]⟩

-- Proof-only: let `F₀` and `B` be `C²` with `F₀ c = 0`, `F₀'(c) = 0`, `F₀''(c) ≠ 0` and `B c ≠ 0`.
-- For every `δ₀ > 0` there are `δ ∈ (0, δ₀]` and `η > 0` such that `c` is the only zero of `F₀`
-- in `(c - δ, c + δ)` and, for `0 < |μ| < η`, `F₀ - μ B` has there exactly two zeros, one on each
-- side of `c` and with derivatives of opposite signs, when `μ F₀''(c) B(c) > 0`, and none when
-- `μ F₀''(c) B(c) < 0`.
private theorem saddleNode {F₀ B : ℝ → ℝ} {c δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hF : ContDiff ℝ 2 F₀)
    (hB : ContDiff ℝ 2 B) (h0 : F₀ c = 0) (h1 : deriv F₀ c = 0) (h2 : deriv (deriv F₀) c ≠ 0)
    (hBc : B c ≠ 0) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ η > 0, {x ∈ Ioo (c - δ) (c + δ) | F₀ x = 0} = {c} ∧
      ∀ μ, |μ| < η → μ ≠ 0 →
        (0 < μ * (deriv (deriv F₀) c * B c) → ∃ a ∈ Ioo (c - δ) c, ∃ b ∈ Ioo c (c + δ),
          {x ∈ Ioo (c - δ) (c + δ) | F₀ x - μ * B x = 0} = {a, b} ∧
          deriv (fun y => F₀ y - μ * B y) a * deriv (fun y => F₀ y - μ * B y) b < 0) ∧
        (μ * (deriv (deriv F₀) c * B c) < 0 →
          {x ∈ Ioo (c - δ) (c + δ) | F₀ x - μ * B x = 0} = ∅) := by
  rcases (mul_ne_zero h2 hBc).lt_or_gt with hK | hK
  · exact saddleNode_neg hδ₀ hF hB h0 h1 hK
  have hd1 : deriv (fun y => -F₀ y) = fun y => -deriv F₀ y := funext fun y => deriv.fun_neg
  have hd2 : deriv (deriv fun y => -F₀ y) c = -deriv (deriv F₀) c := by rw [hd1, deriv.fun_neg]
  obtain ⟨δ, hδ, hδle, η, hη, hsingle, h⟩ :=
    saddleNode_neg (F₀ := fun y => -F₀ y) (c := c) hδ₀ hF.neg hB (by simp [h0])
      (by rw [hd1]; simp [h1]) (by rw [hd2]; linarith)
  have hset : ∀ μ, {x ∈ Ioo (c - δ) (c + δ) | -F₀ x - -μ * B x = 0} =
      {x ∈ Ioo (c - δ) (c + δ) | F₀ x - μ * B x = 0} := fun μ =>
    Set.ext fun x => and_congr_right fun _ => by constructor <;> intro h <;> linarith
  refine ⟨δ, hδ, hδle, η, hη, ?_, fun μ hμ hμ0 => ⟨fun hpos => ?_, fun hneg => ?_⟩⟩
  · rw [← hsingle]
    exact Set.ext fun x => and_congr_right fun _ => neg_eq_zero.symm
  · obtain ⟨a, ha, b, hb, hab, hprod⟩ := (h (-μ) (by rwa [abs_neg]) (neg_ne_zero.2 hμ0)).1
      (by rw [hd2]; nlinarith)
    refine ⟨a, ha, b, hb, by rw [← hset, hab], ?_⟩
    have heq : (fun y => -F₀ y - -μ * B y) = fun y => -(F₀ y - μ * B y) := funext fun y => by ring
    rw [heq, deriv.fun_neg, deriv.fun_neg] at hprod
    linarith
  · rw [← hset]
    exact (h (-μ) (by rwa [abs_neg]) (neg_ne_zero.2 hμ0)).2 (by rw [hd2]; nlinarith)

-- Proof-only: at a zero `x` of `f` with `f'(x) ≠ 0`, for some `δ > 0`, every `y ≠ x` with
-- `|y - x| < δ` has `f y ≠ 0`, with `f y > 0` for `y < x` exactly when `f'(x) < 0` and `f y > 0`
-- for `y > x` exactly when `f'(x) > 0`.
private theorem exists_sign_near {f : ℝ → ℝ} {x : ℝ} (h0 : f x = 0) (hne : deriv f x ≠ 0) :
    ∃ δ > 0, ∀ y, |y - x| < δ →
      (y < x → f y ≠ 0 ∧ (0 < f y ↔ deriv f x < 0)) ∧
      (x < y → f y ≠ 0 ∧ (0 < f y ↔ 0 < deriv f x)) := by
  rcases hne.lt_or_gt with hneg | hpos
  · obtain ⟨δ, hδ, hball⟩ :=
      Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_sign_eq_of_deriv_neg hneg h0)
    refine ⟨δ, hδ, fun y hy => ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
    · have hs := hball (show dist y x < δ by rwa [Real.dist_eq])
      rw [sign_pos (sub_pos.2 hlt), sign_eq_one_iff] at hs
      exact ⟨hs.ne', iff_of_true hs hneg⟩
    · have hs := hball (show dist y x < δ by rwa [Real.dist_eq])
      rw [sign_neg (sub_neg.2 hlt), sign_eq_neg_one_iff] at hs
      exact ⟨hs.ne, iff_of_false (not_lt.2 hs.le) (not_lt.2 hneg.le)⟩
  · obtain ⟨δ, hδ, hball⟩ :=
      Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_sign_eq_of_deriv_pos hpos h0)
    refine ⟨δ, hδ, fun y hy => ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
    · have hs := hball (show dist y x < δ by rwa [Real.dist_eq])
      rw [sign_neg (sub_neg.2 hlt), sign_eq_neg_one_iff] at hs
      exact ⟨hs.ne, iff_of_false (not_lt.2 hs.le) (not_lt.2 hpos.le)⟩
    · have hs := hball (show dist y x < δ by rwa [Real.dist_eq])
      rw [sign_pos (sub_pos.2 hlt), sign_eq_one_iff] at hs
      exact ⟨hs.ne', iff_of_true hs hpos⟩

-- Proof-only: if `f` is continuous on `[a, b]` and `f'` is nonzero at each zero of `f` in `[a, b]`,
-- then `f` has finitely many zeros in `[a, b]`.
private theorem finite_zeros {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Icc a b, f x = 0 → deriv f x ≠ 0) : {x ∈ Icc a b | f x = 0}.Finite := by
  have hclosed : IsClosed {x ∈ Icc a b | f x = 0} :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcpt : IsCompact {x ∈ Icc a b | f x = 0} :=
    isCompact_Icc.of_isClosed_subset hclosed fun x hx => hx.1
  refine hcpt.finite (isDiscrete_iff_nhdsNE.2 fun x hx => ?_)
  have hne := hd x hx.1 hx.2
  have hev : ∀ᶠ z in 𝓝[≠] x, f z ≠ 0 :=
    (differentiableAt_of_deriv_ne_zero hne).hasDerivAt.eventually_ne hne
  rw [inf_principal_eq_bot]
  filter_upwards [hev] with z hz hzZ
  exact hz hzZ.2

-- Proof-only: for `a ≤ b`, let `f` be continuous on `[a, b]` with `f a > 0` and `f b < 0`, and
-- let `f'` be nonzero at each zero of `f` in `[a, b]`. Then `f` has finitely many zeros in
-- `[a, b]`, an odd number of them, and `f'` is negative at such a zero exactly when an even
-- number of zeros lie below it.
private theorem parity_of_simple_zeros {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : 0 < f a) (hb : f b < 0)
    (hd : ∀ x ∈ Icc a b, f x = 0 → deriv f x ≠ 0) :
    {x ∈ Icc a b | f x = 0}.Finite ∧ Odd {x ∈ Icc a b | f x = 0}.ncard ∧
      ∀ x ∈ Icc a b, f x = 0 →
        (deriv f x < 0 ↔ Even {y ∈ Icc a b | f y = 0 ∧ y < x}.ncard) := by
  set Z := {x ∈ Icc a b | f x = 0} with hZ
  -- `Z` is finite: it is compact and each of its points is isolated.
  have hZfin : Z.Finite := finite_zeros hf hd
  -- `N x` is the set of zeros below `x`.
  have hNsub : ∀ x, {y ∈ Icc a b | f y = 0 ∧ y < x} ⊆ Z := fun x y hy => ⟨hy.1, hy.2.1⟩
  have hNfin : ∀ x, {y ∈ Icc a b | f y = 0 ∧ y < x}.Finite := fun x => hZfin.subset (hNsub x)
  -- Without a zero in between, `f` keeps its sign.
  have hsame : ∀ s t, a ≤ s → s < t → t ≤ b → (∀ c ∈ Ioo s t, f c ≠ 0) → f s ≠ 0 →
      f t ≠ 0 → (0 < f s ↔ 0 < f t) := by
    intro s t hs hst ht hnz hs0 ht0
    have hcont : ContinuousOn f (Icc s t) := hf.mono (Icc_subset_Icc hs ht)
    constructor
    · intro hpos
      by_contra hneg
      have hneg' : f t < 0 := lt_of_le_of_ne (not_lt.1 hneg) ht0
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo' hst.le hcont ⟨hneg', hpos⟩
      exact hnz c hc hc0
    · intro hpos
      by_contra hneg
      have hneg' : f s < 0 := lt_of_le_of_ne (not_lt.1 hneg) hs0
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo hst.le hcont ⟨hneg', hpos⟩
      exact hnz c hc hc0
  have ha0 : a ∉ Z := fun h => ha.ne' h.2
  -- Just left of a zero `z`, beyond every smaller zero, `f` has the sign of `-f'(z)`.
  have hleft : ∀ z ∈ Z, ∃ y ∈ Icc a b, y < z ∧ f y ≠ 0 ∧ (0 < f y ↔ deriv f z < 0) ∧
      {w ∈ Icc a b | f w = 0 ∧ w < y} = {w ∈ Icc a b | f w = 0 ∧ w < z} := by
    intro z hz
    have haz : a < z := lt_of_le_of_ne hz.1.1 fun h => ha0 (h ▸ hz)
    obtain ⟨δ, hδ, hsign⟩ := exists_sign_near hz.2 (hd z hz.1 hz.2)
    -- `m` is at least `a` and every zero below `z`.
    obtain ⟨m, ham, hmz, hm⟩ : ∃ m, a ≤ m ∧ m < z ∧
        ∀ w ∈ {w ∈ Icc a b | f w = 0 ∧ w < z}, w ≤ m := by
      rcases ({w ∈ Icc a b | f w = 0 ∧ w < z} : Set ℝ).eq_empty_or_nonempty with he | hne
      · exact ⟨a, le_rfl, haz, fun w hw => by rw [he] at hw; exact hw.elim⟩
      · obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ id (hNfin z) hne
        exact ⟨m, hm.1.1, hm.2.2, hmax⟩
    set c := max (z - δ) m with hc
    have hcz : c < z := max_lt (by linarith) hmz
    refine ⟨(c + z) / 2, ⟨by linarith [le_max_right (z - δ) m], by linarith [hz.1.2]⟩,
      by linarith, ?_⟩
    have hy : |(c + z) / 2 - z| < δ := by
      rw [abs_lt]; constructor <;> linarith [le_max_left (z - δ) m]
    obtain ⟨hy0, hyiff⟩ := (hsign _ hy).1 (by linarith)
    refine ⟨hy0, hyiff, Set.ext fun w => ⟨fun hw => ⟨hw.1, hw.2.1, by linarith [hw.2.2]⟩,
      fun hw => ⟨hw.1, hw.2.1, ?_⟩⟩⟩
    have := hm w hw
    linarith [le_max_right (z - δ) m]
  -- The sign of `f` off its zeros is fixed by the parity of the number of zeros below.
  have hclaim : ∀ n : ℕ, ∀ x ∈ Icc a b, f x ≠ 0 →
      {y ∈ Icc a b | f y = 0 ∧ y < x}.ncard = n → (0 < f x ↔ Even n) := by
    intro n
    induction n with
    | zero =>
      intro x hx hx0 hn
      have hempty := (Set.ncard_eq_zero (hNfin x)).1 hn
      refine iff_of_true ?_ ⟨0, rfl⟩
      by_contra hneg
      have hneg' : f x < 0 := lt_of_le_of_ne (not_lt.1 hneg) hx0
      have hax : a < x := lt_of_le_of_ne hx.1 fun h => by rw [← h] at hneg'; linarith
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo' hax.le (hf.mono (Icc_subset_Icc le_rfl hx.2))
        ⟨hneg', ha⟩
      have : c ∈ {y ∈ Icc a b | f y = 0 ∧ y < x} :=
        ⟨⟨hc.1.le, hc.2.le.trans hx.2⟩, hc0, hc.2⟩
      rw [hempty] at this
      exact this
    | succ n ih =>
      intro x hx hx0 hn
      have hne : ({y ∈ Icc a b | f y = 0 ∧ y < x} : Set ℝ).Nonempty := by
        rw [← Set.ncard_pos (hNfin x), hn]; exact Nat.succ_pos n
      obtain ⟨z, hz, hzmax⟩ := Set.exists_max_image _ id (hNfin x) hne
      have hzZ : z ∈ Z := ⟨hz.1, hz.2.1⟩
      obtain ⟨y, hy, hyz, hy0, hyiff, hNy⟩ := hleft z hzZ
      -- The zeros below `x` are `z` and those below `z`.
      have hNx : {w ∈ Icc a b | f w = 0 ∧ w < x} =
          insert z {w ∈ Icc a b | f w = 0 ∧ w < z} := by
        ext w
        refine ⟨fun hw => ?_, fun hw => ?_⟩
        · rcases (hzmax w hw).lt_or_eq with h | h
          · exact Or.inr ⟨hw.1, hw.2.1, h⟩
          · exact Or.inl h
        · rcases hw with h | h
          · rw [h]; exact hz
          · exact ⟨h.1, h.2.1, h.2.2.trans hz.2.2⟩
      have hzN : z ∉ {w ∈ Icc a b | f w = 0 ∧ w < z} := fun h => lt_irrefl z h.2.2
      have hcard : {w ∈ Icc a b | f w = 0 ∧ w < z}.ncard = n := by
        rw [hNx, Set.ncard_insert_of_notMem hzN (hNfin z)] at hn
        exact Nat.succ.inj hn
      have hiy := ih y hy hy0 (by rw [hNy, hcard])
      -- Right of `z` and up to `x`, `f` has the sign of `f'(z)`.
      obtain ⟨δ, hδ, hsign⟩ := exists_sign_near hzZ.2 (hd z hzZ.1 hzZ.2)
      set t := (z + min (z + δ) x) / 2 with ht
      have hzt : z < t := by
        have : z < min (z + δ) x := lt_min (by linarith) hz.2.2
        linarith
      have htx : t < x := by
        have := min_le_right (z + δ) x
        have : z < min (z + δ) x := lt_min (by linarith) hz.2.2
        linarith
      have htδ : |t - z| < δ := by
        rw [abs_lt]; constructor
        · linarith
        · have := min_le_left (z + δ) x
          linarith
      obtain ⟨ht0, htiff⟩ := (hsign t htδ).2 hzt
      have hnz : ∀ c ∈ Ioo t x, f c ≠ 0 := fun c hc hc0 => by
        have hcN : c ∈ {y ∈ Icc a b | f y = 0 ∧ y < x} :=
          ⟨⟨hz.1.1.trans (hzt.trans hc.1).le, hc.2.le.trans hx.2⟩, hc0, hc.2⟩
        have := hzmax c hcN
        simp only [id] at this
        linarith [hc.1]
      have htx' := hsame t x (hz.1.1.trans hzt.le) htx hx.2 hnz ht0 hx0
      rw [← htx', htiff, Nat.even_add_one, ← hiy, hyiff]
      constructor
      · intro h h'; exact lt_asymm h h'
      · intro h
        rcases (hd z hzZ.1 hzZ.2).lt_or_gt with h' | h'
        · exact absurd h' h
        · exact h'
  refine ⟨hZfin, ?_, fun x hx hx0 => ?_⟩
  · -- All zeros lie below `b`.
    have hNb : {y ∈ Icc a b | f y = 0 ∧ y < b} = Z := by
      ext y
      refine ⟨fun hy => ⟨hy.1, hy.2.1⟩, fun hy => ⟨hy.1, hy.2, lt_of_le_of_ne hy.1.2 ?_⟩⟩
      rintro rfl
      exact hb.ne hy.2
    have := hclaim _ b ⟨hab, le_rfl⟩ hb.ne rfl
    rw [hNb] at this
    rw [← Nat.not_even_iff_odd, ← this]
    exact not_lt.2 hb.le
  · obtain ⟨y, hy, -, hy0, hyiff, hNy⟩ := hleft x ⟨hx, hx0⟩
    rw [← hyiff, ← hNy]
    exact hclaim _ y hy hy0 rfl

-- Proof-only: let `F₀` and `B` be `C¹`, with `F₀ 0 ≠ 0`, `F₀ 1 ≠ 0` and `F₀' ≠ 0` at each zero of
-- `F₀` in `[0, 1]`. Then there is `η > 0` such that, for every real `μ` with `|μ| < η`, `F₀ - μ B`
-- has a nonzero derivative at each of its zeros in `[0, 1]` and as many zeros in `[0, 1]` as `F₀`.
private theorem global_persistence {F₀ B : ℝ → ℝ} (hF : ContDiff ℝ 1 F₀) (hB : ContDiff ℝ 1 B)
    (ha : F₀ 0 ≠ 0) (hb : F₀ 1 ≠ 0)
    (hnd : ∀ x ∈ Icc (0 : ℝ) 1, F₀ x = 0 → deriv F₀ x ≠ 0) :
    ∃ η > 0, ∀ μ, |μ| < η →
      (∀ x ∈ Icc (0 : ℝ) 1, F₀ x - μ * B x = 0 → deriv (fun y => F₀ y - μ * B y) x ≠ 0) ∧
      {x ∈ Icc (0 : ℝ) 1 | F₀ x - μ * B x = 0}.ncard = {x ∈ Icc (0 : ℝ) 1 | F₀ x = 0}.ncard := by
  set Z := {x ∈ Icc (0 : ℝ) 1 | F₀ x = 0} with hZ
  have hZfin : Z.Finite := finite_zeros hF.continuous.continuousOn hnd
  have hZint : ∀ z ∈ Z, z ∈ Ioo (0 : ℝ) 1 := fun z hz =>
    ⟨lt_of_le_of_ne hz.1.1 fun h => ha (by have := hz.2; rwa [← h] at this),
      lt_of_le_of_ne hz.1.2 fun h => hb (by have := hz.2; rwa [h] at this)⟩
  -- Around each zero `z`: an isolating radius `ρ z`, and the radius `δ z ≤ ρ z / 2` and bound
  -- `η z` of the persistence of `z`, with `(z - δ z, z + δ z) ⊆ (0, 1)`.
  have hdata : ∀ z, ∃ ρ δ η : ℝ, z ∈ Z → 0 < ρ ∧ (∀ y, |y - z| < ρ → y ≠ z → F₀ y ≠ 0) ∧
      0 < δ ∧ δ ≤ ρ / 2 ∧ Ioo (z - δ) (z + δ) ⊆ Ioo 0 1 ∧ 0 < η ∧ ∀ μ, |μ| < η →
        (∃! x, x ∈ Ioo (z - δ) (z + δ) ∧ F₀ x - μ * B x = 0) ∧
        ∀ x ∈ Ioo (z - δ) (z + δ), 0 < deriv (fun y => F₀ y - μ * B y) x * deriv F₀ z := by
    intro z
    by_cases hz : z ∈ Z
    · obtain ⟨ρ, hρ, hsign⟩ := exists_sign_near hz.2 (hnd z hz.1 hz.2)
      have hz' := hZint z hz
      obtain ⟨δ, hδ, hδle, η, hη, h⟩ := persistence
        (lt_min (half_pos hρ) (lt_min hz'.1 (sub_pos.2 hz'.2))) hF hB hz.2 (hnd z hz.1 hz.2)
      have h1 := hδle.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 := hδle.trans ((min_le_right _ _).trans (min_le_right _ _))
      refine ⟨ρ, δ, η, fun _ => ⟨hρ, fun y hy hne => ?_, hδ, hδle.trans (min_le_left _ _),
        fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, hη, h⟩⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ((hsign y hy).1 hlt).1
      · exact ((hsign y hy).2 hgt).1
    · exact ⟨1, 1, 1, fun h => absurd h hz⟩
  choose ρ δ η hdata using hdata
  -- The intervals around distinct zeros are disjoint.
  have hdisj : ∀ z ∈ Z, ∀ z' ∈ Z, ∀ x, x ∈ Ioo (z - δ z) (z + δ z) →
      x ∈ Ioo (z' - δ z') (z' + δ z') → z = z' := by
    intro z hz z' hz' x hx hx'
    by_contra hne
    obtain ⟨-, hρ, -, hδρ, -⟩ := hdata z hz
    obtain ⟨-, hρ', -, hδρ', -⟩ := hdata z' hz'
    have hdist : |z' - z| < δ z + δ z' := by
      rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
    rcases le_total (ρ z') (ρ z) with hle | hle
    · exact hρ z' (by linarith) (Ne.symm hne) hz'.2
    · exact hρ' z (by rw [abs_sub_comm]; linarith) hne hz.2
  -- A common bound `e ≤ η z` for all zeros `z`.
  obtain ⟨e, he, hle⟩ : ∃ e > 0, ∀ z ∈ Z, e ≤ η z := by
    rcases Z.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz => by rw [h] at hz; exact hz.elim⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := Set.exists_min_image Z η hZfin h
      exact ⟨η z₀, (hdata z₀ hz₀).2.2.2.2.2.1, hmin⟩
  -- Off the intervals, `|F₀| ≥ m > 0` on `[0, 1]`, and `|B| ≤ M` on `[0, 1]`.
  set U := ⋃ z ∈ Z, Ioo (z - δ z) (z + δ z) with hU
  have hK : IsCompact (Icc (0 : ℝ) 1 \ U) :=
    isCompact_Icc.diff (isOpen_biUnion fun z _ => isOpen_Ioo)
  have hKne : ∀ x ∈ Icc (0 : ℝ) 1 \ U, F₀ x ≠ 0 := by
    intro x hx h0
    have hδx := (hdata x ⟨hx.1, h0⟩).2.2.1
    exact hx.2 (Set.mem_biUnion (⟨hx.1, h0⟩ : x ∈ Z) ⟨by linarith, by linarith⟩)
  obtain ⟨m, hm, hmK⟩ : ∃ m > 0, ∀ x ∈ Icc (0 : ℝ) 1 \ U, m ≤ |F₀ x| := by
    rcases (Icc (0 : ℝ) 1 \ U).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => by rw [h] at hx; exact hx.elim⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn h
        (continuous_abs.comp hF.continuous).continuousOn
      exact ⟨|F₀ x₀|, abs_pos.2 (hKne x₀ hx₀), fun x hx => hmin hx⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hB.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨min e (m / (|M| + 1)), lt_min he (by positivity), fun μ hμ => ?_⟩
  have hμe : |μ| < e := hμ.trans_le (min_le_left _ _)
  have hμm : |μ| * (|M| + 1) < m := by
    have := hμ.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by positivity)] at this
  -- Every zero of `F₀ - μ B` in `[0, 1]` lies in the interval around some zero of `F₀`.
  have hin : ∀ x ∈ Icc (0 : ℝ) 1, F₀ x - μ * B x = 0 →
      ∃ z ∈ Z, x ∈ Ioo (z - δ z) (z + δ z) := by
    intro x hx h0
    have hxU : x ∈ U := by
      by_contra hxU
      have h1 := hmK x ⟨hx, hxU⟩
      have hBx : |B x| ≤ |M| := by
        have := hM x hx
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_abs_self M)
      have h2 : |μ * B x| ≤ |μ| * |M| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hBx (abs_nonneg μ)
      have h3 : F₀ x = μ * B x := by linarith
      rw [h3] at h1
      nlinarith [abs_nonneg μ]
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 hxU
    exact ⟨z, hz, hxz⟩
  have hex : ∀ z (hz : z ∈ Z), ∃! x, x ∈ Ioo (z - δ z) (z + δ z) ∧ F₀ x - μ * B x = 0 :=
    fun z hz => ((hdata z hz).2.2.2.2.2.2 μ (hμe.trans_le (hle z hz))).1
  refine ⟨fun x hx h0 hzero => ?_, (Set.ncard_congr (fun z hz => (hex z hz).exists.choose)
    (fun z hz => ?_) (fun z z' hz hz' heq => ?_) (fun x hx => ?_)).symm⟩
  · obtain ⟨z, hz, hxz⟩ := hin x hx h0
    have := ((hdata z hz).2.2.2.2.2.2 μ (hμe.trans_le (hle z hz))).2 x hxz
    rw [hzero, zero_mul] at this
    exact lt_irrefl _ this
  · obtain ⟨hxB, hx0⟩ := (hex z hz).exists.choose_spec
    exact ⟨Ioo_subset_Icc_self ((hdata z hz).2.2.2.2.1 hxB), hx0⟩
  · obtain ⟨hxB, -⟩ := (hex z hz).exists.choose_spec
    obtain ⟨hxB', -⟩ := (hex z' hz').exists.choose_spec
    rw [heq] at hxB
    exact hdisj z hz z' hz' _ hxB hxB'
  · obtain ⟨z, hz, hxz⟩ := hin x hx.1 hx.2
    refine ⟨z, hz, ?_⟩
    exact (hex z hz).unique (hex z hz).exists.choose_spec ⟨hxz, hx.2⟩

-- The fitness gradient of the payoff is `π(Q) - r - ε π'(Q) (1 - Q)` wherever `π` is
-- differentiable at `Q`.
theorem adaptiveField_eq (r ε : ℝ) {Q : ℝ} (hπ : DifferentiableAt ℝ π Q) :
    adaptiveField r ε π Q = π Q - r - ε * deriv π Q * (1 - Q) := by
  have hQ : ε * Q + (1 - ε) * Q = Q := by ring
  have hu : HasDerivAt (fun P : ℝ => ε * P + (1 - ε) * Q) ε Q := by
    simpa using ((hasDerivAt_id Q).const_mul ε).add_const ((1 - ε) * Q)
  have hπ' : HasDerivAt π (deriv π Q) (ε * Q + (1 - ε) * Q) := by
    rw [hQ]; exact hπ.hasDerivAt
  have hcomp : HasDerivAt (fun P => π (ε * P + (1 - ε) * Q)) (deriv π Q * ε) Q :=
    hπ'.comp Q hu
  have h1 : HasDerivAt (fun P : ℝ => 1 - P) (-1) Q := by
    simpa using (hasDerivAt_id Q).const_sub 1
  have h : HasDerivAt (fun P => payoff r π P (ε * P + (1 - ε) * Q))
      (-r * 1 - (deriv π Q * ε * (1 - Q) + π (ε * Q + (1 - ε) * Q) * (-1))) Q := by
    unfold payoff
    exact ((hasDerivAt_id Q).const_mul (-r)).sub (hcomp.mul h1)
  change deriv (fun P => payoff r π P (ε * P + (1 - ε) * Q)) Q = _
  rw [h.deriv, hQ]
  ring

-- For a differentiable `π`, the adaptive dynamics field is `P ↦ π(P) - r - ε π'(P) (1 - P)`.
theorem adaptiveField_eq_fun (r ε : ℝ) (hπ : Differentiable ℝ π) :
    adaptiveField r ε π = fun P => π P - r - ε * deriv π P * (1 - P) :=
  funext fun _ => adaptiveField_eq r ε (hπ _)

-- The field is continuous when `π` is `C¹`.
theorem continuous_adaptiveField (r ε : ℝ) (hC : ContDiff ℝ 1 π) :
    Continuous (adaptiveField r ε π) := by
  rw [adaptiveField_eq_fun r ε (hC.differentiable one_ne_zero)]
  have h1 := hC.continuous
  have h2 := hC.continuous_deriv le_rfl
  fun_prop

-- For a `C²` function `π`, the field has derivative `(1 + ε) π'(P) - ε π''(P) (1 - P)` at every
-- real `P`.
theorem hasDerivAt_adaptiveField (r ε : ℝ) (hC : ContDiff ℝ 2 π) (P : ℝ) :
    HasDerivAt (adaptiveField r ε π)
      ((1 + ε) * deriv π P - ε * deriv (deriv π) P * (1 - P)) P := by
  have hC' : ContDiff ℝ (1 + 1) π := hC
  have hd : Differentiable ℝ π := hC.differentiable two_ne_zero
  have hd' : Differentiable ℝ (deriv π) := hC'.deriv'.differentiable one_ne_zero
  rw [adaptiveField_eq_fun r ε hd]
  have h1 : HasDerivAt π (deriv π P) P := (hd P).hasDerivAt
  have h2 : HasDerivAt (deriv π) (deriv (deriv π) P) P := (hd' P).hasDerivAt
  have h3 : HasDerivAt (fun P : ℝ => 1 - P) (-1) P := by
    simpa using (hasDerivAt_id P).const_sub 1
  have h := (h1.sub_const r).sub ((h2.const_mul ε).mul h3)
  convert h using 1
  ring

-- For a `C²` function `π`, the field is `C¹`.
theorem contDiff_one_adaptiveField (r ε : ℝ) (hC : ContDiff ℝ 2 π) :
    ContDiff ℝ 1 (adaptiveField r ε π) := by
  have hC' : ContDiff ℝ (1 + 1) π := hC
  rw [adaptiveField_eq_fun r ε (hC.differentiable two_ne_zero)]
  have h1 : ContDiff ℝ 1 π := hC.of_le (by norm_num)
  have h2 : ContDiff ℝ 1 (deriv π) := hC'.deriv'
  exact ((h1.sub contDiff_const).sub ((contDiff_const.mul h2).mul (contDiff_const.sub contDiff_id)))

-- For a `C³` function `π`, the field is `C²`.
theorem contDiff_two_adaptiveField (r ε : ℝ) (hC : ContDiff ℝ 3 π) :
    ContDiff ℝ 2 (adaptiveField r ε π) := by
  have hC' : ContDiff ℝ (2 + 1) π := hC
  rw [adaptiveField_eq_fun r ε (hC.differentiable (by norm_num))]
  have h1 : ContDiff ℝ 2 π := hC.of_le (by norm_num)
  have h2 : ContDiff ℝ 2 (deriv π) := hC'.deriv'
  exact ((h1.sub contDiff_const).sub ((contDiff_const.mul h2).mul (contDiff_const.sub contDiff_id)))

-- For a differentiable `π`, the field depends on `r` through `-r` only:
-- `f_{r₂} = f_{r₁} - (r₂ - r₁)`.
theorem adaptiveField_sub_r (hd : Differentiable ℝ π) (r₁ r₂ ε P : ℝ) :
    adaptiveField r₂ ε π P = adaptiveField r₁ ε π P - (r₂ - r₁) := by
  rw [adaptiveField_eq r₂ ε (hd P), adaptiveField_eq r₁ ε (hd P)]
  ring

-- For a differentiable `π`, the field is affine in `ε`:
-- `f_{ε₂} = f_{ε₁} - (ε₂ - ε₁) π'(P) (1 - P)`.
theorem adaptiveField_sub_ε (hd : Differentiable ℝ π) (r ε₁ ε₂ P : ℝ) :
    adaptiveField r ε₂ π P = adaptiveField r ε₁ π P - (ε₂ - ε₁) * (deriv π P * (1 - P)) := by
  rw [adaptiveField_eq r ε₂ (hd P), adaptiveField_eq r ε₁ (hd P)]
  ring

-- Item 4, no bifurcation at a hyperbolic equilibrium in `r`: for a `C²` function `π`, if
-- `f_{rc}(Pc) = 0` and `f_{rc}'(Pc) ≠ 0`, then for every `δ₀ > 0` there are `δ ∈ (0, δ₀]` and
-- `η > 0` such that, for `|r - rc| < η`, `f_r` has exactly one zero in `(Pc - δ, Pc + δ)`, and
-- `f_r'` has the sign of `f_{rc}'(Pc)` there.
theorem persistence_r (hC : ContDiff ℝ 2 π) {rc Pc δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h0 : adaptiveField rc ε π Pc = 0) (h1 : deriv (adaptiveField rc ε π) Pc ≠ 0) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ η > 0, ∀ r, |r - rc| < η →
      (∃! P, P ∈ Ioo (Pc - δ) (Pc + δ) ∧ adaptiveField r ε π P = 0) ∧
      ∀ P ∈ Ioo (Pc - δ) (Pc + δ),
        0 < deriv (adaptiveField r ε π) P * deriv (adaptiveField rc ε π) Pc := by
  have hd := hC.differentiable two_ne_zero
  obtain ⟨δ, hδ, hδle, η, hη, h⟩ := persistence (B := fun _ => 1) hδ₀
    (contDiff_one_adaptiveField rc ε hC) contDiff_const h0 h1
  refine ⟨δ, hδ, hδle, η, hη, fun r hr => ?_⟩
  have heq : adaptiveField r ε π = fun y => adaptiveField rc ε π y - (r - rc) * 1 :=
    funext fun y => by rw [adaptiveField_sub_r hd rc r ε y, mul_one]
  rw [heq]
  exact h (r - rc) hr

-- Item 4, saddle-node in `r`: for a `C³` function `π`, if `f_{rc}(Pc) = 0`, `f_{rc}'(Pc) = 0`
-- and `f_{rc}''(Pc) ≠ 0`, then for every `δ₀ > 0` there are `δ ∈ (0, δ₀]` and `η > 0` such that
-- `Pc` is the only zero of `f_{rc}` in `(Pc - δ, Pc + δ)` and, for `0 < |r - rc| < η`, `f_r` has
-- there exactly two zeros, one on each side of `Pc` and with derivatives of opposite signs, when
-- `(r - rc) f_{rc}''(Pc) > 0`, and none when `(r - rc) f_{rc}''(Pc) < 0`.
theorem saddleNode_r (hC : ContDiff ℝ 3 π) {rc Pc δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h0 : adaptiveField rc ε π Pc = 0) (h1 : deriv (adaptiveField rc ε π) Pc = 0)
    (h2 : deriv (deriv (adaptiveField rc ε π)) Pc ≠ 0) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ η > 0, {P ∈ Ioo (Pc - δ) (Pc + δ) | adaptiveField rc ε π P = 0} = {Pc} ∧
      ∀ r, |r - rc| < η → r ≠ rc →
        (0 < (r - rc) * deriv (deriv (adaptiveField rc ε π)) Pc →
          ∃ a ∈ Ioo (Pc - δ) Pc, ∃ b ∈ Ioo Pc (Pc + δ),
            {P ∈ Ioo (Pc - δ) (Pc + δ) | adaptiveField r ε π P = 0} = {a, b} ∧
            deriv (adaptiveField r ε π) a * deriv (adaptiveField r ε π) b < 0) ∧
        ((r - rc) * deriv (deriv (adaptiveField rc ε π)) Pc < 0 →
          {P ∈ Ioo (Pc - δ) (Pc + δ) | adaptiveField r ε π P = 0} = ∅) := by
  have hd := hC.differentiable (by norm_num)
  obtain ⟨δ, hδ, hδle, η, hη, hsingle, h⟩ := saddleNode (B := fun _ => 1) hδ₀
    (contDiff_two_adaptiveField rc ε hC) contDiff_const h0 h1 h2 one_ne_zero
  refine ⟨δ, hδ, hδle, η, hη, hsingle, fun r hr hne => ?_⟩
  have heq : adaptiveField r ε π = fun y => adaptiveField rc ε π y - (r - rc) * 1 :=
    funext fun y => by rw [adaptiveField_sub_r hd rc r ε y, mul_one]
  rw [heq]
  have := h (r - rc) hr (sub_ne_zero.2 hne)
  simp only [mul_one] at this ⊢
  exact this

-- Item 4, no bifurcation at a hyperbolic equilibrium in `ε`: for a `C²` function `π`, if
-- `f_{εc}(Pc) = 0` and `f_{εc}'(Pc) ≠ 0`, then for every `δ₀ > 0` there are `δ ∈ (0, δ₀]` and
-- `η > 0` such that, for `|ε - εc| < η`, `f_ε` has exactly one zero in `(Pc - δ, Pc + δ)`, and
-- `f_ε'` has the sign of `f_{εc}'(Pc)` there.
theorem persistence_ε (hC : ContDiff ℝ 2 π) {εc Pc δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h0 : adaptiveField r εc π Pc = 0) (h1 : deriv (adaptiveField r εc π) Pc ≠ 0) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ η > 0, ∀ ε, |ε - εc| < η →
      (∃! P, P ∈ Ioo (Pc - δ) (Pc + δ) ∧ adaptiveField r ε π P = 0) ∧
      ∀ P ∈ Ioo (Pc - δ) (Pc + δ),
        0 < deriv (adaptiveField r ε π) P * deriv (adaptiveField r εc π) Pc := by
  have hC' : ContDiff ℝ (1 + 1) π := hC
  have hd := hC.differentiable two_ne_zero
  have hk : ContDiff ℝ 1 fun P => deriv π P * (1 - P) :=
    hC'.deriv'.mul (contDiff_const.sub contDiff_id)
  obtain ⟨δ, hδ, hδle, η, hη, h⟩ := persistence hδ₀ (contDiff_one_adaptiveField r εc hC) hk h0 h1
  refine ⟨δ, hδ, hδle, η, hη, fun ε hε => ?_⟩
  have heq : adaptiveField r ε π =
      fun y => adaptiveField r εc π y - (ε - εc) * (deriv π y * (1 - y)) :=
    funext fun y => adaptiveField_sub_ε hd r εc ε y
  rw [heq]
  exact h (ε - εc) hε

-- Item 4, saddle-node in `ε`: for a `C³` function `π`, if `f_{εc}(Pc) = 0`, `f_{εc}'(Pc) = 0`,
-- `f_{εc}''(Pc) ≠ 0` and `π'(Pc) (1 - Pc) ≠ 0`, then for every `δ₀ > 0` there are `δ ∈ (0, δ₀]`
-- and `η > 0` such that `Pc` is the only zero of `f_{εc}` in `(Pc - δ, Pc + δ)` and, for
-- `0 < |ε - εc| < η`, `f_ε` has there exactly two zeros, one on each side of `Pc` and with
-- derivatives of opposite signs, when `(ε - εc) f_{εc}''(Pc) π'(Pc) (1 - Pc) > 0`, and none when
-- it is negative.
theorem saddleNode_ε (hC : ContDiff ℝ 3 π) {εc Pc δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h0 : adaptiveField r εc π Pc = 0) (h1 : deriv (adaptiveField r εc π) Pc = 0)
    (h2 : deriv (deriv (adaptiveField r εc π)) Pc ≠ 0) (hk : deriv π Pc * (1 - Pc) ≠ 0) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ η > 0, {P ∈ Ioo (Pc - δ) (Pc + δ) | adaptiveField r εc π P = 0} = {Pc} ∧
      ∀ ε, |ε - εc| < η → ε ≠ εc →
        (0 < (ε - εc) * (deriv (deriv (adaptiveField r εc π)) Pc * (deriv π Pc * (1 - Pc))) →
          ∃ a ∈ Ioo (Pc - δ) Pc, ∃ b ∈ Ioo Pc (Pc + δ),
            {P ∈ Ioo (Pc - δ) (Pc + δ) | adaptiveField r ε π P = 0} = {a, b} ∧
            deriv (adaptiveField r ε π) a * deriv (adaptiveField r ε π) b < 0) ∧
        ((ε - εc) * (deriv (deriv (adaptiveField r εc π)) Pc * (deriv π Pc * (1 - Pc))) < 0 →
          {P ∈ Ioo (Pc - δ) (Pc + δ) | adaptiveField r ε π P = 0} = ∅) := by
  have hC' : ContDiff ℝ (2 + 1) π := hC
  have hd := hC.differentiable (by norm_num)
  have hB : ContDiff ℝ 2 fun P => deriv π P * (1 - P) :=
    hC'.deriv'.mul (contDiff_const.sub contDiff_id)
  obtain ⟨δ, hδ, hδle, η, hη, hsingle, h⟩ := saddleNode hδ₀
    (contDiff_two_adaptiveField r εc hC) hB h0 h1 h2 hk
  refine ⟨δ, hδ, hδle, η, hη, hsingle, fun ε hε hne => ?_⟩
  have heq : adaptiveField r ε π =
      fun y => adaptiveField r εc π y - (ε - εc) * (deriv π y * (1 - y)) :=
    funext fun y => adaptiveField_sub_ε hd r εc ε y
  rw [heq]
  exact h (ε - εc) hε (sub_ne_zero.2 hne)

-- Item 4, no bifurcation where every equilibrium is hyperbolic, in `r`: for a `C²` function `π`, if
-- `f_{rc}` is nonzero at `0` and at `1` and has a nonzero derivative at each of its zeros in
-- `[0, 1]`, then there is `η > 0` such that, for every real `r` with `|r - rc| < η`, `f_r` has a
-- nonzero derivative at each of its zeros in `[0, 1]` and as many zeros in `[0, 1]` as `f_{rc}`.
theorem global_persistence_r (hC : ContDiff ℝ 2 π) {rc : ℝ} (h0 : adaptiveField rc ε π 0 ≠ 0)
    (h1 : adaptiveField rc ε π 1 ≠ 0)
    (hnd : ∀ P ∈ Icc (0 : ℝ) 1, adaptiveField rc ε π P = 0 →
      deriv (adaptiveField rc ε π) P ≠ 0) :
    ∃ η > 0, ∀ r, |r - rc| < η →
      (∀ P ∈ Icc (0 : ℝ) 1, adaptiveField r ε π P = 0 → deriv (adaptiveField r ε π) P ≠ 0) ∧
      {P ∈ Icc (0 : ℝ) 1 | adaptiveField r ε π P = 0}.ncard =
        {P ∈ Icc (0 : ℝ) 1 | adaptiveField rc ε π P = 0}.ncard := by
  have hd := hC.differentiable two_ne_zero
  obtain ⟨η, hη, h⟩ := global_persistence (B := fun _ => 1)
    (contDiff_one_adaptiveField rc ε hC) contDiff_const h0 h1 hnd
  refine ⟨η, hη, fun r hr => ?_⟩
  have heq : adaptiveField r ε π = fun y => adaptiveField rc ε π y - (r - rc) * 1 :=
    funext fun y => by rw [adaptiveField_sub_r hd rc r ε y, mul_one]
  rw [heq]
  exact h (r - rc) hr

-- Item 4, no bifurcation where every equilibrium is hyperbolic, in `ε`: for a `C²` function `π`,
-- if `f_{εc}` is nonzero at `0` and at `1` and has a nonzero derivative at each of its zeros in
-- `[0, 1]`, then there is `η > 0` such that, for every real `ε` with `|ε - εc| < η`, `f_ε` has a
-- nonzero derivative at each of its zeros in `[0, 1]` and as many zeros in `[0, 1]` as `f_{εc}`.
theorem global_persistence_ε (hC : ContDiff ℝ 2 π) {εc : ℝ} (h0 : adaptiveField r εc π 0 ≠ 0)
    (h1 : adaptiveField r εc π 1 ≠ 0)
    (hnd : ∀ P ∈ Icc (0 : ℝ) 1, adaptiveField r εc π P = 0 →
      deriv (adaptiveField r εc π) P ≠ 0) :
    ∃ η > 0, ∀ ε, |ε - εc| < η →
      (∀ P ∈ Icc (0 : ℝ) 1, adaptiveField r ε π P = 0 → deriv (adaptiveField r ε π) P ≠ 0) ∧
      {P ∈ Icc (0 : ℝ) 1 | adaptiveField r ε π P = 0}.ncard =
        {P ∈ Icc (0 : ℝ) 1 | adaptiveField r εc π P = 0}.ncard := by
  have hC' : ContDiff ℝ (1 + 1) π := hC
  have hd := hC.differentiable two_ne_zero
  have hk : ContDiff ℝ 1 fun P => deriv π P * (1 - P) :=
    hC'.deriv'.mul (contDiff_const.sub contDiff_id)
  obtain ⟨η, hη, h⟩ := global_persistence (contDiff_one_adaptiveField r εc hC) hk h0 h1 hnd
  refine ⟨η, hη, fun ε hε => ?_⟩
  have heq : adaptiveField r ε π =
      fun y => adaptiveField r εc π y - (ε - εc) * (deriv π y * (1 - y)) :=
    funext fun y => adaptiveField_sub_ε hd r εc ε y
  rw [heq]
  exact h (ε - εc) hε

-- Item 4, the bifurcation diagram in `r`: for a differentiable `π` and every `ε`, the pairs
-- `(r, P)` with `0 < r < 1`, `P ∈ [0, 1]` and `f_{r,ε}(P) = 0` are the points `(g(P), P)` with
-- `P ∈ [0, 1]` and `0 < g(P) < 1`, where `g(P) = π(P) - ε π'(P) (1 - P)`.
theorem diagram_r (hd : Differentiable ℝ π) (ε : ℝ) :
    {x : ℝ × ℝ | x.1 ∈ Ioo 0 1 ∧ x.2 ∈ Icc 0 1 ∧ adaptiveField x.1 ε π x.2 = 0} =
      (fun P => (π P - ε * deriv π P * (1 - P), P)) ''
        {P ∈ Icc (0 : ℝ) 1 | π P - ε * deriv π P * (1 - P) ∈ Ioo 0 1} := by
  ext ⟨r, P⟩
  simp only [mem_ofPred_eq, mem_image, Prod.mk.injEq]
  rw [adaptiveField_eq r ε (hd P)]
  constructor
  · rintro ⟨hr, hP, h0⟩
    have h : π P - ε * deriv π P * (1 - P) = r := by linarith
    exact ⟨P, ⟨hP, h ▸ hr⟩, h, rfl⟩
  · rintro ⟨Q, ⟨hQ, hQr⟩, hr, rfl⟩
    refine ⟨hr ▸ hQr, hQ, ?_⟩
    rw [← hr]; ring

namespace IsRiskFunction

variable (hπ : IsRiskFunction π pstar)
include hπ

theorem pstar_pos : 0 < pstar := by
  by_contra h
  have h0 := hπ.eq_zero_of_mem 0 ⟨not_lt.mp h, zero_le_one⟩
  rw [hπ.map_zero] at h0
  exact one_ne_zero h0

theorem map_one : π 1 = 0 := hπ.eq_zero_of_mem 1 ⟨hπ.pstar_le_one, le_rfl⟩

theorem nonneg {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : 0 ≤ π p := by
  have := hπ.antitoneOn hp ⟨zero_le_one, le_rfl⟩ hp.2
  rwa [hπ.map_one] at this

theorem le_map_zero {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : π p ≤ 1 := by
  have := hπ.antitoneOn ⟨le_rfl, zero_le_one⟩ hp hp.1
  rwa [hπ.map_zero] at this

-- Once a risk function vanishes at `q ∈ [0, 1]`, it vanishes on `[q, 1]`.
theorem eq_zero_of_le {q p : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hq0 : π q = 0) (hp : p ∈ Icc q 1) :
    π p = 0 := by
  have hp' : p ∈ Icc (0 : ℝ) 1 := ⟨hq.1.trans hp.1, hp.2⟩
  exact le_antisymm (hq0 ▸ hπ.antitoneOn hq hp' hp.1) (hπ.nonneg hp')

-- The derivative of a differentiable risk function is nonpositive on `[0, 1]`.
theorem deriv_nonpos {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hd : DifferentiableAt ℝ π p) :
    deriv π p ≤ 0 := by
  rw [← hd.derivWithin ((uniqueDiffOn_Icc zero_lt_one) p hp)]
  exact hπ.antitoneOn.derivWithin_nonpos

-- At a point `q ∈ [0, 1]` where a risk function vanishes and is differentiable,
-- `π'(q) (1 - q) = 0`.
theorem deriv_mul_eq_zero {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hq0 : π q = 0)
    (hd : DifferentiableAt ℝ π q) : deriv π q * (1 - q) = 0 := by
  rcases eq_or_lt_of_le hq.2 with h | h
  · simp [h]
  · have hcongr : EqOn π (fun _ => (0 : ℝ)) (Icc q 1) := fun p hp =>
      hπ.eq_zero_of_le hq hq0 hp
    have hw : derivWithin π (Icc q 1) q = 0 := by
      rw [derivWithin_congr hcongr hq0]
      exact congrFun (derivWithin_fun_const _ _) q
    rw [← hd.derivWithin ((uniqueDiffOn_Icc h) q ⟨le_rfl, h.le⟩), hw, zero_mul]

-- The field is `-r` wherever a differentiable risk function vanishes in `[0, 1]`.
theorem adaptiveField_of_eq_zero (r ε : ℝ) (hd : Differentiable ℝ π) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) (hq0 : π q = 0) : adaptiveField r ε π q = -r := by
  rw [adaptiveField_eq r ε (hd q), hq0, mul_assoc, hπ.deriv_mul_eq_zero hq hq0 (hd q)]
  ring

-- For a differentiable risk function, the field is `-r` on `[p*, 1]`.
theorem adaptiveField_of_mem (r ε : ℝ) (hd : Differentiable ℝ π) {q : ℝ}
    (hq : q ∈ Icc pstar 1) : adaptiveField r ε π q = -r :=
  hπ.adaptiveField_of_eq_zero r ε hd ⟨hπ.pstar_pos.le.trans hq.1, hq.2⟩ (hπ.eq_zero_of_mem q hq)

-- For a differentiable risk function, `r < 1` and `ε ≥ 0`, the field is positive at `0`.
theorem adaptiveField_zero_pos (hd : Differentiable ℝ π) (hr : r < 1) (hε : 0 ≤ ε) :
    0 < adaptiveField r ε π 0 := by
  rw [adaptiveField_eq r ε (hd 0), hπ.map_zero]
  have := hπ.deriv_nonpos ⟨le_rfl, zero_le_one⟩ (hd 0)
  nlinarith

-- For a differentiable risk function, `0 < r < 1` and `ε ≥ 0`, every zero of the field in
-- `[0, 1]` lies in `(0, p*)`, and `π` is positive there.
theorem mem_Ioo_of_adaptiveField_eq_zero (hd : Differentiable ℝ π) (hr : r ∈ Ioo 0 1)
    (hε : 0 ≤ ε) {P : ℝ} (hP : P ∈ Icc (0 : ℝ) 1) (h : adaptiveField r ε π P = 0) :
    P ∈ Ioo 0 pstar ∧ 0 < π P := by
  have hpos : 0 < π P := by
    rcases (hπ.nonneg hP).lt_or_eq with h' | h'
    · exact h'
    · rw [hπ.adaptiveField_of_eq_zero r ε hd hP h'.symm] at h
      linarith [hr.1]
  refine ⟨⟨?_, ?_⟩, hpos⟩
  · rcases hP.1.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at h
      linarith [hπ.adaptiveField_zero_pos hd hr.2 hε]
  · by_contra h'
    rw [hπ.eq_zero_of_mem P ⟨not_lt.mp h', hP.2⟩] at hpos
    exact lt_irrefl _ hpos

-- Item 1: for `0 < r < 1` and `ε ≥ 0`, the field of a `C¹` risk function has a zero in
-- `(0, p*)`.
theorem exists_adaptiveField_eq_zero (hC : ContDiff ℝ 1 π) (hr : r ∈ Ioo 0 1) (hε : 0 ≤ ε) :
    ∃ P ∈ Ioo 0 pstar, adaptiveField r ε π P = 0 := by
  have hd := hC.differentiable one_ne_zero
  have hcont := (continuous_adaptiveField r ε hC).continuousOn (s := Icc 0 pstar)
  have h0 := hπ.adaptiveField_zero_pos hd hr.2 hε
  have h1 := hπ.adaptiveField_of_mem r ε hd ⟨le_rfl, hπ.pstar_le_one⟩
  have hmem : (0 : ℝ) ∈ Ioo (adaptiveField r ε π pstar) (adaptiveField r ε π 0) :=
    ⟨by rw [h1]; linarith [hr.1], h0⟩
  exact intermediate_value_Ioo' hπ.pstar_pos.le hcont hmem

-- The limit `r → 0`: for a differentiable risk function with `π > 0` on `[0, p*)`, for every
-- `δ > 0` there is `r₀ ∈ (0, 1)` such that, for `0 < r < r₀` and `ε ≥ 0`, every zero in `[0, 1]`
-- of the field lies in `(p* - δ, p*)`.
theorem limit_r_zero (hd : Differentiable ℝ π) (hpos : ∀ p ∈ Ico 0 pstar, 0 < π p) {δ : ℝ}
    (hδ : 0 < δ) : ∃ r₀ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo 0 r₀, ∀ ε, 0 ≤ ε → ∀ P ∈ Icc (0 : ℝ) 1,
      adaptiveField r ε π P = 0 → pstar - δ < P ∧ P < pstar := by
  by_cases h : pstar - δ < 0
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun r hr ε hε P hP hP0 => ⟨by linarith [hP.1], ?_⟩⟩
    exact (hπ.mem_Ioo_of_adaptiveField_eq_zero hd ⟨hr.1, hr.2.trans (by norm_num)⟩ hε hP
      hP0).1.2
  · push Not at h
    have hm : 0 < π (pstar - δ) := hpos _ ⟨h, by linarith⟩
    refine ⟨min (π (pstar - δ)) (1 / 2), ⟨lt_min hm (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩, fun r hr ε hε P hP hP0 => ?_⟩
    have hr1 : r ∈ Ioo (0 : ℝ) 1 :=
      ⟨hr.1, hr.2.trans_le ((min_le_right _ _).trans (by norm_num))⟩
    refine ⟨?_, (hπ.mem_Ioo_of_adaptiveField_eq_zero hd hr1 hε hP hP0).1.2⟩
    by_contra hle
    push Not at hle
    have hmem : pstar - δ ∈ Icc (0 : ℝ) 1 := ⟨h, by linarith [hπ.pstar_le_one]⟩
    have h1 := hπ.antitoneOn hP hmem hle
    have hf0 : π P - r - ε * deriv π P * (1 - P) = 0 := by
      rw [← adaptiveField_eq r ε (hd P)]; exact hP0
    have h2 := hπ.deriv_nonpos hP (hd P)
    have h3 : 0 ≤ 1 - P := by linarith [hP.2]
    have : π P ≤ r := by nlinarith [mul_nonneg (mul_nonneg hε (neg_nonneg.2 h2)) h3]
    linarith [min_le_left (π (pstar - δ)) (1 / 2), hr.2]

-- Item 3: for a `C¹` risk function, `0 < r < 1` and `ε ≥ 0`, if the field has a nonzero
-- derivative at each of its zeros in `[0, 1]`, then it has finitely many zeros there, an odd
-- number of them, and its derivative at such a zero is negative exactly when an even number of
-- zeros lie below it.
theorem odd_alternating (hC : ContDiff ℝ 1 π) (hr : r ∈ Ioo 0 1) (hε : 0 ≤ ε)
    (hnd : ∀ P ∈ Icc (0 : ℝ) 1, adaptiveField r ε π P = 0 → deriv (adaptiveField r ε π) P ≠ 0) :
    {P ∈ Icc (0 : ℝ) 1 | adaptiveField r ε π P = 0}.Finite ∧
      Odd {P ∈ Icc (0 : ℝ) 1 | adaptiveField r ε π P = 0}.ncard ∧
      ∀ P ∈ Icc (0 : ℝ) 1, adaptiveField r ε π P = 0 →
        (deriv (adaptiveField r ε π) P < 0 ↔
          Even {Q ∈ Icc (0 : ℝ) 1 | adaptiveField r ε π Q = 0 ∧ Q < P}.ncard) := by
  have hd := hC.differentiable one_ne_zero
  exact parity_of_simple_zeros zero_le_one (continuous_adaptiveField r ε hC).continuousOn
    (hπ.adaptiveField_zero_pos hd hr.2 hε)
    (by rw [hπ.adaptiveField_of_mem r ε hd ⟨hπ.pstar_le_one, le_rfl⟩]; linarith [hr.1]) hnd

-- Item 4, the bifurcation diagram in `ε`: for a differentiable risk function and `0 < r < 1`,
-- the pairs `(ε, P) ∈ [0, 1] × [0, 1]` with `f_{r,ε}(P) = 0` are the points `(h(P), P)` with
-- `π'(P) (1 - P) ≠ 0` and `h(P) ∈ [0, 1]`, where `h(P) = (π(P) - r) / (π'(P) (1 - P))`, together
-- with the lines `[0, 1] × {P}` through the `P ∈ [0, p*)` with `π'(P) = 0` and `π(P) = r`.
theorem diagram_ε (hd : Differentiable ℝ π) (hr : r ∈ Ioo 0 1) :
    {x : ℝ × ℝ | x.1 ∈ Icc 0 1 ∧ x.2 ∈ Icc 0 1 ∧ adaptiveField r x.1 π x.2 = 0} =
      (fun P => ((π P - r) / (deriv π P * (1 - P)), P)) ''
          {P ∈ Icc (0 : ℝ) 1 | deriv π P * (1 - P) ≠ 0 ∧
            (π P - r) / (deriv π P * (1 - P)) ∈ Icc 0 1} ∪
        Icc 0 1 ×ˢ {P ∈ Ico (0 : ℝ) pstar | deriv π P = 0 ∧ π P = r} := by
  ext ⟨e, P⟩
  simp only [mem_ofPred_eq, mem_union, mem_image, mem_prod, Prod.mk.injEq]
  rw [adaptiveField_eq r e (hd P)]
  constructor
  · rintro ⟨he, hP, h0⟩
    by_cases hk : deriv π P * (1 - P) = 0
    · right
      have hπr : π P = r := by
        have : e * deriv π P * (1 - P) = 0 := by rw [mul_assoc, hk, mul_zero]
        linarith
      refine ⟨he, ⟨hP.1, ?_⟩, ?_, hπr⟩
      · by_contra h
        push Not at h
        rw [hπ.eq_zero_of_mem P ⟨h, hP.2⟩] at hπr
        linarith [hr.1]
      · rcases mul_eq_zero.1 hk with h | h
        · exact h
        · have h1 : P = 1 := by linarith
          rw [h1, hπ.map_one] at hπr
          linarith [hr.1]
    · left
      have he' : (π P - r) / (deriv π P * (1 - P)) = e := by
        rw [div_eq_iff hk]; linarith
      exact ⟨P, ⟨hP, hk, he' ▸ he⟩, he', rfl⟩
  · rintro (⟨Q, ⟨hQ, hk, hQe⟩, he, rfl⟩ | ⟨he, ⟨hP0, hPp⟩, hd0, hπr⟩)
    · refine ⟨he ▸ hQe, hQ, ?_⟩
      rw [← he, mul_assoc, div_mul_cancel₀ _ hk]
      ring
    · refine ⟨he, ⟨hP0, hPp.le.trans hπ.pstar_le_one⟩, ?_⟩
      rw [hd0, hπr]
      ring

/-! ### Convex risk functions -/

section Convex

variable (hconv : ConvexOn ℝ (Icc 0 1) π) (hd : Differentiable ℝ π)
include hconv hd

-- For a convex differentiable risk function, `π' < 0` wherever `π > 0` in `[0, 1]`.
theorem deriv_neg_of_pos {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hpos : 0 < π p) : deriv π p < 0 := by
  rcases (hπ.deriv_nonpos hp (hd p)).lt_or_eq with h | h
  · exact h
  exfalso
  have hp1 : p < 1 := by
    rcases hp.2.lt_or_eq with h' | h'
    · exact h'
    · rw [h', hπ.map_one] at hpos; exact absurd hpos (lt_irrefl 0)
  have hmono : MonotoneOn π (Icc p 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc p 1) (hd.continuous.continuousOn)
      (hd.differentiableOn) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [← h]
    exact hconv.monotoneOn_deriv (fun z _ => hd z) hp ⟨hp.1.trans hx.1.le, hx.2.le⟩ hx.1.le
  have := hmono ⟨le_rfl, hp1.le⟩ ⟨hp1.le, le_rfl⟩ hp1.le
  rw [hπ.map_one] at this
  linarith

-- For a convex differentiable risk function, `π` strictly decreases up to any point where it is
-- positive: `π y < π x` for `0 ≤ x < y ≤ 1` with `π y > 0`.
theorem lt_of_pos {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x < y) (hpos : 0 < π y) :
    π y < π x := by
  have hanti : StrictAntiOn π (Icc x y) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc x y) hd.continuous.continuousOn fun z hz => ?_
    rw [interior_Icc] at hz
    have hz' : z ∈ Icc (0 : ℝ) 1 := ⟨hx.trans hz.1.le, hz.2.le.trans hy⟩
    refine hπ.deriv_neg_of_pos hconv hd hz' ?_
    exact hpos.trans_le (hπ.antitoneOn hz' ⟨hx.trans hxy.le, hy⟩ hz.2.le)
  exact hanti ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy

-- For a convex differentiable risk function and `ε ≥ 0`, the field is antitone on `[0, 1]`, and
-- strictly so up to any point where `π` is positive.
theorem adaptiveField_le (hε : 0 ≤ ε) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hxy : x ≤ y) : adaptiveField r ε π y ≤ adaptiveField r ε π x ∧
      (x < y → 0 < π y → adaptiveField r ε π y < adaptiveField r ε π x) := by
  rw [adaptiveField_eq r ε (hd x), adaptiveField_eq r ε (hd y)]
  have hd' : deriv π x ≤ deriv π y := hconv.monotoneOn_deriv (fun z _ => hd z) hx hy hxy
  have hdy : deriv π y ≤ 0 := hπ.deriv_nonpos hy (hd y)
  have hπxy : π y ≤ π x := hπ.antitoneOn hx hy hxy
  have hk : deriv π x * (1 - x) ≤ deriv π y * (1 - y) := by nlinarith [hx.2, hy.2]
  have hk' : ε * deriv π x * (1 - x) ≤ ε * deriv π y * (1 - y) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hk hε
  refine ⟨by linarith, fun hlt hpos => ?_⟩
  have := hπ.lt_of_pos hconv hd hx.1 hy.2 hlt hpos
  linarith

-- Item 2, existence and uniqueness: for a convex `C¹` risk function, `0 < r < 1` and `ε ≥ 0`, the
-- field has exactly one zero `P₀` in `[0, 1]`; it lies in `(0, p*)`, the field is positive on
-- `[0, P₀)` and negative on `(P₀, 1]`.
omit hd in
theorem existsUnique_adaptiveField_eq_zero (hC : ContDiff ℝ 1 π) (hr : r ∈ Ioo 0 1)
    (hε : 0 ≤ ε) : ∃ P₀ ∈ Ioo 0 pstar, adaptiveField r ε π P₀ = 0 ∧
      (∀ P ∈ Icc (0 : ℝ) 1, adaptiveField r ε π P = 0 → P = P₀) ∧
      ∀ P ∈ Icc (0 : ℝ) 1, (P < P₀ → 0 < adaptiveField r ε π P) ∧
        (P₀ < P → adaptiveField r ε π P < 0) := by
  have hd : Differentiable ℝ π := hC.differentiable one_ne_zero
  obtain ⟨P₀, hP₀, h0⟩ := hπ.exists_adaptiveField_eq_zero hC hr hε
  have hP₀' : P₀ ∈ Icc (0 : ℝ) 1 := ⟨hP₀.1.le, hP₀.2.le.trans hπ.pstar_le_one⟩
  have hpos₀ := (hπ.mem_Ioo_of_adaptiveField_eq_zero hd hr hε hP₀' h0).2
  have hsign : ∀ P ∈ Icc (0 : ℝ) 1, (P < P₀ → 0 < adaptiveField r ε π P) ∧
      (P₀ < P → adaptiveField r ε π P < 0) := by
    intro P hP
    refine ⟨fun hlt => ?_, fun hlt => ?_⟩
    · have := (hπ.adaptiveField_le hconv hd (r := r) hε hP hP₀' hlt.le).2 hlt hpos₀
      linarith
    · rcases (hπ.nonneg hP).lt_or_eq with hpos | hzero
      · have := (hπ.adaptiveField_le hconv hd (r := r) hε hP₀' hP hlt.le).2 hlt hpos
        linarith
      · rw [hπ.adaptiveField_of_eq_zero r ε hd hP hzero.symm]
        linarith [hr.1]
  refine ⟨P₀, hP₀, h0, fun P hP hz => ?_, hsign⟩
  rcases lt_trichotomy P P₀ with hlt | heq | hgt
  · linarith [(hsign P hP).1 hlt]
  · exact heq
  · linarith [(hsign P hP).2 hgt]

-- Item 2, stability: for a convex `C²` risk function, `0 < r < 1` and `ε ≥ 0`, the field has a
-- negative derivative at each of its zeros in `[0, 1]`.
omit hd in
theorem deriv_adaptiveField_neg (hC : ContDiff ℝ 2 π) (hr : r ∈ Ioo 0 1) (hε : 0 ≤ ε) {P : ℝ}
    (hP : P ∈ Icc (0 : ℝ) 1) (h0 : adaptiveField r ε π P = 0) :
    deriv (adaptiveField r ε π) P < 0 := by
  have hC' : ContDiff ℝ (1 + 1) π := hC
  have hd : Differentiable ℝ π := hC.differentiable two_ne_zero
  obtain ⟨hP', hpos⟩ := hπ.mem_Ioo_of_adaptiveField_eq_zero hd hr hε hP h0
  rw [(hasDerivAt_adaptiveField r ε hC P).deriv]
  have h1 := hπ.deriv_neg_of_pos hconv hd hP hpos
  -- Convexity makes `π'` monotone on `[0, 1]`, so `π'' ≥ 0` there.
  have h2 : 0 ≤ deriv (deriv π) P := by
    have hd' : DifferentiableAt ℝ (deriv π) P := (hC'.deriv'.differentiable one_ne_zero) P
    rw [← hd'.derivWithin ((uniqueDiffOn_Icc zero_lt_one) P hP)]
    exact (hconv.monotoneOn_deriv fun z _ => hd z).derivWithin_nonneg
  have h3 : 0 < 1 - P := by linarith [hP'.2, hπ.pstar_le_one]
  nlinarith [mul_nonneg (mul_nonneg hε h2) h3.le]

-- Item 2, the Nash property: for a convex differentiable risk function, `0 < r < 1` and
-- `ε ∈ [0, 1]`, a zero `P₀ ∈ [0, 1]` of the field maximizes `P ↦ E(P, ε P + (1 - ε) P₀)` over
-- `[0, 1]`, strictly when `ε > 0`.
theorem payoff_le (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc (0 : ℝ) 1) {P₀ : ℝ}
    (hP₀ : P₀ ∈ Icc (0 : ℝ) 1) (h0 : adaptiveField r ε π P₀ = 0) {P : ℝ}
    (hP : P ∈ Icc (0 : ℝ) 1) : payoff r π P (ε * P + (1 - ε) * P₀) ≤ payoff r π P₀ P₀ ∧
      (0 < ε → P ≠ P₀ → payoff r π P (ε * P + (1 - ε) * P₀) < payoff r π P₀ P₀) := by
  -- `h P = E(P, ε P + (1 - ε) P₀)` has derivative `h' P` everywhere.
  let u : ℝ → ℝ := fun P => ε * P + (1 - ε) * P₀
  let h' : ℝ → ℝ := fun P => -r + π (u P) - ε * deriv π (u P) * (1 - P)
  have hder : ∀ P, HasDerivAt (fun P => payoff r π P (u P)) (h' P) P := by
    intro P
    have hu : HasDerivAt u ε P := by
      simpa only [id, mul_one] using ((hasDerivAt_id P).const_mul ε).add_const ((1 - ε) * P₀)
    have hcomp : HasDerivAt (fun P => π (u P)) (deriv π (u P) * ε) P :=
      (hd _).hasDerivAt.comp P hu
    have h1 : HasDerivAt (fun P : ℝ => 1 - P) (-1) P := by
      simpa using (hasDerivAt_id P).const_sub 1
    refine (((hasDerivAt_id P).const_mul (-r)).sub (hcomp.mul h1)).congr_deriv ?_
    simp only [h']
    ring
  have hu_mem : ∀ P ∈ Icc (0 : ℝ) 1, u P ∈ Icc (0 : ℝ) 1 := by
    intro P hP
    constructor <;> nlinarith [hε.1, hε.2, hP.1, hP.2, hP₀.1, hP₀.2]
  have hf0 : π P₀ - r - ε * deriv π P₀ * (1 - P₀) = 0 := by
    rw [← adaptiveField_eq r ε (hd P₀)]; exact h0
  have hu₀ : u P₀ = P₀ := by simp only [u]; ring
  -- `h'` is antitone on `[0, 1]`.
  have hcmp : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y → h' y ≤ h' x := by
    intro x hx y hy hxy
    have hux := hu_mem x hx
    have huy := hu_mem y hy
    have hle : u x ≤ u y := by simp only [u]; nlinarith [hε.1]
    have h1 := hπ.antitoneOn hux huy hle
    have h2 := hconv.monotoneOn_deriv (fun z _ => hd z) hux huy hle
    have h3 := hπ.deriv_nonpos huy (hd _)
    have hk : deriv π (u x) * (1 - x) ≤ deriv π (u y) * (1 - y) := by nlinarith [hx.2, hy.2]
    have hk' := mul_le_mul_of_nonneg_left hk hε.1
    simp only [h']
    nlinarith
  have hh'₀ : h' P₀ = 0 := by simp only [h', hu₀]; linarith
  -- For `ε > 0`, `h' > 0` on `[0, P₀)` and `h' < 0` on `(P₀, 1]`.
  have hpos₀ := (hπ.mem_Ioo_of_adaptiveField_eq_zero hd hr hε.1 hP₀ h0).2
  have hcmp' : 0 < ε → ∀ x ∈ Icc (0 : ℝ) 1, x ≠ P₀ → (x < P₀ → 0 < h' x) ∧ (P₀ < x → h' x < 0) := by
    intro hε' x hx _
    have hux := hu_mem x hx
    have hk : ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, y ≤ z →
        ε * deriv π (u y) * (1 - y) ≤ ε * deriv π (u z) * (1 - z) := by
      intro y hy z hz hyz
      have huy := hu_mem y hy
      have huz := hu_mem z hz
      have hle : u y ≤ u z := by simp only [u]; nlinarith [hε.1]
      have h2 := hconv.monotoneOn_deriv (fun z _ => hd z) huy huz hle
      have h3 := hπ.deriv_nonpos huz (hd _)
      have hk : deriv π (u y) * (1 - y) ≤ deriv π (u z) * (1 - z) := by nlinarith [hy.2, hz.2]
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hk hε.1
    constructor
    · intro hlt
      have hlt' : u x < P₀ := by simp only [u]; nlinarith
      have h1 := hπ.lt_of_pos hconv hd hux.1 hP₀.2 hlt' hpos₀
      have h2 := hk x hx P₀ hP₀ hlt.le
      rw [hu₀] at h2
      simp only [h']
      linarith
    · intro hlt
      have hlt' : P₀ < u x := by simp only [u]; nlinarith
      have h1 : π (u x) < π P₀ := by
        rcases (hπ.nonneg hux).lt_or_eq with h | h
        · exact hπ.lt_of_pos hconv hd hP₀.1 hux.2 hlt' h
        · rw [← h]; exact hpos₀
      have h2 := hk P₀ hP₀ x hx hlt.le
      rw [hu₀] at h2
      simp only [h']
      linarith
  have hhP₀ : payoff r π P₀ (u P₀) = payoff r π P₀ P₀ := by rw [hu₀]
  change payoff r π P (u P) ≤ _ ∧ (0 < ε → P ≠ P₀ → payoff r π P (u P) < _)
  rw [← hhP₀]
  rcases le_total P P₀ with hle | hle
  · have hmono : MonotoneOn (fun P => payoff r π P (u P)) (Icc P P₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc P P₀)
        (fun x _ => (hder x).continuousAt.continuousWithinAt)
        (fun x _ => (hder x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hder x).deriv, ← hh'₀]
      exact hcmp x ⟨hP.1.trans hx.1.le, hx.2.le.trans hP₀.2⟩ P₀ hP₀ hx.2.le
    refine ⟨hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle, fun hε' hne => ?_⟩
    have hlt : P < P₀ := lt_of_le_of_ne hle hne
    have hsmono : StrictMonoOn (fun P => payoff r π P (u P)) (Icc P P₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc P P₀)
        (fun x _ => (hder x).continuousAt.continuousWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hder x).deriv]
      exact (hcmp' hε' x ⟨hP.1.trans hx.1.le, hx.2.le.trans hP₀.2⟩ hx.2.ne).1 hx.2
    exact hsmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hlt
  · have hanti : AntitoneOn (fun P => payoff r π P (u P)) (Icc P₀ P) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc P₀ P)
        (fun x _ => (hder x).continuousAt.continuousWithinAt)
        (fun x _ => (hder x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hder x).deriv, ← hh'₀]
      exact hcmp P₀ hP₀ x ⟨hP₀.1.trans hx.1.le, hx.2.le.trans hP.2⟩ hx.1.le
    refine ⟨hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle, fun hε' hne => ?_⟩
    have hlt : P₀ < P := lt_of_le_of_ne hle (Ne.symm hne)
    have hsanti : StrictAntiOn (fun P => payoff r π P (u P)) (Icc P₀ P) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc P₀ P)
        (fun x _ => (hder x).continuousAt.continuousWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hder x).deriv]
      exact (hcmp' hε' x ⟨hP₀.1.trans hx.1.le, hx.2.le.trans hP.2⟩ hx.1.ne').2 hx.1
    exact hsanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hlt

-- For a convex differentiable risk function, `0 < r < 1` and `ε > 0`, at a zero `P₀ ∈ [0, 1]` of
-- the field, the game at the fixed uptake `P₀` pays more for not vaccinating:
-- `E(P₀, P₀) < E(0, P₀)`.
theorem payoff_lt_payoff_zero (hr : r ∈ Ioo 0 1) (hε : 0 < ε) {P₀ : ℝ}
    (hP₀ : P₀ ∈ Icc (0 : ℝ) 1) (h0 : adaptiveField r ε π P₀ = 0) :
    payoff r π P₀ P₀ < payoff r π 0 P₀ := by
  obtain ⟨hP', hpos⟩ := hπ.mem_Ioo_of_adaptiveField_eq_zero hd hr hε.le hP₀ h0
  have h1 := hπ.deriv_neg_of_pos hconv hd hP₀ hpos
  have hf0 : π P₀ - r - ε * deriv π P₀ * (1 - P₀) = 0 := by
    rw [← adaptiveField_eq r ε (hd P₀)]; exact h0
  have h3 : 0 < 1 - P₀ := by linarith [hP'.2, hπ.pstar_le_one]
  have hlt : π P₀ < r := by nlinarith [mul_pos (mul_pos hε (neg_pos.2 h1)) h3]
  simp only [payoff]
  nlinarith [hP'.1]

-- Item 2, the lower bound: for a convex differentiable risk function and `0 < r < 1`, exactly one
-- `x ∈ [0, 1]` has `π x = r`, and it is at most every zero in `[0, 1]` of the field for `ε ≥ 0`.
theorem existsUnique_eq_and_le (hr : r ∈ Ioo 0 1) :
    (∃! x, x ∈ Icc (0 : ℝ) 1 ∧ π x = r) ∧ ∀ ε, 0 ≤ ε → ∀ x ∈ Icc (0 : ℝ) 1, π x = r →
      ∀ P₀ ∈ Icc (0 : ℝ) 1, adaptiveField r ε π P₀ = 0 → x ≤ P₀ := by
  have hcont : ContinuousOn π (Icc 0 pstar) := hd.continuous.continuousOn
  obtain ⟨x, hx, hxr⟩ := intermediate_value_Icc' hπ.pstar_pos.le hcont
    (show r ∈ Icc (π pstar) (π 0) by
      rw [hπ.eq_zero_of_mem pstar ⟨le_rfl, hπ.pstar_le_one⟩, hπ.map_zero]; exact ⟨hr.1.le, hr.2.le⟩)
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hπ.pstar_le_one⟩
  refine ⟨⟨x, ⟨hx', hxr⟩, fun y ⟨hy, hyr⟩ => ?_⟩, fun ε hε x hx hxr P₀ hP₀ h0 => ?_⟩
  · rcases lt_trichotomy y x with hlt | heq | hgt
    · have := hπ.lt_of_pos hconv hd hy.1 hx'.2 hlt (hxr ▸ hr.1)
      rw [hxr, hyr] at this; exact absurd this (lt_irrefl _)
    · exact heq
    · have := hπ.lt_of_pos hconv hd hx'.1 hy.2 hgt (hyr ▸ hr.1)
      rw [hxr, hyr] at this; exact absurd this (lt_irrefl _)
  · by_contra hlt
    push Not at hlt
    have h1 := hπ.lt_of_pos hconv hd hP₀.1 hx.2 hlt (hxr ▸ hr.1)
    have hf0 : π P₀ - r - ε * deriv π P₀ * (1 - P₀) = 0 := by
      rw [← adaptiveField_eq r ε (hd P₀)]; exact h0
    have h2 := hπ.deriv_nonpos hP₀ (hd P₀)
    have h3 : 0 ≤ 1 - P₀ := by linarith [hP₀.2]
    nlinarith [mul_nonneg (mul_nonneg hε (neg_nonneg.2 h2)) h3]

-- Item 2, monotonicity in `r`: for a convex differentiable risk function, `ε ≥ 0` and `r₁ < r₂`,
-- zeros `P₁, P₂ ∈ [0, 1]` of the fields at `r₁` and `r₂` satisfy `P₂ < P₁`.
theorem lt_of_lt_r (hε : 0 ≤ ε) {r₁ r₂ P₁ P₂ : ℝ} (hr : r₁ < r₂) (hP₁ : P₁ ∈ Icc (0 : ℝ) 1)
    (hP₂ : P₂ ∈ Icc (0 : ℝ) 1) (h₁ : adaptiveField r₁ ε π P₁ = 0)
    (h₂ : adaptiveField r₂ ε π P₂ = 0) : P₂ < P₁ := by
  by_contra hle
  push Not at hle
  have h := (hπ.adaptiveField_le hconv hd (r := r₂) hε hP₁ hP₂ hle).1
  rw [adaptiveField_sub_r hd r₁ r₂ ε P₁, h₁, h₂] at h
  linarith

-- Item 2, monotonicity in `ε`: for a convex differentiable risk function, `0 < r < 1` and
-- `0 ≤ ε₁ < ε₂`, zeros `P₁, P₂ ∈ [0, 1]` of the fields at `ε₁` and `ε₂` satisfy `P₁ < P₂`.
theorem lt_of_lt_ε (hr : r ∈ Ioo 0 1) {ε₁ ε₂ P₁ P₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ < ε₂)
    (hP₁ : P₁ ∈ Icc (0 : ℝ) 1) (hP₂ : P₂ ∈ Icc (0 : ℝ) 1)
    (h₁ : adaptiveField r ε₁ π P₁ = 0) (h₂ : adaptiveField r ε₂ π P₂ = 0) : P₁ < P₂ := by
  obtain ⟨hP₁', hpos⟩ := hπ.mem_Ioo_of_adaptiveField_eq_zero hd hr hε₁ hP₁ h₁
  have hneg := hπ.deriv_neg_of_pos hconv hd hP₁ hpos
  have h3 : 0 < 1 - P₁ := by linarith [hP₁'.2, hπ.pstar_le_one]
  by_contra hle
  push Not at hle
  have h := (hπ.adaptiveField_le hconv hd (r := r) (hε₁.trans hε.le) hP₂ hP₁ hle).1
  rw [adaptiveField_sub_ε hd r ε₁ ε₂ P₁, h₁, h₂] at h
  nlinarith [mul_pos (sub_pos.2 hε) (mul_pos (neg_pos.2 hneg) h3)]

-- The limit `r → 1`: for a convex `C¹` risk function and `ε ≥ 0`, exactly one `P₁ ∈ [0, 1]`
-- has `π(P₁) - ε π'(P₁) (1 - P₁) = 1`; it lies in `[0, p*)`, it is `0` exactly when `ε = 0`, every
-- zero in `[0, 1]` of the field for `0 < r < 1` exceeds it, and those for `r` close to `1` are
-- within any `δ > 0` above it.
omit hd in
theorem limit_r_one (hC : ContDiff ℝ 1 π) (hε : 0 ≤ ε) :
    ∃ P₁ ∈ Ico 0 pstar, π P₁ - ε * deriv π P₁ * (1 - P₁) = 1 ∧
      (∀ P ∈ Icc (0 : ℝ) 1, π P - ε * deriv π P * (1 - P) = 1 → P = P₁) ∧
      (P₁ = 0 ↔ ε = 0) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, ∀ P ∈ Icc (0 : ℝ) 1, adaptiveField r ε π P = 0 → P₁ < P) ∧
      ∀ δ > 0, ∃ r₁ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo r₁ 1, ∀ P ∈ Icc (0 : ℝ) 1,
        adaptiveField r ε π P = 0 → P < P₁ + δ := by
  have hd : Differentiable ℝ π := hC.differentiable one_ne_zero
  -- `g = f₀`, the field at `r = 0`.
  have hg : ∀ P, π P - ε * deriv π P * (1 - P) = adaptiveField 0 ε π P := fun P => by
    rw [adaptiveField_eq 0 ε (hd P)]; ring
  have hg_of_zero : ∀ P ∈ Icc (0 : ℝ) 1, π P = 0 → adaptiveField 0 ε π P = 0 :=
    fun P hP h0 => by rw [hπ.adaptiveField_of_eq_zero 0 ε hd hP h0, neg_zero]
  have hd0 : deriv π 0 < 0 :=
    hπ.deriv_neg_of_pos hconv hd ⟨le_rfl, zero_le_one⟩ (by rw [hπ.map_zero]; exact one_pos)
  have hg0 : 1 ≤ adaptiveField 0 ε π 0 := by
    rw [← hg, hπ.map_zero]; nlinarith
  have hgp : adaptiveField 0 ε π pstar = 0 :=
    hg_of_zero pstar ⟨hπ.pstar_pos.le, hπ.pstar_le_one⟩
      (hπ.eq_zero_of_mem pstar ⟨le_rfl, hπ.pstar_le_one⟩)
  have hcont : ContinuousOn (adaptiveField 0 ε π) (Icc 0 pstar) :=
    (continuous_adaptiveField 0 ε hC).continuousOn
  obtain ⟨P₁, hP₁, hP₁g⟩ := intermediate_value_Icc' hπ.pstar_pos.le hcont
    (show (1 : ℝ) ∈ Icc (adaptiveField 0 ε π pstar) (adaptiveField 0 ε π 0) from
      ⟨by rw [hgp]; exact zero_le_one, hg0⟩)
  have hP₁ne : P₁ ≠ pstar := by
    rintro rfl; rw [hgp] at hP₁g; exact zero_ne_one hP₁g
  have hP₁' : P₁ ∈ Icc (0 : ℝ) 1 := ⟨hP₁.1, hP₁.2.trans hπ.pstar_le_one⟩
  have hpos : ∀ Q ∈ Icc (0 : ℝ) 1, adaptiveField 0 ε π Q = 1 → 0 < π Q := fun Q hQ hQg => by
    rcases (hπ.nonneg hQ).lt_or_eq with h | h
    · exact h
    · rw [hg_of_zero Q hQ h.symm] at hQg; exact absurd hQg zero_ne_one
  have huniq : ∀ P ∈ Icc (0 : ℝ) 1, adaptiveField 0 ε π P = 1 → P = P₁ := by
    intro P hP hPg
    rcases lt_trichotomy P P₁ with hlt | heq | hgt
    · have := (hπ.adaptiveField_le hconv hd (r := 0) hε hP hP₁' hlt.le).2 hlt
        (hpos P₁ hP₁' hP₁g)
      linarith
    · exact heq
    · have := (hπ.adaptiveField_le hconv hd (r := 0) hε hP₁' hP hgt.le).2 hgt (hpos P hP hPg)
      linarith
  refine ⟨P₁, ⟨hP₁.1, lt_of_le_of_ne hP₁.2 hP₁ne⟩, by rw [hg]; exact hP₁g,
    fun P hP h => huniq P hP (by rw [← hg]; exact h), ⟨fun h0 => ?_, fun h0 => ?_⟩, ?_, ?_⟩
  · rw [h0, ← hg, hπ.map_zero] at hP₁g
    have : ε * deriv π 0 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hd0.ne
  · refine (huniq 0 ⟨le_rfl, zero_le_one⟩ ?_).symm
    rw [← hg, hπ.map_zero, h0]; ring
  · intro r hr P hP hP0
    by_contra hle
    push Not at hle
    have := (hπ.adaptiveField_le hconv hd (r := 0) hε hP hP₁' hle).1
    rw [adaptiveField_sub_r hd r 0 ε P, hP0] at this
    linarith [hr.2]
  · intro δ hδ
    by_cases h1 : 1 < P₁ + δ
    · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun r _ P hP _ => lt_of_le_of_lt hP.2 h1⟩
    · push Not at h1
      have hmem : P₁ + δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hP₁.1], h1⟩
      have hlt1 : adaptiveField 0 ε π (P₁ + δ) < 1 := by
        rcases (hπ.nonneg hmem).lt_or_eq with hpos' | hzero
        · have := (hπ.adaptiveField_le hconv hd (r := 0) hε hP₁' hmem (by linarith)).2
            (by linarith) hpos'
          linarith
        · rw [hg_of_zero _ hmem hzero.symm]; exact zero_lt_one
      refine ⟨max (adaptiveField 0 ε π (P₁ + δ)) (1 / 2),
        ⟨lt_max_of_lt_right (by norm_num), max_lt hlt1 (by norm_num)⟩, fun r hr P hP hP0 => ?_⟩
      by_contra hle
      push Not at hle
      have := (hπ.adaptiveField_le hconv hd (r := 0) hε hmem hP hle).1
      rw [adaptiveField_sub_r hd r 0 ε P, hP0] at this
      linarith [le_max_left (adaptiveField 0 ε π (P₁ + δ)) (1 / 2), hr.1]

-- No bounds independent of `r` and `ε`: for a convex `C¹` risk function with `π > 0` on
-- `[0, p*)`, if `a ≤ P ≤ b` for every zero `P ∈ [0, 1]` of the field at every `0 < r < 1` and
-- `0 ≤ ε ≤ 1`, then `a ≤ 0` and `p* ≤ b`.
omit hd in
theorem no_uniform_bounds (hC : ContDiff ℝ 1 π) (hpos : ∀ p ∈ Ico 0 pstar, 0 < π p) {a b : ℝ}
    (hab : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Icc (0 : ℝ) 1, ∀ P ∈ Icc (0 : ℝ) 1,
      adaptiveField r ε π P = 0 → a ≤ P ∧ P ≤ b) : a ≤ 0 ∧ pstar ≤ b := by
  have hd : Differentiable ℝ π := hC.differentiable one_ne_zero
  constructor
  · by_contra ha
    push Not at ha
    obtain ⟨P₁, -, -, -, hiff, -, hδ⟩ := hπ.limit_r_one hconv hC (ε := 0) le_rfl
    have hP₁0 : P₁ = 0 := hiff.2 rfl
    obtain ⟨r₁, hr₁, hr⟩ := hδ a ha
    have hr' : (r₁ + 1) / 2 ∈ Ioo r₁ 1 := ⟨by linarith [hr₁.2], by linarith [hr₁.2]⟩
    have hr01 : (r₁ + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr₁.1], hr'.2⟩
    obtain ⟨P, hP, hP0⟩ := hπ.exists_adaptiveField_eq_zero hC hr01 le_rfl
    have hP' : P ∈ Icc (0 : ℝ) 1 := ⟨hP.1.le, hP.2.le.trans hπ.pstar_le_one⟩
    have h1 := hr _ hr' P hP' hP0
    have h2 := (hab _ hr01 0 ⟨le_rfl, zero_le_one⟩ P hP' hP0).1
    rw [hP₁0] at h1
    linarith
  · by_contra hb
    push Not at hb
    obtain ⟨r₀, hr₀, hr⟩ := hπ.limit_r_zero hd hpos (δ := pstar - b) (by linarith)
    have hr01 : r₀ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
    obtain ⟨P, hP, hP0⟩ := hπ.exists_adaptiveField_eq_zero hC hr01 le_rfl
    have hP' : P ∈ Icc (0 : ℝ) 1 := ⟨hP.1.le, hP.2.le.trans hπ.pstar_le_one⟩
    have h1 := (hr (r₀ / 2) ⟨by linarith [hr₀.1], by linarith [hr₀.1]⟩ 0 le_rfl P hP' hP0).1
    have h2 := (hab (r₀ / 2) hr01 0 ⟨le_rfl, zero_le_one⟩ P hP' hP0).2
    linarith

end Convex

end IsRiskFunction

/-! ### The page -/

/-- **Equilibria and saddle-node bifurcations of vaccination adaptive dynamics.** Let `π : ℝ → ℝ` be
smooth with `IsRiskFunction π p*`: non-increasing on `[0, 1]`, `π 0 = 1`, `π = 0` on `[p*, 1]` and
`p* ≤ 1`. Write `E = payoff r π` and `f = adaptiveField r ε π`, so that
`f(P) = π(P) - r - ε π'(P) (1 - P)` (`adaptiveField_eq`). An equilibrium is a zero of `f` in
`[0, 1]`; it is stable when `f'(P) < 0` and unstable when `f'(P) > 0`. Unless stated otherwise,
`0 < r < 1` and `0 ≤ ε ≤ 1`.

1. `f` has a zero in `(0, p*)`, and every equilibrium lies in `(0, p*)`.
2. Let `π` be convex on `[0, 1]`.
   * There is exactly one equilibrium `P₀`, and `P₀ ∈ (0, p*)`. It is stable: `f > 0` on
     `[0, P₀)`, `f < 0` on `(P₀, 1]` and `f'(P₀) < 0`, and for some `δ, C, α > 0` every solution
     of `Ṗ = f(P)` defined for `t ≥ 0` with `|P(0) - P₀| < δ` satisfies
     `|P(t) - P₀| ≤ C exp(-α t) |P(0) - P₀|`.
   * Against residents playing `P₀`, no strategy pays more: `E(P, ε P + (1 - ε) P₀) ≤ E(P₀, P₀)`
     for every `P ∈ [0, 1]`, strictly for `P ≠ P₀` when `ε > 0`. In the game at the fixed uptake
     `P₀`, for `ε > 0`, `E(P₀, P₀) < E(0, P₀)`.
   * Exactly one `x ∈ [0, 1]` has `π(x) = r`, and `x ≤ P₀`.
   * The equilibrium decreases strictly in `r` and increases strictly in `ε`: for `r₁ < r₂`, the
     equilibria `P₁` at `r₁` and `P₂` at `r₂` satisfy `P₂ < P₁`, and for `ε₁ < ε₂`, the
     equilibria `P₁` at `ε₁` and `P₂` at `ε₂` satisfy `P₁ < P₂`.
   * For each `ε`, exactly one `P₁ ∈ [0, 1]` has `π(P₁) - ε π'(P₁) (1 - P₁) = 1`. It lies in
     `[0, p*)`, it is `0` exactly when `ε = 0`, every equilibrium for every `r` exceeds it, and
     for every `δ > 0` there is `r₁ ∈ (0, 1)` such that the equilibria for `r₁ < r < 1` are below
     `P₁ + δ`.
   * If `π > 0` on `[0, p*)`, and `a ≤ P ≤ b` for every equilibrium `P` for every `r` and `ε`,
     then `a ≤ 0` and `p* ≤ b`.
3. If `f'(P) ≠ 0` at every equilibrium `P`, there are finitely many equilibria, their number is
   odd, and an equilibrium is stable exactly when an even number of equilibria lie below it.
4. For each `ε`, the pairs `(r, P)` with `0 < r < 1` and `P` an equilibrium are the points
   `(g(P), P)` with `P ∈ [0, 1]` and `0 < g(P) < 1`, where `g(P) = π(P) - ε π'(P) (1 - P)`. For
   each `r`, the pairs `(ε, P)` with `0 ≤ ε ≤ 1` and `P` an equilibrium are the points
   `(h(P), P)` with `P ∈ [0, 1]`, `π'(P) (1 - P) ≠ 0` and `0 ≤ h(P) ≤ 1`, where
   `h(P) = (π(P) - r) / (π'(P) (1 - P))`, and the points `(ε, P)` with `0 ≤ ε ≤ 1`,
   `P ∈ [0, p*)`, `π'(P) = 0` and `π(P) = r`.
   * If `f'(P) ≠ 0` at every equilibrium `P` for `rc ∈ (0, 1)` and `εc ∈ [0, 1]`, there is `η > 0`
     such that, for every real `r` with `|r - rc| < η`, the field for `r` and `εc` has a nonzero
     derivative at each of its zeros in `[0, 1]` and as many zeros in `[0, 1]` as for `rc`; the
     same holds, with some `η`, for the field for `rc` and every real `ε` with `|ε - εc| < η`.
     By item 3, for `r ∈ (0, 1)` and `ε ∈ [0, 1]` the stable and unstable equilibria then
     alternate in the same order as for `rc` and `εc`.

   Let `Pc` be an equilibrium for `rc ∈ (0, 1)` and `εc ∈ [0, 1]`. The next two statements are
   local: they describe the zeros of the field near `Pc`.
   * If `f'(Pc) ≠ 0`, there are `δ > 0` with `(Pc - δ, Pc + δ) ⊆ (0, 1)` and `η > 0` such that,
     for every real `r` with `|r - rc| < η`, the field for `r` and `εc` has exactly one zero in
     `(Pc - δ, Pc + δ)` and its derivative has the sign of `f'(Pc)` on that interval; the same
     holds, with some `δ` and `η`, for every real `ε` with `|ε - εc| < η` and the field for `rc`
     and `ε`.
   * If `f'(Pc) = 0` and `f''(Pc) ≠ 0`, there are `δ > 0` with `(Pc - δ, Pc + δ) ⊆ (0, 1)` and
     `η > 0` such that `Pc` is the only zero of `f` in `(Pc - δ, Pc + δ)` and, for every real `r`
     with `0 < |r - rc| < η`, the field for `r` and `εc` has there exactly two zeros, one on each
     side of `Pc` and with derivatives of opposite signs, when `(r - rc) f''(Pc) > 0`, and none
     when `(r - rc) f''(Pc) < 0`. If also `π'(Pc) ≠ 0`, the same holds for the field for `rc` and
     `ε`, with `(ε - εc) f''(Pc) π'(Pc)` in place of `(r - rc) f''(Pc)` and some `δ` and `η`.
5. If `π > 0` on `[0, p*)`, then for every `δ > 0` there is `r₀ ∈ (0, 1)` such that every
   equilibrium for every `0 < r < r₀` and `0 ≤ ε ≤ 1` lies in `(p* - δ, p*)`.

Source: N. A. Balabanova and M. H. Duong, *Adaptive dynamics for individual payoff game-theoretic
models of vaccination*, arXiv:2411.09519v3 (2024): eqs. (2.3) and (2.6) for `E` and `f`;
Theorem 3.1 and Remark 3.3 for items 1 and 2, where the upper bound on `P₀` also involves
`(π')⁻¹((1 - r) / ε)`; the paragraph after Lemma 3.4, for an equilibrium being Nash when
deviating from it is a loss; Lemma 3.4 for item 3; Observation 4.1, Lemma 4.2, Observation 4.3
and Lemma 4.4 for item 4; Remark 3.2 for the limits and the absence of bounds independent of `r`
and `ε`, where the limit as `r → 1` is given as `0`, and with `π > 0` on `[0, p*)` in place of the
source's `0 < π < 1` on `[0, 1]`; Section 4.1 for the equilibria at `r = 1`, which solve
`π(P) - 1 = ε π'(P) (1 - P)`. Standard; not stated in the cited source: the exponential decay
estimate (Lyapunov's indirect method), the conditions `f'(Pc) ≠ 0`, `f''(Pc) ≠ 0` and
`π'(Pc) ≠ 0` for persistence and saddle-node bifurcation, and the persistence of the number of
equilibria when all are hyperbolic. Not stated in the cited source either: the comparison
`E(P₀, P₀) < E(0, P₀)` and the points with `π'(P) = 0` in the diagram in `ε`. -/
theorem equilibria_and_saddleNode_bifurcations (hπ : IsRiskFunction π pstar)
    (hs : ContDiff ℝ ∞ π) :
    -- 1. At least one equilibrium, and every equilibrium in `[0, 1]` lies in `(0, p*)`.
    (∀ r ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Icc (0 : ℝ) 1,
      (∃ P ∈ Ioo 0 pstar, adaptiveField r ε π P = 0) ∧
      ∀ P ∈ Icc (0 : ℝ) 1, adaptiveField r ε π P = 0 → P ∈ Ioo 0 pstar) ∧
    -- 2. Convex risk functions.
    (ConvexOn ℝ (Icc 0 1) π →
      (∀ r ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Icc (0 : ℝ) 1, ∃ P₀ ∈ Ioo 0 pstar,
        adaptiveField r ε π P₀ = 0 ∧
        (∀ P ∈ Icc (0 : ℝ) 1, adaptiveField r ε π P = 0 → P = P₀) ∧
        (∀ P ∈ Icc (0 : ℝ) 1, (P < P₀ → 0 < adaptiveField r ε π P) ∧
          (P₀ < P → adaptiveField r ε π P < 0)) ∧
        deriv (adaptiveField r ε π) P₀ < 0 ∧
        (∃ δ C α : ℝ, 0 < δ ∧ 0 < C ∧ 0 < α ∧ ∀ x : ℝ → ℝ,
          (∀ t, 0 ≤ t → HasDerivAt x (adaptiveField r ε π (x t)) t) → |x 0 - P₀| < δ →
            ∀ t, 0 ≤ t → |x t - P₀| ≤ C * Real.exp (-(α * t)) * |x 0 - P₀|) ∧
        (∀ P ∈ Icc (0 : ℝ) 1, payoff r π P (ε * P + (1 - ε) * P₀) ≤ payoff r π P₀ P₀ ∧
          (0 < ε → P ≠ P₀ → payoff r π P (ε * P + (1 - ε) * P₀) < payoff r π P₀ P₀)) ∧
        (0 < ε → payoff r π P₀ P₀ < payoff r π 0 P₀) ∧
        (∃! x, x ∈ Icc (0 : ℝ) 1 ∧ π x = r) ∧ ∀ x ∈ Icc (0 : ℝ) 1, π x = r → x ≤ P₀) ∧
      (∀ ε ∈ Icc (0 : ℝ) 1, ∀ r₁ ∈ Ioo (0 : ℝ) 1, ∀ r₂ ∈ Ioo (0 : ℝ) 1,
        ∀ P₁ ∈ Icc (0 : ℝ) 1, ∀ P₂ ∈ Icc (0 : ℝ) 1, r₁ < r₂ →
          adaptiveField r₁ ε π P₁ = 0 → adaptiveField r₂ ε π P₂ = 0 → P₂ < P₁) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, ∀ ε₁ ∈ Icc (0 : ℝ) 1, ∀ ε₂ ∈ Icc (0 : ℝ) 1,
        ∀ P₁ ∈ Icc (0 : ℝ) 1, ∀ P₂ ∈ Icc (0 : ℝ) 1, ε₁ < ε₂ →
          adaptiveField r ε₁ π P₁ = 0 → adaptiveField r ε₂ π P₂ = 0 → P₁ < P₂) ∧
      (∀ ε ∈ Icc (0 : ℝ) 1, ∃ P₁ ∈ Ico 0 pstar, π P₁ - ε * deriv π P₁ * (1 - P₁) = 1 ∧
        (∀ P ∈ Icc (0 : ℝ) 1, π P - ε * deriv π P * (1 - P) = 1 → P = P₁) ∧
        (P₁ = 0 ↔ ε = 0) ∧
        (∀ r ∈ Ioo (0 : ℝ) 1, ∀ P ∈ Icc (0 : ℝ) 1, adaptiveField r ε π P = 0 → P₁ < P) ∧
        ∀ δ > 0, ∃ r₁ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo r₁ 1, ∀ P ∈ Icc (0 : ℝ) 1,
          adaptiveField r ε π P = 0 → P < P₁ + δ) ∧
      ((∀ p ∈ Ico 0 pstar, 0 < π p) → ∀ a b : ℝ,
        (∀ r ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Icc (0 : ℝ) 1, ∀ P ∈ Icc (0 : ℝ) 1,
          adaptiveField r ε π P = 0 → a ≤ P ∧ P ≤ b) → a ≤ 0 ∧ pstar ≤ b)) ∧
    -- 3. Non-degenerate equilibria: an odd number, alternately stable and unstable.
    (∀ r ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Icc (0 : ℝ) 1,
      (∀ P ∈ Icc (0 : ℝ) 1, adaptiveField r ε π P = 0 → deriv (adaptiveField r ε π) P ≠ 0) →
      {P ∈ Icc (0 : ℝ) 1 | adaptiveField r ε π P = 0}.Finite ∧
      Odd {P ∈ Icc (0 : ℝ) 1 | adaptiveField r ε π P = 0}.ncard ∧
      ∀ P ∈ Icc (0 : ℝ) 1, adaptiveField r ε π P = 0 →
        (deriv (adaptiveField r ε π) P < 0 ↔
          Even {Q ∈ Icc (0 : ℝ) 1 | adaptiveField r ε π Q = 0 ∧ Q < P}.ncard)) ∧
    -- 4. Bifurcation diagrams in `r` and in `ε`.
    (∀ ε ∈ Icc (0 : ℝ) 1,
      {x : ℝ × ℝ | x.1 ∈ Ioo 0 1 ∧ x.2 ∈ Icc 0 1 ∧ adaptiveField x.1 ε π x.2 = 0} =
        (fun P => (π P - ε * deriv π P * (1 - P), P)) ''
          {P ∈ Icc (0 : ℝ) 1 | π P - ε * deriv π P * (1 - P) ∈ Ioo 0 1}) ∧
    (∀ r ∈ Ioo (0 : ℝ) 1,
      {x : ℝ × ℝ | x.1 ∈ Icc 0 1 ∧ x.2 ∈ Icc 0 1 ∧ adaptiveField r x.1 π x.2 = 0} =
        (fun P => ((π P - r) / (deriv π P * (1 - P)), P)) ''
            {P ∈ Icc (0 : ℝ) 1 | deriv π P * (1 - P) ≠ 0 ∧
              (π P - r) / (deriv π P * (1 - P)) ∈ Icc 0 1} ∪
          Icc 0 1 ×ˢ {P ∈ Ico (0 : ℝ) pstar | deriv π P = 0 ∧ π P = r}) ∧
    -- 4. Bifurcations as `r` varies.
    (∀ ε ∈ Icc (0 : ℝ) 1, ∀ rc ∈ Ioo (0 : ℝ) 1,
      (∀ P ∈ Icc (0 : ℝ) 1, adaptiveField rc ε π P = 0 → deriv (adaptiveField rc ε π) P ≠ 0) →
      ∃ η > 0, ∀ r, |r - rc| < η →
        (∀ P ∈ Icc (0 : ℝ) 1, adaptiveField r ε π P = 0 → deriv (adaptiveField r ε π) P ≠ 0) ∧
        {P ∈ Icc (0 : ℝ) 1 | adaptiveField r ε π P = 0}.ncard =
          {P ∈ Icc (0 : ℝ) 1 | adaptiveField rc ε π P = 0}.ncard) ∧
    (∀ ε ∈ Icc (0 : ℝ) 1, ∀ rc ∈ Ioo (0 : ℝ) 1, ∀ Pc ∈ Icc (0 : ℝ) 1,
      adaptiveField rc ε π Pc = 0 →
      (deriv (adaptiveField rc ε π) Pc ≠ 0 →
        ∃ δ > 0, Ioo (Pc - δ) (Pc + δ) ⊆ Ioo 0 1 ∧ ∃ η > 0, ∀ r, |r - rc| < η →
          (∃! P, P ∈ Ioo (Pc - δ) (Pc + δ) ∧ adaptiveField r ε π P = 0) ∧
          ∀ P ∈ Ioo (Pc - δ) (Pc + δ),
            0 < deriv (adaptiveField r ε π) P * deriv (adaptiveField rc ε π) Pc) ∧
      (deriv (adaptiveField rc ε π) Pc = 0 → deriv (deriv (adaptiveField rc ε π)) Pc ≠ 0 →
        ∃ δ > 0, Ioo (Pc - δ) (Pc + δ) ⊆ Ioo 0 1 ∧ ∃ η > 0,
          {P ∈ Ioo (Pc - δ) (Pc + δ) | adaptiveField rc ε π P = 0} = {Pc} ∧
          ∀ r, |r - rc| < η → r ≠ rc →
            (0 < (r - rc) * deriv (deriv (adaptiveField rc ε π)) Pc →
              ∃ a ∈ Ioo (Pc - δ) Pc, ∃ b ∈ Ioo Pc (Pc + δ),
                {P ∈ Ioo (Pc - δ) (Pc + δ) | adaptiveField r ε π P = 0} = {a, b} ∧
                deriv (adaptiveField r ε π) a * deriv (adaptiveField r ε π) b < 0) ∧
            ((r - rc) * deriv (deriv (adaptiveField rc ε π)) Pc < 0 →
              {P ∈ Ioo (Pc - δ) (Pc + δ) | adaptiveField r ε π P = 0} = ∅))) ∧
    -- 4. Bifurcations as `ε` varies.
    (∀ r ∈ Ioo (0 : ℝ) 1, ∀ εc ∈ Icc (0 : ℝ) 1,
      (∀ P ∈ Icc (0 : ℝ) 1, adaptiveField r εc π P = 0 → deriv (adaptiveField r εc π) P ≠ 0) →
      ∃ η > 0, ∀ ε, |ε - εc| < η →
        (∀ P ∈ Icc (0 : ℝ) 1, adaptiveField r ε π P = 0 → deriv (adaptiveField r ε π) P ≠ 0) ∧
        {P ∈ Icc (0 : ℝ) 1 | adaptiveField r ε π P = 0}.ncard =
          {P ∈ Icc (0 : ℝ) 1 | adaptiveField r εc π P = 0}.ncard) ∧
    (∀ r ∈ Ioo (0 : ℝ) 1, ∀ εc ∈ Icc (0 : ℝ) 1, ∀ Pc ∈ Icc (0 : ℝ) 1,
      adaptiveField r εc π Pc = 0 →
      (deriv (adaptiveField r εc π) Pc ≠ 0 →
        ∃ δ > 0, Ioo (Pc - δ) (Pc + δ) ⊆ Ioo 0 1 ∧ ∃ η > 0, ∀ ε, |ε - εc| < η →
          (∃! P, P ∈ Ioo (Pc - δ) (Pc + δ) ∧ adaptiveField r ε π P = 0) ∧
          ∀ P ∈ Ioo (Pc - δ) (Pc + δ),
            0 < deriv (adaptiveField r ε π) P * deriv (adaptiveField r εc π) Pc) ∧
      (deriv (adaptiveField r εc π) Pc = 0 → deriv (deriv (adaptiveField r εc π)) Pc ≠ 0 →
        deriv π Pc ≠ 0 →
        ∃ δ > 0, Ioo (Pc - δ) (Pc + δ) ⊆ Ioo 0 1 ∧ ∃ η > 0,
          {P ∈ Ioo (Pc - δ) (Pc + δ) | adaptiveField r εc π P = 0} = {Pc} ∧
          ∀ ε, |ε - εc| < η → ε ≠ εc →
            (0 < (ε - εc) * (deriv (deriv (adaptiveField r εc π)) Pc * deriv π Pc) →
              ∃ a ∈ Ioo (Pc - δ) Pc, ∃ b ∈ Ioo Pc (Pc + δ),
                {P ∈ Ioo (Pc - δ) (Pc + δ) | adaptiveField r ε π P = 0} = {a, b} ∧
                deriv (adaptiveField r ε π) a * deriv (adaptiveField r ε π) b < 0) ∧
            ((ε - εc) * (deriv (deriv (adaptiveField r εc π)) Pc * deriv π Pc) < 0 →
              {P ∈ Ioo (Pc - δ) (Pc + δ) | adaptiveField r ε π P = 0} = ∅))) ∧
    -- The limit `r → 0`.
    ((∀ p ∈ Ico 0 pstar, 0 < π p) → ∀ δ > 0, ∃ r₀ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo 0 r₀,
      ∀ ε ∈ Icc (0 : ℝ) 1, ∀ P ∈ Icc (0 : ℝ) 1,
        adaptiveField r ε π P = 0 → pstar - δ < P ∧ P < pstar) := by
  have hC1 : ContDiff ℝ 1 π := hs.of_le (by norm_cast)
  have hC2 : ContDiff ℝ 2 π := hs.of_le (by norm_cast)
  have hC3 : ContDiff ℝ 3 π := hs.of_le (by norm_cast)
  have hd : Differentiable ℝ π := hC1.differentiable one_ne_zero
  -- Equilibria lie in `(0, p*) ⊆ (0, 1)`, so a small interval around one lies in `(0, 1)`.
  have hnbhd : ∀ r ε Pc, r ∈ Ioo (0 : ℝ) 1 → 0 ≤ ε → Pc ∈ Icc (0 : ℝ) 1 →
      adaptiveField r ε π Pc = 0 → 0 < min Pc (1 - Pc) ∧
        ∀ δ, δ ≤ min Pc (1 - Pc) → Ioo (Pc - δ) (Pc + δ) ⊆ Ioo 0 1 := by
    intro r ε Pc hr hε hPc h0
    have hm := (hπ.mem_Ioo_of_adaptiveField_eq_zero hd hr hε hPc h0).1
    have h1 : Pc < 1 := hm.2.trans_le hπ.pstar_le_one
    refine ⟨lt_min hm.1 (by linarith), fun δ hδ x hx => ⟨?_, ?_⟩⟩
    · linarith [hx.1, min_le_left Pc (1 - Pc)]
    · linarith [hx.2, min_le_right Pc (1 - Pc)]
  refine ⟨fun r hr ε hε => ⟨hπ.exists_adaptiveField_eq_zero hC1 hr hε.1,
      fun P hP h0 => (hπ.mem_Ioo_of_adaptiveField_eq_zero hd hr hε.1 hP h0).1⟩,
    fun hconv => ⟨fun r hr ε hε => ?_, fun ε hε r₁ _ r₂ _ P₁ hP₁ P₂ hP₂ hlt h₁ h₂ =>
      hπ.lt_of_lt_r hconv hd hε.1 hlt hP₁ hP₂ h₁ h₂,
      fun r hr ε₁ hε₁ ε₂ _ P₁ hP₁ P₂ hP₂ hlt h₁ h₂ =>
      hπ.lt_of_lt_ε hconv hd hr hε₁.1 hlt hP₁ hP₂ h₁ h₂,
      fun ε hε => hπ.limit_r_one hconv hC1 hε.1,
      fun hpos a b hab => hπ.no_uniform_bounds hconv hC1 hpos hab⟩,
    fun r hr ε hε hnd => hπ.odd_alternating hC1 hr hε.1 hnd,
    fun ε _ => diagram_r hd ε,
    fun r hr => hπ.diagram_ε hd hr,
    fun ε hε rc hrc hnd => global_persistence_r hC2
      (hπ.adaptiveField_zero_pos hd hrc.2 hε.1).ne'
      (by rw [hπ.adaptiveField_of_mem rc ε hd ⟨hπ.pstar_le_one, le_rfl⟩]; linarith [hrc.1]) hnd,
    fun ε hε rc hrc Pc hPc h0 => ⟨fun h1 => ?_, fun h1 h2 => ?_⟩,
    fun r hr εc hεc hnd => global_persistence_ε hC2
      (hπ.adaptiveField_zero_pos hd hr.2 hεc.1).ne'
      (by rw [hπ.adaptiveField_of_mem r εc hd ⟨hπ.pstar_le_one, le_rfl⟩]; linarith [hr.1]) hnd,
    fun r hr εc hεc Pc hPc h0 => ⟨fun h1 => ?_, fun h1 h2 h3 => ?_⟩,
    fun hpos δ hδ => ?_⟩
  · -- 2: the convex case at fixed `r` and `ε`.
    obtain ⟨P₀, hP₀, h0, huniq, hsign⟩ :=
      hπ.existsUnique_adaptiveField_eq_zero hconv hC1 hr hε.1
    have hP₀' : P₀ ∈ Icc (0 : ℝ) 1 := ⟨hP₀.1.le, hP₀.2.le.trans hπ.pstar_le_one⟩
    have hneg := hπ.deriv_adaptiveField_neg hconv hC2 hr hε.1 hP₀' h0
    refine ⟨P₀, hP₀, h0, huniq, hsign, hneg, ?_,
      fun P hP => hπ.payoff_le hconv hd hr hε hP₀' h0 hP,
      fun hε' => hπ.payoff_lt_payoff_zero hconv hd hr hε' hP₀' h0,
      (hπ.existsUnique_eq_and_le hconv hd hr).1,
      fun x hx hxr => (hπ.existsUnique_eq_and_le hconv hd hr).2 ε hε.1 x hx hxr P₀ hP₀' h0⟩
    have hder := hasDerivAt_adaptiveField r ε hC2 P₀
    exact MathlibExt.Analysis.ODE.ScalarStability.scalar_sign_decay_of_hasDerivAt h0 hder
      (by rw [← hder.deriv]; exact hneg)
  · -- 4: persistence in `r`.
    obtain ⟨hm, hsub⟩ := hnbhd rc ε Pc hrc hε.1 hPc h0
    obtain ⟨δ, hδ, hδle, η, hη, h⟩ := persistence_r hC2 hm h0 h1
    exact ⟨δ, hδ, hsub δ hδle, η, hη, h⟩
  · -- 4: saddle-node in `r`.
    obtain ⟨hm, hsub⟩ := hnbhd rc ε Pc hrc hε.1 hPc h0
    obtain ⟨δ, hδ, hδle, η, hη, h⟩ := saddleNode_r hC3 hm h0 h1 h2
    exact ⟨δ, hδ, hsub δ hδle, η, hη, h⟩
  · -- 4: persistence in `ε`.
    obtain ⟨hm, hsub⟩ := hnbhd r εc Pc hr hεc.1 hPc h0
    obtain ⟨δ, hδ, hδle, η, hη, h⟩ := persistence_ε hC2 hm h0 h1
    exact ⟨δ, hδ, hsub δ hδle, η, hη, h⟩
  · -- 4: saddle-node in `ε`.
    obtain ⟨hm, hsub⟩ := hnbhd r εc Pc hr hεc.1 hPc h0
    have h1P : 0 < 1 - Pc := by
      have := (hπ.mem_Ioo_of_adaptiveField_eq_zero hd hr hεc.1 hPc h0).1
      linarith [this.2.trans_le hπ.pstar_le_one]
    obtain ⟨δ, hδ, hδle, η, hη, hsingle, h⟩ :=
      saddleNode_ε hC3 hm h0 h1 h2 (mul_ne_zero h3 h1P.ne')
    refine ⟨δ, hδ, hsub δ hδle, η, hη, hsingle, fun ε hε hne => ⟨fun hpos => ?_, fun hneg => ?_⟩⟩
    · refine (h ε hε hne).1 ?_
      have := mul_pos hpos h1P
      nlinarith
    · refine (h ε hε hne).2 ?_
      have := mul_neg_of_neg_of_pos hneg h1P
      nlinarith
  · -- The limit `r → 0`.
    obtain ⟨r₀, hr₀, h⟩ := hπ.limit_r_zero hd hpos hδ
    exact ⟨r₀, hr₀, fun r hr ε hε => h r hr ε hε.1⟩

end Domains.Biology.Epidemiology.VaccinationAdaptiveDynamics
