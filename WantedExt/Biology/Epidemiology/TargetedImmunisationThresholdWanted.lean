/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BranchingProcess.GaltonWatson
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Order.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Targeted immunisation thresholds for the contact process on power-law trees
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.TargetedImmunisationThresholdWanted

open MeasureTheory ProbabilityTheory Finset Filter Topology

/-- Index of a potential directed infection arrow: the parent vertex `u`, the child slot `i`
(the arrow runs between `u` and `u ++ [i]`), and the direction (`true` = parent to child,
`false` = child to parent). -/
abbrev EdgeIdx := List ℕ × ℕ × Bool

/-- Cumulative time of the `j`-th potential infection arrow along the edge `e`, from the
inter-arrival times `arrT`. At infection rate `lam` the arrow occurs at
`arrTime arrT e j ω / lam`. -/
def arrTime {Ω : Type*} (arrT : EdgeIdx → ℕ → Ω → ℝ)
    (e : EdgeIdx) (j : ℕ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.range (j + 1), arrT e n ω

/-- Cumulative time of the `j`-th recovery mark at the vertex `v`, from the inter-arrival
times `recT`. -/
def recTime {Ω : Type*} (recT : List ℕ → ℕ → Ω → ℝ)
    (v : List ℕ) (j : ℕ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.range (j + 1), recT v n ω

/-- The truncated (`imm = false`) or immunised (`imm = true`) Galton–Watson tree with
offspring counts `ξ` and threshold `T`: `v` is a vertex when every strict ancestor has at
most `T` offspring and each child index is in range; under immunisation `v` itself must
also have at most `T` offspring (vertices with more are removed with their descendants),
while under truncation such vertices stay but have no children. The root `[]` is always a
vertex under truncation. -/
def inTree {Ω : Type*} (ξ : List ℕ → Ω → ℕ) (T : ℕ) (imm : Bool)
    (v : List ℕ) (ω : Ω) : Prop :=
  (∀ (u : List ℕ) (i : ℕ) (w : List ℕ), v = u ++ [i] ++ w → i < ξ u ω ∧ ξ u ω ≤ T) ∧
    (imm = true → ξ v ω ≤ T)

/-- One hop of an infection path: consecutive vertices together with the directed edge
index and the arrow event carrying the infection. -/
structure InfectHop where
  src : List ℕ
  dst : List ℕ
  edge : EdgeIdx
  ev : ℕ

/-- One step of an infection path: from `a` to the adjacent tree vertex `b` via the `j`-th
potential arrow along `e`, occurring at time `arrTime arrT e j ω / lam` after the previous
time `tPrev` (with `0 ≤ tPrev`), while `a` has no recovery mark in between. -/
def IsInfectStep {Ω : Type*} (arrT : EdgeIdx → ℕ → Ω → ℝ)
    (recT : List ℕ → ℕ → Ω → ℝ) (tree : List ℕ → Ω → Prop)
    (lam tPrev : ℝ) (a b : List ℕ) (e : EdgeIdx) (j : ℕ) (ω : Ω) : Prop :=
  tree a ω ∧ tree b ω ∧ 0 ≤ tPrev ∧
    (∃ i : ℕ, (e = (a, i, true) ∧ b = a ++ [i]) ∨
      (e = (b, i, false) ∧ a = b ++ [i])) ∧
    tPrev ≤ arrTime arrT e j ω / lam ∧
    ∀ m : ℕ, recTime recT a m ω ∉ Set.Ioo tPrev (arrTime arrT e j ω / lam)

/-- A chain of hops is a valid infection path from time `tPrev` onwards: every hop is a
valid step at the running time, consecutive hops chain, and time advances along arrows. -/
def IsInfectChain {Ω : Type*} (arrT : EdgeIdx → ℕ → Ω → ℝ)
    (recT : List ℕ → ℕ → Ω → ℝ) (tree : List ℕ → Ω → Prop)
    (lam : ℝ) (ω : Ω) (hops : List InfectHop) (tPrev : ℝ) : Prop :=
  match hops with
  | [] => True
  | h :: t =>
      IsInfectStep arrT recT tree lam tPrev h.src h.dst h.edge h.ev ω ∧
        (match t with
          | [] => True
          | h2 :: _ => h2.src = h.dst) ∧
        IsInfectChain arrT recT tree lam ω t (arrTime arrT h.edge h.ev ω / lam)

/-- `v` is ever infected (starting from only the root infected at time `0`): there is a
nonempty chain of hops from the root to `v` forming a valid infection path. -/
def everInfected {Ω : Type*} (arrT : EdgeIdx → ℕ → Ω → ℝ)
    (recT : List ℕ → ℕ → Ω → ℝ) (tree : List ℕ → Ω → Prop)
    (lam : ℝ) (v : List ℕ) (ω : Ω) : Prop :=
  ∃ (hops : List InfectHop) (hne : hops ≠ []),
    (hops.head hne).src = [] ∧
      (hops.getLast hne).dst = v ∧ IsInfectChain arrT recT tree lam ω hops 0

/-- The (annealed) survival probability `P^T_surv(λ)` of the contact process with infection
rate `lam`, started from only the root infected, on the truncated (`imm = false`) or
immunised (`imm = true`) Galton–Watson tree with offspring counts `ξ`, threshold `T`,
arrow clocks `arrT` and recovery clocks `recT`: the `P`-probability that infinitely many
vertices are ever infected. `P.real` takes values in `[0, 1]` for a probability
measure. -/
noncomputable def survProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : List ℕ → Ω → ℕ) (arrT : EdgeIdx → ℕ → Ω → ℝ)
    (recT : List ℕ → ℕ → Ω → ℝ) (T : ℕ) (imm : Bool) (lam : ℝ) : ℝ :=
  P.real {ω | {v | everInfected arrT recT (fun v ω => inTree ξ T imm v ω) lam v ω}.Infinite}

/-- The critical constant `ρ_c = ((3-τ)/((τ-2)c⋆))^{1/(3-τ)}` of the `τ < 2.5` regime
(Fernley and Jacob 2024, Proposition 4.1, Eq. (def_rho_c)). -/
noncomputable def rhoCrit (τ cstar : ℝ) : ℝ :=
  ((3 - τ) / ((τ - 2) * cstar)) ^ (1 / (3 - τ))

/-- **Targeted immunisation thresholds for the contact process on power-law trees.**
The offspring law is supercritical with tail `P(X ≥ k) ~ cstar * k^(2-τ)`,
where `τ > 2` and `cstar > 0`. The offspring counts, rate-one exponential
arrow inter-arrivals and recovery inter-arrivals are jointly independent.
The contact process starts with only the root infected, recovers at rate one,
and infects each healthy neighbour at rate `lam`.

For `T(lam) → ∞` as `lam → 0⁺`, the conclusions hold for both truncation
(`imm = false`) and targeted immunisation (`imm = true`):
* For `τ < 2.5`, extinction occurs below any constant `ρ₁ < rhoCrit τ cstar`
  times `lam^(-1/(3-τ))`.
* For `τ ≤ 2.5`, above any constant `ρ₂ > rhoCrit τ cstar` times that scale,
  survival is bounded above and below by positive multiples of
  `lam^((τ-2)/(3-τ))`. This includes the endpoint refinement of Proposition 4.1.
* For `τ = 2.5`, fixed positive threshold constants give extinction below
  `ρ₁ * lam^(-2)` and survival of order `lam` above `ρ₂ * lam^(-2)`.
* For `2.5 < τ ≤ 3` and every `δ > 0`, survival is
  `O(exp(-lam^(-2+δ)))` below `ρ₁ * lam^(-2) * log(1/lam)`, and of order
  `lam^(2*τ-4) / log(1/lam)^(τ-2)` above `ρ₂` times the same scale.
* For `τ > 3` and every `C > 0`, survival is `O(lam^C)` below
  `ρ₁ * lam^(-2) * log(1/lam)^2`, and of order
  `lam^(2*τ-4) / log(1/lam)^(2*τ-4)` above `ρ₂` times the same scale.

All threshold and positive comparison constants are chosen before `T` and `imm`.
The estimates are eventual pointwise implications: each qualifying small positive
`lam` satisfies its bound even when `T` oscillates across the threshold.
The neighbourhood witnessing eventuality may depend on `T`.

Source: J. Fernley and E. Jacob, "Targeted immunization thresholds for the contact
process on power-law trees", Stochastic Processes and their Applications 176 (2024),
104425, https://doi.org/10.1016/j.spa.2024.104425; numbering as in arXiv:2312.04438:
Section 1, main theorem and the claim on immunisation versus truncation;
Proposition 4.1. -/
theorem_wanted targetedImmunisation_threshold
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (ξ : List ℕ → Ω → ℕ)
    (arrT : EdgeIdx → ℕ → Ω → ℝ) (recT : List ℕ → ℕ → Ω → ℝ)
    (hξ : ∀ v : List ℕ, HasLaw (ξ v) ν P)
    (harr : ∀ (e : EdgeIdx) (n : ℕ), HasLaw (arrT e n) (expMeasure 1) P)
    (hrec : ∀ (v : List ℕ) (n : ℕ), HasLaw (recT v n) (expMeasure 1) P)
    (hind : iIndepFun (β := fun _ : List ℕ ⊕ (EdgeIdx × ℕ) ⊕ (List ℕ × ℕ) => ℝ)
      (fun j ω => match j with
        | .inl v => (ξ v ω : ℝ)
        | .inr (.inl (e, n)) => arrT e n ω
        | .inr (.inr (v, n)) => recT v n ω) P)
    (τ cstar : ℝ) (hτ : 2 < τ) (hc : 0 < cstar)
    (htail : Tendsto (fun k : ℕ => ν.real (Set.Ici k) / (cstar * (k : ℝ) ^ (2 - τ)))
      atTop (𝓝 1))
    (hsuper : 1 < MathlibExt.Probability.GaltonWatson.mean ν) :
    (τ < 2.5 → ∀ ρ₁ : ℝ, ρ₁ < rhoCrit τ cstar →
      ∀ (T : ℝ → ℕ), Tendsto T (𝓝[>] (0 : ℝ)) atTop → ∀ imm : Bool,
      ∀ᶠ lam in 𝓝[>] (0 : ℝ), (T lam : ℝ) ≤ ρ₁ * lam ^ (-(1 / (3 - τ))) →
        survProb P ξ arrT recT (T lam) imm lam = 0) ∧
    (τ ≤ 2.5 → ∀ ρ₂ : ℝ, rhoCrit τ cstar < ρ₂ →
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        ∀ (T : ℝ → ℕ), Tendsto T (𝓝[>] (0 : ℝ)) atTop → ∀ imm : Bool,
        ∀ᶠ lam in 𝓝[>] (0 : ℝ), ρ₂ * lam ^ (-(1 / (3 - τ))) ≤ (T lam : ℝ) →
          a * lam ^ ((τ - 2) / (3 - τ)) ≤ survProb P ξ arrT recT (T lam) imm lam ∧
          survProb P ξ arrT recT (T lam) imm lam ≤ b * lam ^ ((τ - 2) / (3 - τ))) ∧
    (τ = 2.5 → ∃ ρ₁ ρ₂ a b : ℝ,
      0 < ρ₁ ∧ 0 < ρ₂ ∧ 0 < a ∧ 0 < b ∧
        ∀ (T : ℝ → ℕ), Tendsto T (𝓝[>] (0 : ℝ)) atTop → ∀ imm : Bool,
        ∀ᶠ lam in 𝓝[>] (0 : ℝ),
          ((T lam : ℝ) ≤ ρ₁ * lam ^ (-2 : ℝ) →
            survProb P ξ arrT recT (T lam) imm lam = 0) ∧
          (ρ₂ * lam ^ (-2 : ℝ) ≤ (T lam : ℝ) →
            a * lam ≤ survProb P ξ arrT recT (T lam) imm lam ∧
            survProb P ξ arrT recT (T lam) imm lam ≤ b * lam)) ∧
    (2.5 < τ → τ ≤ 3 → ∀ δ : ℝ, 0 < δ →
      ∃ ρ₁ ρ₂ K a b : ℝ,
        0 < ρ₁ ∧ 0 < ρ₂ ∧ 0 < K ∧ 0 < a ∧ 0 < b ∧
          ∀ (T : ℝ → ℕ), Tendsto T (𝓝[>] (0 : ℝ)) atTop → ∀ imm : Bool,
          ∀ᶠ lam in 𝓝[>] (0 : ℝ),
            ((T lam : ℝ) ≤ ρ₁ * lam ^ (-2 : ℝ) * Real.log (1 / lam) →
              survProb P ξ arrT recT (T lam) imm lam ≤
                K * Real.exp (-(lam ^ (-2 + δ)))) ∧
            (ρ₂ * lam ^ (-2 : ℝ) * Real.log (1 / lam) ≤ (T lam : ℝ) →
              a * (lam ^ (2 * τ - 4) / Real.log (1 / lam) ^ (τ - 2)) ≤
                survProb P ξ arrT recT (T lam) imm lam ∧
              survProb P ξ arrT recT (T lam) imm lam ≤
                b * (lam ^ (2 * τ - 4) / Real.log (1 / lam) ^ (τ - 2)))) ∧
    (3 < τ → ∀ C : ℝ, 0 < C →
      ∃ ρ₁ ρ₂ K a b : ℝ,
        0 < ρ₁ ∧ 0 < ρ₂ ∧ 0 < K ∧ 0 < a ∧ 0 < b ∧
          ∀ (T : ℝ → ℕ), Tendsto T (𝓝[>] (0 : ℝ)) atTop → ∀ imm : Bool,
          ∀ᶠ lam in 𝓝[>] (0 : ℝ),
            ((T lam : ℝ) ≤ ρ₁ * lam ^ (-2 : ℝ) * Real.log (1 / lam) ^ (2 : ℝ) →
              survProb P ξ arrT recT (T lam) imm lam ≤ K * lam ^ C) ∧
            (ρ₂ * lam ^ (-2 : ℝ) * Real.log (1 / lam) ^ (2 : ℝ) ≤ (T lam : ℝ) →
              a * (lam ^ (2 * τ - 4) / Real.log (1 / lam) ^ (2 * τ - 4)) ≤
                survProb P ξ arrT recT (T lam) imm lam ∧
              survProb P ξ arrT recT (T lam) imm lam ≤
                b * (lam ^ (2 * τ - 4) / Real.log (1 / lam) ^ (2 * τ - 4))))

end WantedExt.Biology.Epidemiology.TargetedImmunisationThresholdWanted
