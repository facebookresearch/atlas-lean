/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.TruncatedOrderEpistasis
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Order.Basic

/-! # Weak-mutation pathway probability on an affinity landscape -/

@[expose] public section

namespace WantedExt.Biology.WeakMutationPathwayProbabilityWanted

open Domains.Biology.PopulationGenetics.TruncatedOrderEpistasis
open Filter Topology
open scoped BigOperators

/-- Log affinity `y = -log₁₀ K_D` of a variant for an antigen, where `K_D` is the
dissociation constant and `y` the log affinity. -/
noncomputable def logAffinity (KD : ℝ) : ℝ := -Real.logb 10 KD

/-- Affinity gain `Δ^{ag}_{s,t} = y^{ag}_t - y^{ag}_s` of a step from `s` to `t`, where
`y^{ag}_s = -log₁₀ K^{ag}_{D,s}` is the log affinity from the dissociation constant
`K^{ag}_{D,s}`. -/
noncomputable def affinityGain {L : ℕ} {Ag : Type*} (KD : Ag → Variant L → ℝ)
    (ag : Ag) (s t : Variant L) : ℝ :=
  logAffinity (KD ag t) - logAffinity (KD ag s)

/-- Step probability `p_step(σ, N) = (1 - e^{-σ}) / (1 - e^{-Nσ})` with selection
coefficient `σ` and effective population size `N`, with value `1 / N`
at `σ = 0` (the neutral fixation probability). -/
noncomputable def stepProb (σ : ℝ) (N : ℕ) : ℝ :=
  if σ = 0 then (N : ℝ)⁻¹ else (1 - Real.exp (-σ)) / (1 - Real.exp (-(N : ℝ) * σ))

/-- `t` carries exactly one more somatic mutation than `s` (no back mutation). -/
def IsSingleStep {L : ℕ} (s t : Variant L) : Prop :=
  s ⊂ t ∧ t.card = s.card + 1

/-- Step matrix `P^{ag}` for antigen `ag` with selection strength `γ` and population size
`N`: `p_step(γ Δ^{ag}_{s,t}, N)` on single steps, `0` otherwise. -/
noncomputable def stepMatrix (L : ℕ) {Ag : Type*} (KD : Ag → Variant L → ℝ)
    (ag : Ag) (γ : ℝ) (N : ℕ) : Matrix (Variant L) (Variant L) ℝ := by
  classical
  exact fun s t => if IsSingleStep s t then stepProb (γ * affinityGain KD ag s t) N else 0

/-- A mutational path from germline to somatic in `L` single steps: `p 0 = ∅` (germline),
`p (Fin.last L) = Finset.univ` (somatic), each consecutive pair a single step. -/
def IsPath (L : ℕ) (p : Fin (L + 1) → Variant L) : Prop :=
  p 0 = ∅ ∧ p (Fin.last L) = Finset.univ ∧ ∀ i : Fin L, IsSingleStep (p i.castSucc) (p i.succ)

/-- Weight of a path under antigen sequence `ags`: the product over `i : Fin L` of the
step probabilities, step `i` from `p i.castSucc` to `p i.succ` using antigen `ags i`. -/
noncomputable def pathWeight (L : ℕ) {Ag : Type*} (KD : Ag → Variant L → ℝ)
    (ags : Fin L → Ag) (γ : ℝ) (N : ℕ) (p : Fin (L + 1) → Variant L) : ℝ :=
  ∏ (i : Fin L), stepMatrix L KD (ags i) γ N (p i.castSucc) (p i.succ)

/-- Total weight `P_tot`: the sum of path weights over all germline-to-somatic paths. -/
noncomputable def totalWeight (L : ℕ) {Ag : Type*} (KD : Ag → Variant L → ℝ)
    (ags : Fin L → Ag) (γ : ℝ) (N : ℕ) : ℝ := by
  classical
  exact ∑ p ∈ Finset.univ.filter (IsPath L), pathWeight L KD ags γ N p

/-- Ordered product `∏_{i=1}^L P^{ag_i}` of the step matrices, factor `i : Fin L` equal to
`P^{ags i}` in `Fin` order. -/
noncomputable def matrixProduct (L : ℕ) {Ag : Type*} (KD : Ag → Variant L → ℝ)
    (ags : Fin L → Ag) (γ : ℝ) (N : ℕ) : Matrix (Variant L) (Variant L) ℝ :=
  (List.ofFn (fun i : Fin L => stepMatrix L KD (ags i) γ N)).prod

/-- A strictly uphill path: every step has positive affinity gain under its step antigen. -/
def IsUphillPath (L : ℕ) {Ag : Type*} (KD : Ag → Variant L → ℝ)
    (ags : Fin L → Ag) (p : Fin (L + 1) → Variant L) : Prop :=
  IsPath L p ∧ ∀ i : Fin L, 0 < affinityGain KD (ags i) (p i.castSucc) (p i.succ)

/-- The number of strictly uphill germline-to-somatic paths under `ags`. -/
noncomputable def uphillCount (L : ℕ) {Ag : Type*} (KD : Ag → Variant L → ℝ)
    (ags : Fin L → Ag) : ℕ := by
  classical
  exact (Finset.univ.filter (IsUphillPath L KD ags)).card

/-- **Weak-mutation pathway probability on an affinity landscape.** On the `2 ^ L` variants
between germline (`∅`) and somatic (`Finset.univ`) sequence, with log affinities
`y^{ag}_s = -log₁₀ K^{ag}_{D,s}`, selection coefficients `σ = γ Δ^{ag}_{s,t}` and step
probabilities `p_step(σ, N) = (1 - e^{-σ}) / (1 - e^{-Nσ})`, the total weight of all
mutational paths from germline to somatic sequence under antigen contexts `ag_1, …, ag_L`
equals the germline-to-somatic entry of the ordered matrix product `∏_{i=1}^L P^{ag_i}`.
In the strong-selection limit `N → ∞`, `γ → ∞`, each step probability tends to the
indicator of `Δ > 0`, and the total weight tends to the number of strictly uphill paths.
The `σ = 0` value `1 / N`, the hypotheses `0 < γ`, `0 < N` and `0 < K^{ag}_{D,s}` and the
germline/somatic endpoints make explicit the source's setting.

Source: A. M. Phillips et al., "Binding affinity landscapes constrain the evolution of
broadly neutralizing anti-influenza antibodies", eLife 10 (2021), e71393, Equations (11)–(14),
Materials and methods sections "Selection models" and "Scenario, mutation, and variant
probabilities", https://doi.org/10.7554/eLife.71393. -/
public theorem_wanted weakMutationPathwayProbability
    (L : ℕ) (Ag : Type*) (KD : Ag → Variant L → ℝ) (ags : Fin L → Ag)
    (γ : ℝ) (N : ℕ)
    (hγ : 0 < γ) (hN : 0 < N) (hKD : ∀ ag s, 0 < KD ag s) :
    totalWeight L KD ags γ N = matrixProduct L KD ags γ N ∅ Finset.univ ∧
    (∀ Δ : ℝ, 0 < Δ →
      Filter.Tendsto (fun gn : ℝ × ℕ => stepProb (gn.1 * Δ) gn.2)
        (atTop ×ˢ atTop) (𝓝 1)) ∧
    (∀ Δ : ℝ, Δ ≤ 0 →
      Filter.Tendsto (fun gn : ℝ × ℕ => stepProb (gn.1 * Δ) gn.2)
        (atTop ×ˢ atTop) (𝓝 0)) ∧
    Filter.Tendsto (fun gn : ℝ × ℕ => totalWeight L KD ags gn.1 gn.2)
      (atTop ×ˢ atTop) (𝓝 ((uphillCount L KD ags : ℕ) : ℝ))

end WantedExt.Biology.WeakMutationPathwayProbabilityWanted
