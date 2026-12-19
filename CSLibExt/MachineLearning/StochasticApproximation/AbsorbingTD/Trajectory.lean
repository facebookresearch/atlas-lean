/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import CSLibExt.Algorithms.Lean.MDP.StochasticShortestPath
public import CSLibExt.MachineLearning.StochasticApproximation.AsyncIteration

/-!
# Finite trajectories and the frozen-table update

This module defines finite completed trajectories, their Borel terminal-return law, and the
frozen-table full-episode update.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped ENNReal
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.Algorithms.Lean.MarkovDecision

namespace Cslib.MachineLearning.StochasticApproximation.AbsorbingTD

variable (S T : Type*) [Fintype S] [Fintype T]

/-- Finite completed skeleton: length `k`, ordered nonterminal string
`s : Fin (k + 1) → S` (nonempty), and terminal state `j : T`. -/
abbrev Skel : Type _ := Σ _k : ℕ, (Fin (_k + 1) → S) × T

/-- Discrete measurable skeleton (countable sum skeleton). -/
instance skelMeas : MeasurableSpace (Skel S T) := ⊤

/-- A completed episode is a skeleton paired with a real Borel return. -/
abbrev Episode : Type _ := Skel S T × ℝ

/-- Model data: transient subkernel `Q`, terminal kernel `U`, start law `μ`,
and real Borel outcome law `ρ j` conditional on terminal `j`. -/
structure ChainData where
  Q : S → S → ℝ
  U : S → T → ℝ
  mu : S → ℝ
  rho : T → Measure ℝ

/-- Terminal `j` is reachable when some completed path makes the defining real product
positive; when mu, Q and U are all nonnegative this is a skeleton of positive weight
ending at `j`, but bare ChainData does not enforce the signs. -/
def TerminalReachable (C : ChainData S T) (j : T) : Prop :=
  ∃ n : ℕ, ∃ s : Fin (n + 1) → S,
    0 < C.mu (s 0) * (∏ ℓ : Fin n, C.Q (s ℓ.castSucc) (s ℓ.succ)) * C.U (s (Fin.last n)) j

/-- Genuine model assumptions: nonnegative normalized combined rows, `μ` a
probability law, each `ρ j` a real Borel probability law, finite second moment
only at reachable terminals. -/
structure IsAbsorbingModel (C : ChainData S T) : Prop where
  Q_nonneg : ∀ s s', 0 ≤ C.Q s s'
  U_nonneg : ∀ s j, 0 ≤ C.U s j
  mu_nonneg : ∀ s, 0 ≤ C.mu s
  row_sum : ∀ s, (∑ s', C.Q s s') + (∑ j, C.U s j) = 1
  mu_sum : ∑ s, C.mu s = 1
  rho_prob : ∀ j, IsProbabilityMeasure (C.rho j)
  rho_second : ∀ j, TerminalReachable S T C j →
    MemLp (fun y => y) 2 (C.rho j)

/-- Scalar skeleton weight under initial distribution `ν`. -/
noncomputable def skelWeight (Q : S → S → ℝ) (U : S → T → ℝ)
    (nu : S → ℝ) (sk : Skel S T) : ℝ≥0∞ :=
  let k := sk.1
  let s := (sk.2).1
  let j := (sk.2).2
  ENNReal.ofReal (nu (s 0)) *
    (∏ ℓ : Fin k, ENNReal.ofReal (Q (s ℓ.castSucc) (s ℓ.succ))) *
    ENNReal.ofReal (U (s (Fin.last k)) j)

/-- Episode law at initial distribution `ν`: countable sum over skeletons of the
scalar weight times the pushforward of `ρ j` under `y ↦ (skeleton, y)`. -/
noncomputable def episodeLaw (C : ChainData S T) (nu : S → ℝ) :
    Measure (Episode S T) :=
  Measure.sum fun sk : Skel S T =>
    skelWeight S T C.Q C.U nu sk •
      Measure.map (fun y : ℝ => (sk, y)) (C.rho sk.2.2)

/-- Point-mass initial law at `i`, used for the value at `i`. -/
noncomputable def diracVec [DecidableEq S] (i : S) : S → ℝ :=
  fun s => if s = i then 1 else 0

/-- Survival mass after `n` transitions under `ν`. -/
noncomputable def survivalProb (Q : S → S → ℝ) (nu : S → ℝ) (n : ℕ) : ℝ :=
  ∑ s : Fin (n + 1) → S, nu (s 0) * ∏ ℓ : Fin n, Q (s ℓ.castSucc) (s ℓ.succ)

/-- Absorption: survival probability under `ν` tends to zero. -/
def IsAbsorbing (Q : S → S → ℝ) (nu : S → ℝ) : Prop :=
  Tendsto (survivalProb S Q nu) atTop (𝓝 0)

/-- Accessibility of `i`: some finite path from `μ`-mass carries positive
weight to `i`. Independent of any visit expectation. -/
def Accessible (C : ChainData S T) (i : S) : Prop :=
  ∃ n : ℕ, ∃ s : Fin (n + 1) → S, s (Fin.last n) = i ∧
    0 < C.mu (s 0) * ∏ ℓ : Fin n, C.Q (s ℓ.castSucc) (s ℓ.succ)

/-- Return coordinate of an episode. -/
def returnCoord : Episode S T → ℝ := Prod.snd

/-- True value of starting at `i`: integral of the actual return coordinate
under the same episode law with initial point mass at `i`. -/
noncomputable def trueValue [DecidableEq S] (C : ChainData S T) (i : S) : ℝ :=
  ∫ ω, returnCoord S T ω ∂episodeLaw S T C (diracVec S i)

/-- Mean one-step reward `h i = ∑ j, U i j * mean (ρ j)`. -/
noncomputable def meanReward (C : ChainData S T) (i : S) : ℝ :=
  ∑ j, C.U i j * ∫ y, y ∂C.rho j

/-- Pathwise visit count of `i` in a skeleton (all visits, repeats kept). -/
noncomputable def visitCount (i : S) (sk : Skel S T) : ℕ := by
  classical
  exact (Finset.univ.filter fun ℓ : Fin (sk.1 + 1) => (sk.2).1 ℓ = i).card

/-- Pathwise increment `G i (v, episode)`: over every internal transition with
current state `i`, add `v next - v i`; at the final visit use `R - v i`.
No averaging over visits. -/
noncomputable def pathIncrement (v : S → ℝ) (ep : Episode S T) (i : S) : ℝ := by
  classical
  exact
    (let sk := ep.1
    let y := ep.2
    let k := sk.1
    let s := (sk.2).1
    (∑ ℓ : Fin k, if s ℓ.castSucc = i then v (s ℓ.succ) - v i else 0) +
      (if s (Fin.last k) = i then y - v i else 0))

/-- Expected visit count `d i`: integral of the pathwise count under the
episode law at `μ`. -/
noncomputable def expectedVisits (C : ChainData S T) (i : S) : ℝ :=
  ∫ ω, (visitCount S T i ω.1 : ℝ) ∂episodeLaw S T C C.mu

/-- Expected increment (first moment): integral of the actual path increment. -/
noncomputable def expectedIncrement (C : ChainData S T) (v : S → ℝ) (i : S) : ℝ :=
  ∫ ω, pathIncrement S T v ω i ∂episodeLaw S T C C.mu

/-- Episode length: number of nonterminal visits `k + 1`. -/
def episodeLength (sk : Skel S T) : ℕ := sk.1 + 1

/-- Fresh independent stream measure: infinite product of the constant episode
law at `μ`. -/
noncomputable def streamMeasure (C : ChainData S T) : Measure (ℕ → Episode S T) :=
  Measure.infinitePi fun _ : ℕ => episodeLaw S T C C.mu

/-- Genuine recursive iterate: `V 0 = V₀`; `V (n+1)` is the previous random
table plus `a n` times the full increment of the `n`-th whole episode. -/
noncomputable def tdIterate (C : ChainData S T) (V₀ : S → ℝ) (a : ℕ → ℝ)
    (ω : ℕ → Episode S T) : ℕ → S → ℝ
  | 0 => V₀
  | n + 1 => fun i => tdIterate C V₀ a ω n i +
      a n * pathIncrement S T (tdIterate C V₀ a ω n) (ω n) i

/-- Pre-episode information at time `n`: only evaluations of coordinates
`k < n` (sup of their comap σ-algebras). Not the full stream `pi`. -/
abbrev preEpisodeMeas (n : ℕ) : MeasurableSpace (ℕ → Episode S T) :=
  ⨆ k : Fin n, MeasurableSpace.comap (fun ω : ℕ → Episode S T => ω k) inferInstance

/-- Rescaled mean map `F v = v + η * D * (Q v + h - v)` with `D = diag d`. -/
noncomputable def rescaledMeanMap (C : ChainData S T) (eta : ℝ) :
    (S → ℝ) → (S → ℝ) :=
  fun v i => v i + eta * expectedVisits S T C i *
    ((∑ s', C.Q i s' * v s') + meanReward S T C i - v i)

/-- Centered path increment at the frozen prior table. -/
noncomputable def centeredNoise (C : ChainData S T) (v : S → ℝ)
    (ep : Episode S T) (i : S) : ℝ :=
  pathIncrement S T v ep i - expectedIncrement S T C v i

/-- One-action undiscounted MDP with transient probability `Q` and expected
exit reward `h`, for reuse of the native SSP representation. -/
noncomputable def sspMDP (C : ChainData S T) : MDP S Unit ℝ :=
  ⟨fun s _ => meanReward S T C s, fun s _ s' => C.Q s s'⟩

end Cslib.MachineLearning.StochasticApproximation.AbsorbingTD
