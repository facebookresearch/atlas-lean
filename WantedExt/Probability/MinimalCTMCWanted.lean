/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- Jump probabilities, with an absorbing identity row when the exit rate is zero. -/
noncomputable def minimalCTMCJumpProbability {I : Type*} (Q : I → I → ℝ)
    (q : I → ℝ≥0) (i j : I) : ℝ≥0∞ := by
  classical
  exact if q i = 0 then if i = j then 1 else 0
    else if i = j then 0 else ENNReal.ofReal (Q i j / (q i : ℝ))

/-- The holding-time law on extended nonnegative times; zero rate gives an infinite hold. -/
noncomputable def minimalCTMCHoldingMeasure (r : ℝ≥0) : Measure ℝ≥0∞ :=
  if r = 0 then Measure.dirac ∞ else (expMeasure (r : ℝ)).map ENNReal.ofReal

/-- The nth jump time is the sum of the first n holding times; the zeroth jump time is zero. -/
noncomputable def minimalCTMCJumpTime {I : Type*}
    (ω : (ℕ → I) × (ℕ → ℝ≥0∞)) (n : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range n, ω.2 k

/-- The explosion time is the supremum of the jump times, with value infinity when they are
unbounded. -/
noncomputable def minimalCTMCExplosionTime {I : Type*}
    (ω : (ℕ → I) × (ℕ → ℝ≥0∞)) : ℝ≥0∞ :=
  ⨆ n, minimalCTMCJumpTime ω n

/-- At time $t$, the path is the chain state at the least index $n$ with $J_n\le t<J_{n+1}$, where
$J_n$ is the nth jump time. If there is no such index, the path is the cemetery state
`Sum.inr ()`. -/
noncomputable def minimalCTMCPath {I : Type*}
    (ω : (ℕ → I) × (ℕ → ℝ≥0∞)) (t : ℝ≥0) : I ⊕ Unit := by
  classical
  exact if h : ∃ n, minimalCTMCJumpTime ω n ≤ (t : ℝ≥0∞) ∧
      (t : ℝ≥0∞) < minimalCTMCJumpTime ω (n + 1)
    then Sum.inl (ω.1 (Nat.find h)) else (Sum.inr ())

/-- Finite-dimensional jump-chain laws and conditional independence of the holding times
given the whole jump chain. The latter is expressed by integration over every measurable
event of jump-chain trajectories, rather than by unconditional independence of the clocks. -/
def HasMinimalCTMCInputLaw {I : Type*} [MeasurableSpace I]
    (Q : I → I → ℝ) (q : I → ℝ≥0) (ρ : ProbabilityMeasure I)
    (μ : Measure ((ℕ → I) × (ℕ → ℝ≥0∞))) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ (n : ℕ) (y : Fin (n + 1) → I),
    μ {ω | ∀ k : Fin (n + 1), ω.1 k = y k} =
      (ρ : Measure I) {y 0} *
        ∏ k : Fin n, minimalCTMCJumpProbability Q q (y k.castSucc) (y k.succ)) ∧
  (∀ (n : ℕ) (B : Fin n → Set ℝ≥0∞), (∀ k, MeasurableSet (B k)) →
    ∀ A : Set (ℕ → I), MeasurableSet A →
      μ {ω | ω.1 ∈ A ∧ ∀ k : Fin n, ω.2 k ∈ B k} =
        ∫⁻ y in A, ∏ k : Fin n, minimalCTMCHoldingMeasure (q (y k)) (B k)
          ∂(μ.map Prod.fst))

open scoped Classical in
/-- Jump-and-holding-time construction of the minimal continuous-time Markov chain on a
nonempty countable discrete state space, for a stable conservative rate matrix and every
initial probability law. Stability is per state: `q i` is finite, with no uniform bound.
The jump chain has the specified transition probabilities; conditional on its whole
trajectory the clocks are independent exponentials, with an infinite hold at zero rate.

The resulting path is jointly measurable and almost surely right-continuous, absorbed at
the new cemetery state, and constant after reaching a zero-rate state. Right continuity
in the discrete state space is expressed by a constant interval to the right of every
finite time; no left limit at a finite explosion time is required. The Markov identity
uses every event in the natural past sigma-algebra and the same transition kernel for
every initial law. The joint coordinate law, hence the process law, is unique. The mass
of a transition row on the original states equals survival before explosion, and all
rows from a given state have mass one exactly when that starting state does not explode.

Sources: P. S. Dey, *Applied Stochastic Processes*, Lecture 20 (2024), Theorem 20.10;
C. Goldschmidt, *SB3.1 Applied Probability*, Hilary Term 2021, Definition 4.2 and
Proposition 4.8; J. R. Norris, *Markov Chains* (1997), §§2.2–2.7. -/
theorem_wanted exists_minimalCTMC {I : Type*} [Nonempty I] [Countable I]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    (Q : I → I → ℝ) (q : I → ℝ≥0)
    (h_nonneg : ∀ i j, i ≠ j → 0 ≤ Q i j)
    (h_diagonal : ∀ i, (q i : ℝ) = -Q i i)
    (h_conservative : ∀ i, HasSum (fun j => if j = i then 0 else Q i j) (q i : ℝ)) :
    ∃ (μ : ProbabilityMeasure I → Measure ((ℕ → I) × (ℕ → ℝ≥0∞)))
      (P : ℝ≥0 → Kernel (I ⊕ Unit) (I ⊕ Unit)),
      let X := fun t ω => minimalCTMCPath (I := I) ω t
      let ζ := minimalCTMCExplosionTime (I := I)
      let F := fun t : ℝ≥0 =>
        ⨆ u : {s : ℝ≥0 // s ≤ t}, MeasurableSpace.comap (X u.1) inferInstance
      (∀ ρ, HasMinimalCTMCInputLaw Q q ρ (μ ρ) ∧
        ∀ ν, HasMinimalCTMCInputLaw Q q ρ ν → ν = μ ρ) ∧
      Measurable (fun tω : ℝ≥0 × ((ℕ → I) × (ℕ → ℝ≥0∞)) => X tω.1 tω.2) ∧
      (∀ ρ, ∀ᵐ ω ∂μ ρ,
        (∀ n, 0 < ω.2 n) ∧
        (∀ t : ℝ≥0, X t ω = (Sum.inr ()) ↔ ζ ω ≤ (t : ℝ≥0∞)) ∧
        (∀ (t : ℝ≥0) n, minimalCTMCJumpTime ω n ≤ (t : ℝ≥0∞) →
          (t : ℝ≥0∞) < minimalCTMCJumpTime ω (n + 1) → X t ω = Sum.inl (ω.1 n)) ∧
        (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
          ∃! n, minimalCTMCJumpTime ω n ≤ (t : ℝ≥0∞) ∧
            (t : ℝ≥0∞) < minimalCTMCJumpTime ω (n + 1)) ∧
        (∀ t, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s, t ≤ s → s < t + ε → X s ω = X t ω) ∧
        (∀ t s, X t ω = (Sum.inr ()) → X (t + s) ω = (Sum.inr ())) ∧
        (∀ i t s, q i = 0 → X t ω = Sum.inl i → X (t + s) ω = Sum.inl i)) ∧
      (∀ t, IsMarkovKernel (P t)) ∧
      (∀ t, P t (Sum.inr ()) = Measure.dirac (Sum.inr ())) ∧
      (∀ i t, P t (Sum.inl i) = (μ (⟨Measure.dirac i, inferInstance⟩)).map (X t)) ∧
      (∀ (ρ : ProbabilityMeasure I) (t s : ℝ≥0)
        (A : Set ((ℕ → I) × (ℕ → ℝ≥0∞))) (B : Set (I ⊕ Unit)),
        MeasurableSet[F t] A → MeasurableSet B →
          μ ρ (A ∩ {ω | X (t + s) ω ∈ B}) = ∫⁻ ω in A, P s (X t ω) B ∂μ ρ) ∧
      (∀ i t, (∑' j : I, P t (Sum.inl i) {Sum.inl j}) =
        μ (⟨Measure.dirac i, inferInstance⟩) {ω | (t : ℝ≥0∞) < ζ ω}) ∧
      (∀ i, (∀ t, (∑' j : I, P t (Sum.inl i) {Sum.inl j}) = 1) ↔
        μ (⟨Measure.dirac i, inferInstance⟩) {ω | ζ ω = ∞} = 1) ∧
      (∀ ρ ν, HasMinimalCTMCInputLaw Q q ρ ν →
        ν.map (fun ω => fun t => X t ω) = (μ ρ).map (fun ω => fun t => X t ω))

end ProbabilityTheory
