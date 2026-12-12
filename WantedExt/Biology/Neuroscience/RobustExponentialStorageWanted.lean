/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.EnergyBased.Hopfield
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Convex.Function

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology ENNReal

namespace WantedExt.Biology.Neuroscience.RobustExponentialStorageWanted

/-- An edge of the complete graph on `v` vertices. States of a clique network are graphs on
`v` vertices: one neuron per edge. -/
abbrev Edge (v : ℕ) : Type := {e : Finset (Fin v) // e.card = 2}

/-- The three-parameter clique weights, carried to neurons by a numbering `ι` of the edges:
`x` on two edges sharing one vertex, `y` on two disjoint edges, and `0` on the diagonal. -/
noncomputable def weights {v n : ℕ} (ι : Edge v ≃ Fin n) (x y : ℝ) : Fin n → Fin n → ℝ :=
  fun i j => if i = j then 0 else if ((ι.symm i : Edge v).1 ∩ (ι.symm j : Edge v).1).card = 1
    then x else y

/-- The constant thresholds `θ_e = z`. -/
def thresholds (n : ℕ) (z : ℝ) : Fin n → ℝ := fun _ => z

/-- The state of the clique on the vertex set `K`: the edges inside `K` are on. -/
def cliqueState {v n : ℕ} (ι : Edge v ≃ Fin n) (K : Finset (Fin v)) : Fin n → Bool :=
  fun i => decide ((ι.symm i : Edge v).1 ⊆ K)

/-- One update attempt at neuron `i` in the convention of the page: the bit becomes `1` when the
input exceeds the threshold and `0` otherwise, so a tie sets it to `0`. (The repository's
`Cslib.MachineLearning.Hopfield.step` keeps the current bit at a tie instead.) -/
noncomputable def stepHT {n : ℕ} (T : Fin n → Fin n → ℝ) (U : Fin n → ℝ) (i : Fin n)
    (w : Fin n → Bool) : Fin n → Bool :=
  Function.update w i (decide (U i < Cslib.MachineLearning.Hopfield.localField T w i))

/-- The state after `m` attempts of the schedule `σ`, in the convention of `stepHT`. -/
noncomputable def trajectoryHT {n : ℕ} (T : Fin n → Fin n → ℝ) (U : Fin n → ℝ)
    (σ : ℕ → Fin n) (w₀ : Fin n → Bool) : ℕ → Fin n → Bool
  | 0 => w₀
  | m + 1 => stepHT T U (σ m) (trajectoryHT T U σ w₀ m)

/-- One parallel update: every neuron applies the rule of `stepHT` at once. -/
noncomputable def parallelUpdate {n : ℕ} (T : Fin n → Fin n → ℝ) (U : Fin n → ℝ)
    (w : Fin n → Bool) : Fin n → Bool :=
  fun i => decide (U i < Cslib.MachineLearning.Hopfield.localField T w i)

/-- The law of one bit flip with probability `p`. -/
noncomputable def flipLaw (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- The law of the independent flips of a `p`-corruption of an `n`-neuron state. -/
noncomputable def corruptionLaw (n : ℕ) (p : ℝ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n => flipLaw p

/-- The `p`-corruption of `w` by the flip pattern `f`. -/
def corrupt {n : ℕ} (w f : Fin n → Bool) : Fin n → Bool := fun i => xor (w i) (f i)

/-- `w` is `(1 - ε)`-tolerant to `p`-corruption: with probability at least `1 - ε` the corrupted
state returns to `w` under every fair schedule and stays there. -/
def TolerantTo {n : ℕ} (T : Fin n → Fin n → ℝ) (U : Fin n → ℝ) (w : Fin n → Bool)
    (p ε : ℝ) : Prop :=
  ENNReal.ofReal (1 - ε) ≤ corruptionLaw n p
    {f | ∀ σ : ℕ → Fin n, Cslib.MachineLearning.Hopfield.Fair σ →
      ∃ M, ∀ m ≥ M, trajectoryHT T U σ (corrupt w f) m = w}

/-- The family of networks `T k, U k` storing the state sets `X k` has robustness index at least
`p`: every `ε > 0` is met by all but finitely many `k`, for every stored state. This is the
page's index `α = lim_{ε → 0⁺} lim_{k → ∞} inf {α(X_k, ε), …}` at the value `p`. -/
def RobustnessIndexAtLeast (nOf : ℕ → ℕ) (T : ∀ k, Fin (nOf k) → Fin (nOf k) → ℝ)
    (U : ∀ k, Fin (nOf k) → ℝ) (X : ∀ k, Set (Fin (nOf k) → Bool)) (p : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ k in atTop, ∀ w ∈ X k, TolerantTo (T k) (U k) w p ε

/-- The set of clique states of size `k` on `2k` vertices, as states of the edge network. -/
def cliqueStates {v n : ℕ} (ι : Edge v ≃ Fin n) (k : ℕ) : Set (Fin n → Bool) :=
  {w | ∃ K : Finset (Fin v), K.card = k ∧ w = cliqueState ι K}

/-- The clique states of size `k`, as a finite set of states. -/
noncomputable def cliqueFinset {v n : ℕ} (ι : Edge v ≃ Fin n) (k : ℕ) :
    Finset (Fin n → Bool) :=
  (Finset.univ.powersetCard k).image (cliqueState ι)

/-- The minimum probability flow objective of the page, for a finite set `X` of patterns:
`K(W, θ) = (1/|X|) ∑_{w ∈ X} ∑_{w' ∈ N(w)} exp ((E_w - E_{w'}) / 2)`, where `N(w)` is the set of
states at Hamming distance one from `w`. -/
noncomputable def mpf {n : ℕ} (X : Finset (Fin n → Bool)) (T : Fin n → Fin n → ℝ)
    (U : Fin n → ℝ) : ℝ :=
  (X.card : ℝ)⁻¹ * ∑ w ∈ X, ∑ e : Fin n,
    Real.exp ((Cslib.MachineLearning.Hopfield.energyWithThreshold T U w -
      Cslib.MachineLearning.Hopfield.energyWithThreshold T U
        (Function.update w e (!w e))) / 2)

/-- **Robust exponential storage of cliques in Hopfield networks.**

Neurons are the edges of the complete graph on `v` vertices, numbered by an equivalence `ι`, so
`n = v.choose 2`; `weights ι x y` and `thresholds n z` are the three-parameter family, and
`cliqueState ι K` is the clique on `K`. The update rule, the parallel update and the
`p`-corruption are those of the page.

1. **One parallel update restores a corrupted clique.** Fix `p ∈ [0, 1/2)`, take `v = 2k`,
   `y = 0`, `z = 1` and `x = (3 + 2p) / (4k(1 + 2p))`. For any numbering of the edges and any
   choice of `k` of the `2k` vertices, the probability that one parallel update carries the
   `p`-corrupted clique back to the clique tends to `1` as `k → ∞`, and the family of clique
   networks has robustness index at least `p`.
2. **Maximal robustness.** For `0 < δ < 1/2` and `p(k) = 1/2 - k^(δ - 1/2)`, the networks on
   `n = (2k).choose 2` neurons with that `x` store all `(2k).choose k` cliques of size `k` with
   robustness index `1/2`, and `(2k).choose k` is asymptotically
   `2 ^ (√(2n) + 3/4) / (n ^ (1/4) √π)`. The page records that the source prints the exponent
   as `√(2n) + 1/4`.
3. **Minimum probability flow.** The objective `mpf X` is convex in `(T, U)`; a finite set `X`
   of states consists of attractors exactly when `mpf X` takes values arbitrarily close to `0`;
   over the sparse subfamily `(x, 0, z)` with `z > 0` fixed and `v = 2k - 2`, `mpf` of the set of
   all `k`-cliques has the unique minimizer `x = 2z / (3k - 5)`, whose network stores all
   `k`-cliques with robustness index `1/4`, while over the full three-parameter family the
   objective has infimum `0` and no minimizer; and for a single pattern `w` the partial
   derivatives
   of `mpf {w}` are `∂/∂T_ef = (1/2) Δw_e w_f exp (-ΔE_e / 2)` and
   `∂/∂U_e = -(1/2) Δw_e exp (-ΔE_e / 2)`, with `Δw_e = 1 - 2 w_e` and
   `ΔE_e = E_{w^(e)} - E_w` the single-flip quantities, so gradient descent gives the page's
   local learning rule `ΔT_ef ∝ -w_f Δw_e exp (-ΔE_e / 2)`, `ΔU_e ∝ Δw_e exp (-ΔE_e / 2)`. -/
theorem_wanted robust_exponential_storage_of_cliques
    (p : ℝ) (hp0 : 0 ≤ p) (hp : p < 1 / 2)
    (ι : ∀ k : ℕ, Edge (2 * k) ≃ Fin ((2 * k).choose 2))
    (K : ∀ k : ℕ, Finset (Fin (2 * k))) (hK : ∀ k, (K k).card = k)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    let nOf : ℕ → ℕ := fun k => (2 * k).choose 2
    let xOf : ℝ → ℕ → ℝ := fun q k => (3 + 2 * q) / (4 * k * (1 + 2 * q))
    let T : ℝ → ∀ k : ℕ, Fin (nOf k) → Fin (nOf k) → ℝ :=
      fun q k => weights (ι k) (xOf q k) 0
    let U : ∀ k : ℕ, Fin (nOf k) → ℝ := fun k => thresholds (nOf k) 1
    let pseq : ℕ → ℝ := fun k => 1 / 2 - (k : ℝ) ^ (δ - 1 / 2)
    -- 1. one parallel update restores a corrupted clique, and the index is at least `p`
    (Tendsto (fun k => corruptionLaw (nOf k) p
        {f | parallelUpdate (T p k) (U k) (corrupt (cliqueState (ι k) (K k)) f) =
          cliqueState (ι k) (K k)}) atTop (𝓝 1) ∧
      RobustnessIndexAtLeast nOf (fun k => T p k) U
        (fun k => cliqueStates (ι k) k) p) ∧
    -- 2. maximal robustness index with a shrinking gap, and the capacity
    (RobustnessIndexAtLeast nOf (fun k => weights (ι k) (xOf (pseq k) k) 0) U
        (fun k => cliqueStates (ι k) k) (1 / 2) ∧
      Asymptotics.IsEquivalent atTop (fun k : ℕ => (((2 * k).choose k : ℝ))) (fun k : ℕ =>
        (2 : ℝ) ^ (Real.sqrt (2 * (nOf k : ℝ)) + 3 / 4) /
          ((nOf k : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt Real.pi))) ∧
    -- 3. minimum probability flow
    (∀ n : ℕ, ∀ X : Finset (Fin n → Bool),
      ConvexOn ℝ univ (fun TU : (Fin n → Fin n → ℝ) × (Fin n → ℝ) => mpf X TU.1 TU.2) ∧
      ((∃ T : Fin n → Fin n → ℝ, ∃ U : Fin n → ℝ, ∀ w ∈ X,
          Cslib.MachineLearning.Hopfield.Stable T U w) ↔
        ∀ ε > 0, ∃ T : Fin n → Fin n → ℝ, ∃ U : Fin n → ℝ, mpf X T U < ε)) ∧
    (∀ n : ℕ, ∀ w : Fin n → Bool, ∀ T : Fin n → Fin n → ℝ, ∀ U : Fin n → ℝ, ∀ e f : Fin n,
      e ≠ f →
      HasDerivAt (fun t => mpf {w} (Function.update T e (Function.update (T e) f t)) U)
        (1 / 2 * (1 - 2 * ((w e).toNat : ℝ)) * ((w f).toNat : ℝ) *
          Real.exp (-(Cslib.MachineLearning.Hopfield.energyWithThreshold T U
            (Function.update w e (!w e)) -
              Cslib.MachineLearning.Hopfield.energyWithThreshold T U w) / 2)) (T e f) ∧
      HasDerivAt (fun u => mpf {w} T (Function.update U e u))
        (-(1 / 2) * (1 - 2 * ((w e).toNat : ℝ)) *
          Real.exp (-(Cslib.MachineLearning.Hopfield.energyWithThreshold T U
            (Function.update w e (!w e)) -
              Cslib.MachineLearning.Hopfield.energyWithThreshold T U w) / 2)) (U e)) ∧
    -- the sparse minimizer over the cliques of `2k - 2` vertices, and its robustness index
    (∀ z : ℝ, 0 < z → ∀ k : ℕ, 3 ≤ k →
      ∀ ι' : ∀ j : ℕ, Edge (2 * j - 2) ≃ Fin ((2 * j - 2).choose 2),
      (IsMinOn (fun q : ℝ => mpf (cliqueFinset (ι' k) k) (weights (ι' k) q 0)
            (thresholds ((2 * k - 2).choose 2) z)) univ (2 * z / (3 * k - 5)) ∧
        ∀ q : ℝ, IsMinOn (fun r : ℝ => mpf (cliqueFinset (ι' k) k) (weights (ι' k) r 0)
            (thresholds ((2 * k - 2).choose 2) z)) univ q → q = 2 * z / (3 * k - 5)) ∧
      RobustnessIndexAtLeast (fun j => (2 * j - 2).choose 2)
        (fun j => weights (ι' j) (2 * z / (3 * j - 5)) 0)
        (fun j => thresholds ((2 * j - 2).choose 2) z)
        (fun j => cliqueStates (ι' j) j) (1 / 4) ∧
      (∀ ε > 0, ∃ a b c : ℝ, mpf (cliqueFinset (ι' k) k) (weights (ι' k) a b)
          (thresholds ((2 * k - 2).choose 2) c) < ε) ∧
      ¬ ∃ abc : ℝ × ℝ × ℝ, IsMinOn (fun r : ℝ × ℝ × ℝ =>
          mpf (cliqueFinset (ι' k) k) (weights (ι' k) r.1 r.2.1)
            (thresholds ((2 * k - 2).choose 2) r.2.2)) univ abc)

end WantedExt.Biology.Neuroscience.RobustExponentialStorageWanted
