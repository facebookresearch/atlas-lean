/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.PlantedClique
public import MathlibExt.Probability.HoeffdingBounded
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace MathlibExt.ComputerScience.PlantedCliqueDegreeCleanup

open Filter
open scoped BigOperators Topology

/-- A size-`k` set of largest absolute coordinates, allowing every tie-breaking. -/
def IsTopAbs (n k : ℕ) (x : Fin n → ℝ) (W : Finset (Fin n)) : Prop :=
  W.card = k ∧ ∀ v ∈ W, ∀ w ∉ W, |x w| ≤ |x v|

/-- Number of neighbors of `v` in `W`. -/
noncomputable def degreeInto (n : ℕ) (G : SimpleGraph (Fin n))
    (W : Finset (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact (G.neighborFinset v ∩ W).card

/-- Degree cleanup at the real threshold `3k/4`. -/
noncomputable def cleanup (n k : ℕ) (G : SimpleGraph (Fin n))
    (W : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => 3 * (k : ℝ) / 4 ≤ degreeInto n G W v

/-- The centered, scaled vector and its squared Euclidean error bound. -/
def IsAdmissible (n k : ℕ) (Q : Finset (Fin n)) (x : Fin n → ℝ) : Prop :=
  ∃ c : ℝ, ∃ d : Fin n → ℝ, c ≠ 0 ∧
    (∀ v, x v = c * ((if v ∈ Q then (n : ℝ) - k else -(k : ℝ)) - d v)) ∧
    ∑ v, d v ^ 2 ≤ (k : ℝ) * (n : ℝ) ^ 2 / 60

/-- The Hoeffding deviation in average degree into the planted clique. -/
noncomputable def degreeDeviation (n k : ℕ) : ℝ :=
  Real.sqrt (Real.log (n : ℝ) / k)

/-- A single graph event requiring recovery for all admissible vectors and top sets. -/
def UniformCleanupEvent (n k : ℕ) (Q : Finset (Fin n))
    (G : SimpleGraph (Fin n)) : Prop :=
  G.IsNClique k Q ∧
  ∀ x : Fin n → ℝ, ∀ W : Finset (Fin n),
    IsAdmissible n k Q x → IsTopAbs n k x W →
      (∀ v ∉ Q, (degreeInto n G W v : ℝ) ≤
        (1 + 2 * degreeDeviation n k) * k / 2 + (k : ℝ) / 6) ∧
      ((1 + 2 * degreeDeviation n k) * k / 2 + (k : ℝ) / 6 < 3 * (k : ℝ) / 4) ∧
      (∀ v ∈ Q, 3 * (k : ℝ) / 4 ≤ degreeInto n G W v) ∧
      cleanup n k G W = Q

/-- Uniformly average the conditional graph event over all `k`-sets. For `k ≤ n`, this
is the probability in the joint experiment retaining the hidden set and observed graph. -/
noncomputable def cleanupProbability (n k : ℕ) : ℝ :=
  (∑ Q ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    (((SimpleGraph.plantedCliqueModel n).conditionalLaw Q).toOuterMeasure
      {G | UniformCleanupEvent n k Q G}).toReal) / (n.choose k : ℝ)

/-- **Exact recovery of a planted clique by degree cleanup.** The centered-vector error
bound yields overlap for every top-coordinate tie-breaking. In the planted-clique model,
under the stated growth regime, one event gives degree bounds and exact cleanup uniformly
in the vector and top set, with probability tending to one.

The squared Euclidean error is expressed as a sum of coordinate squares. The random growth
assumptions hold eventually, as appropriate for an asymptotic claim.

Source: N. Alon, M. Krivelevich and B. Sudakov, *Finding a Large Hidden Clique in a Random
Graph*, Random Structures & Algorithms 13(3–4), 1998, Sections 2.1 and 2.2 (Algorithm A and
its overlap and degree-cleanup analysis). -/
theorem_wanted exactRecoveryByDegreeCleanup :
    (∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (Q W : Finset (Fin n)) (x : Fin n → ℝ),
      G.IsNClique k Q → (k : ℝ) < (n : ℝ) / 6 →
      IsAdmissible n k Q x → IsTopAbs n k x W →
        5 * (k : ℝ) / 6 ≤ (W ∩ Q).card ∧ ((W \ Q).card : ℝ) ≤ (k : ℝ) / 6) ∧
    (∀ (k : ℕ → ℕ),
      (∀ᶠ (n : ℕ) in atTop, 10 * Real.sqrt (n : ℝ) ≤ (k n : ℝ)) →
      Asymptotics.IsBigO atTop (fun n => (k n : ℝ))
        (fun n => Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) →
        Tendsto (fun n => degreeDeviation n (k n)) atTop (𝓝 0) ∧
        Tendsto (fun n => cleanupProbability n (k n)) atTop (𝓝 1))

end MathlibExt.ComputerScience.PlantedCliqueDegreeCleanup

end
