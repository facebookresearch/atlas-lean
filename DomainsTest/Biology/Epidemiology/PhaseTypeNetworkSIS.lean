/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PhaseTypeNetworkSIS
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Tests for networked SIS spreading with phase-type transmission and recovery times

Witnesses for the definitions of `Domains.Biology.Epidemiology.PhaseTypeNetworkSIS`, on two nodes
joined by an edge with exponential transmission times (rate `β`) and recovery times (rate `δ`):

* the exponential distribution is a phase-type distribution with exit rate `β`;
* with every clock stopped nothing is enabled: the all-susceptible configuration is absorbing;
* with node `0` infected (its clock towards node `1` and its recovery clock running), the
  transmission attempt on node `1` has rate `β`, the recovery of node `0` has rate `δ`, and the
  attempt infects node `1`, starting both its clock towards node `0` and its recovery clock;
* the generator of this chain is a rate matrix;
* for a single node without edges, the bound matrix is `(-δ)`, and so is the matrix for
  exponential transmission;
* the bound matrix with one transmission phase is the matrix for exponential transmission, and
  that with one recovery phase as well is `β A_G - δ I`.
-/

open Finset Matrix

namespace DomainsTest.Biology.Epidemiology.PhaseTypeNetworkSIS

open Domains.Biology.Epidemiology.PhaseTypeNetworkSIS

variable {β δ : ℝ}

/-- The exit rate of the exponential distribution of rate `β` is `β`. -/
example (hβ : 0 < β) : (PhaseType.exponential β hβ).exit 0 = β := by
  simp [PhaseType.exit, PhaseType.exponential]

/-- The path on two nodes. -/
abbrev path2 : SimpleGraph (Fin 2) := SimpleGraph.pathGraph 2

instance : DecidableRel path2.Adj := inferInstanceAs (DecidableRel (SimpleGraph.pathGraph 2).Adj)

/-- The all-susceptible configuration. -/
def quiet : Config 2 1 1 := (fun _ _ => none, fun _ => none)

/-- Nothing is enabled in the all-susceptible configuration. -/
example (hβ : 0 < β) (hδ : 0 < δ) (e : Event 2 1 1) :
    eventRate path2 (PhaseType.exponential β hβ) (PhaseType.exponential δ hδ) quiet e = 0 := by
  rcases e with ⟨j, i, m, m'⟩ | ⟨i, ℓ, ℓ'⟩ | ⟨j, i⟩ | i <;> simp [eventRate, quiet]

/-- Node `0` infected, with its clock towards node `1` and its recovery clock in phase `0`. -/
def infected0 : Config 2 1 1 :=
  (fun j i => if i = 0 ∧ j = 1 then some 0 else none, fun i => if i = 0 then some 0 else none)

/-- The transmission attempt of node `0` on node `1` has rate `β`. -/
example (hβ : 0 < β) (hδ : 0 < δ) :
    eventRate path2 (PhaseType.exponential β hβ) (PhaseType.exponential δ hδ) infected0
      (.inr (.inr (.inl (1, 0)))) = β := by
  simp [eventRate, infected0, path2, SimpleGraph.pathGraph_adj, PhaseType.exit,
    PhaseType.exponential]

/-- The recovery of node `0` has rate `δ`. -/
example (hβ : 0 < β) (hδ : 0 < δ) :
    eventRate path2 (PhaseType.exponential β hβ) (PhaseType.exponential δ hδ) infected0
      (.inr (.inr (.inr 0))) = δ := by
  simp [eventRate, infected0, PhaseType.exit, PhaseType.exponential]

/-- A susceptible node has no recovery event. -/
example (hβ : 0 < β) (hδ : 0 < δ) :
    eventRate path2 (PhaseType.exponential β hβ) (PhaseType.exponential δ hδ) infected0
      (.inr (.inr (.inr 1))) = 0 := by
  simp [eventRate, infected0]

/-- The attempt of node `0` on the susceptible node `1` infects it: its recovery clock and its
clock towards node `0` start in the drawn phases, and the clock of node `0` is renewed. -/
example (ω : Draws 2 1 1) :
    (eventResult path2 infected0 ω (.inr (.inr (.inl (1, 0))))).2 1 = some (ω.2 1) ∧
    (eventResult path2 infected0 ω (.inr (.inr (.inl (1, 0))))).1 0 1 = some (ω.1 0 1) ∧
    (eventResult path2 infected0 ω (.inr (.inr (.inl (1, 0))))).1 1 0 = some (ω.1 1 0) := by
  simp [eventResult, infected0, path2, SimpleGraph.pathGraph_adj]

/-- The recovery of node `0` stops its recovery clock and its clock towards node `1`. -/
example (ω : Draws 2 1 1) :
    (eventResult path2 infected0 ω (.inr (.inr (.inr 0)))).2 0 = none ∧
    (eventResult path2 infected0 ω (.inr (.inr (.inr 0)))).1 1 0 = none := by
  simp [eventResult, infected0]

/-- The generator of the two-node chain is a rate matrix. -/
example (hβ : 0 < β) (hδ : 0 < δ) :
    ProbabilityTheory.IsRateMatrix (Matrix.of (generator path2 (PhaseType.exponential β hβ)
      (PhaseType.exponential δ hδ))) :=
  isRateMatrix_generator path2 _ _

/-- With no edge, the bound matrix of a single node is `(-δ)`: `T + φ b = -β + β = 0`. -/
example (hβ : 0 < β) (hδ : 0 < δ) :
    boundMatrix (⊥ : SimpleGraph (Fin 1)) (PhaseType.exponential β hβ)
      (PhaseType.exponential δ hδ) = Matrix.of fun _ _ => -δ := by
  ext x y
  simp [boundMatrix, SimpleGraph.adjMatrix_apply, PhaseType.exit, PhaseType.exponential,
    Subsingleton.elim x y]

/-- The matrix for exponential transmission of a single node without edges is `(-δ)`. -/
example (hδ : 0 < δ) :
    exponentialTransmissionMatrix β (⊥ : SimpleGraph (Fin 1)) (PhaseType.exponential δ hδ) =
      Matrix.of fun _ _ => -δ := by
  ext x y
  simp [exponentialTransmissionMatrix, SimpleGraph.adjMatrix_apply, PhaseType.exponential,
    Subsingleton.elim x y]

/-- With one transmission phase, the bound matrix is the matrix for exponential transmission. -/
example (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] (hβ : 0 < β) (Ψ : PhaseType 2)
    (a a' : Fin 3) (ℓ ℓ' : Fin 2) :
    boundMatrix G (PhaseType.exponential β hβ) Ψ (0, a, ℓ) (0, a', ℓ') =
      exponentialTransmissionMatrix β G Ψ (a, ℓ) (a', ℓ') := by
  simp [boundMatrix, exponentialTransmissionMatrix, PhaseType.exit, PhaseType.exponential]

/-- With one transmission phase and one recovery phase, the bound matrix is `β A_G - δ I`. -/
example (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] (hβ : 0 < β) (hδ : 0 < δ) (a a' : Fin 3) :
    boundMatrix G (PhaseType.exponential β hβ) (PhaseType.exponential δ hδ) (0, a, 0) (0, a', 0) =
      (β • G.adjMatrix ℝ - δ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) a a' := by
  by_cases h : G.Adj a a' <;> by_cases h' : a = a' <;>
    simp [boundMatrix, PhaseType.exit, PhaseType.exponential, h, h']

end DomainsTest.Biology.Epidemiology.PhaseTypeNetworkSIS
