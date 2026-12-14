/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# The totally asynchronous iteration model

Processors compute the coordinates of a fixed point of a map `f`, each updating its own block of
coordinates from its local view and exchanging blocks with the others, with no bound on the
lengths, relative speeds or delays of computations and transmissions.

## Main definitions

* `Schedule`, `TransmissionIntervals` and `BufferHistory`: the activities of the nodes, the
  transmission intervals between them and the contents of their buffers over time.
* `IsSchedule`, `TransmissionsUninterrupted`, `ComputationRule`, `TransmissionRule`,
  `UpdateTimes`, `BuffersConstant` and `AssumptionA`: the rules of the model.
* `totallyAsynchronousIterationModel`: the set of histories that satisfy them, and
  `ConvergenceQuestion`, convergence of every buffer to a fixed point.

## References

* [D. P. Bertsekas, *Distributed asynchronous computation of fixed points*
  (§2)][bertsekas1983distributed]
-/

@[expose] public section

namespace Cslib.Distributed.TotallyAsynchronousIteration

/-- A node computes, transmits its owned block, or idles. -/
inductive Activity where
  | compute
  | transmit
  | idle

/-- Each node's activities, with their real start and end times. -/
abbrev Schedule (n : ℕ) := Fin n → Set (Activity × ℝ × ℝ)

/-- Transmission intervals, indexed first by sender and then by recipient. -/
abbrev TransmissionIntervals (n : ℕ) := Fin n → Fin n → Set (ℝ × ℝ)

/-- `x t j i` is coordinate `i` in node `j`'s local view at time `t`. -/
abbrev BufferHistory (I : Type*) (n : ℕ) := ℝ → Fin n → I → EReal

/-- Activities occupy nonoverlapping uninterrupted intervals, covering nonnegative time.
The half-open convention assigns a shared endpoint to the next activity; buffer updates
occur at the end of the preceding activity. -/
def IsSchedule (n : ℕ) (σ : Schedule n) : Prop :=
  (∀ j e, e ∈ σ j → 0 ≤ e.2.1 ∧ e.2.1 < e.2.2) ∧
  (∀ j, (σ j).PairwiseDisjoint fun e => Set.Ico e.2.1 e.2.2) ∧
  ∀ j t, 0 ≤ t → ∃ e ∈ σ j, t ∈ Set.Ico e.2.1 e.2.2

/-- A transmission to another node takes place during an uninterrupted transmitting
activity of its sender. Communications to different recipients can overlap. -/
def TransmissionsUninterrupted (n : ℕ) (σ : Schedule n)
    (τ : TransmissionIntervals n) : Prop :=
  ∀ m j a b, (a, b) ∈ τ m j → m ≠ j ∧ a < b ∧
    ∃ s u, (Activity.transmit, s, u) ∈ σ m ∧ s ≤ a ∧ b ≤ u

/-- At a computation's end, only the computing node's owned coordinates are updated,
using its local view at the start. That view must lie in the domain of `f`. -/
def ComputationRule (I : Type*) (n : ℕ) (owner : I → Fin n)
    (X : Set (I → EReal)) (f : X → X) (σ : Schedule n) (x : BufferHistory I n) : Prop :=
  ∀ j a b, (Activity.compute, a, b) ∈ σ j →
    ∃ hx : x a j ∈ X, ∀ i, owner i = j → x b j i = (f ⟨x a j, hx⟩).val i

/-- A completed transmission from `m` to `j` copies `m`'s owned buffer at its start. -/
def TransmissionRule (I : Type*) (n : ℕ) (owner : I → Fin n)
    (τ : TransmissionIntervals n) (x : BufferHistory I n) : Prop :=
  ∀ m j a b, (a, b) ∈ τ m j →
    ∀ i, owner i = m → x b j i = x a m i

/-- For `j = m`, the end times of node `j`'s computation intervals; for `j ≠ m`, the end times of
the transmission intervals from `m` to `j`. -/
def UpdateTimes (n : ℕ) (σ : Schedule n) (τ : TransmissionIntervals n)
    (j m : Fin n) : Set ℝ :=
  {t | (j = m ∧ ∃ a, (Activity.compute, a, t) ∈ σ j) ∨
    (j ≠ m ∧ ∃ a, (a, t) ∈ τ m j)}

/-- Each buffer is constant across any time window without an update to that buffer. -/
def BuffersConstant (I : Type*) (n : ℕ) (owner : I → Fin n)
    (σ : Schedule n) (τ : TransmissionIntervals n) (x : BufferHistory I n) : Prop :=
  ∀ j m s t, 0 ≤ s → s ≤ t → Disjoint (Set.Ioc s t) (UpdateTimes n σ τ j m) →
    ∀ i, owner i = m → x t j i = x s j i

/-- Assumption A: after every time, each node completes a computation and sends its
owned block to every other node within one sufficiently long future window. -/
def AssumptionA (n : ℕ) (σ : Schedule n) (τ : TransmissionIntervals n) : Prop :=
  ∀ j t, 0 ≤ t → ∃ t', t < t' ∧
    (∃ a b, t ≤ a ∧ b ≤ t' ∧ (Activity.compute, a, b) ∈ σ j) ∧
    ∀ m, m ≠ j → ∃ a b, t ≤ a ∧ b ≤ t' ∧ (a, b) ∈ τ j m

/-- The question of convergence to a fixed point, coordinatewise at every node. -/
def ConvergenceQuestion (I : Type*) (n : ℕ) (X : Set (I → EReal)) (f : X → X)
    (x : BufferHistory I n) (xStar : X) : Prop :=
  f xStar = xStar ∧ ∀ i j,
    Filter.Tendsto (fun t => x t j i) Filter.atTop (nhds (xStar.val i))

/-- **The totally asynchronous iteration model.** The set of all activity schedules,
transmission intervals, and buffer histories satisfying uninterrupted compute/transmit/idle
activities, the two start-time snapshot update rules, no other buffer changes, and Assumption A.
Coordinates are extended
reals, `f : X → X` is a self-map, and the fibers of `owner : I → Fin n` give the disjoint
coordinate blocks. Restricting `x t j` to `owner i = m` is the buffer `B_{jm}`; `B_{jj}`
is the node's own estimate. Only views on which `f` is evaluated are required to lie in `X`.
There is no bound on interval lengths, relative speeds, or communication delays.

For a history in this model and `xStar : X`, `ConvergenceQuestion I n X f x xStar`
expresses `f xStar = xStar` and convergence of every coordinate at every node. The model
poses this question without asserting that Assumption A implies convergence.

Source: D. P. Bertsekas, "Distributed asynchronous computation of fixed points",
*Mathematical Programming* 27 (1983), 107–120, Section 2, equations (7)–(8) and Assumption A,
https://web.mit.edu/dimitrib/OldFiles/www/Distr_Comp_Fixed.pdf. -/
def totallyAsynchronousIterationModel (I : Type*) (n : ℕ) (owner : I → Fin n)
    (X : Set (I → EReal)) (f : X → X) :
    {model : Set (Schedule n × TransmissionIntervals n × BufferHistory I n) // ∀ σ τ x,
      (σ, τ, x) ∈ model ↔ IsSchedule n σ ∧ TransmissionsUninterrupted n σ τ ∧
        ComputationRule I n owner X f σ x ∧ TransmissionRule I n owner τ x ∧
        BuffersConstant I n owner σ τ x ∧ AssumptionA n σ τ} :=
  ⟨{p | IsSchedule n p.1 ∧ TransmissionsUninterrupted n p.1 p.2.1 ∧
      ComputationRule I n owner X f p.1 p.2.2 ∧ TransmissionRule I n owner p.2.1 p.2.2 ∧
      BuffersConstant I n owner p.1 p.2.1 p.2.2 ∧ AssumptionA n p.1 p.2.1},
    fun _ _ _ => Iff.rfl⟩

end Cslib.Distributed.TotallyAsynchronousIteration
