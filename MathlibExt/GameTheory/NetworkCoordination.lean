/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import MathlibExt.GameTheory.StrategicGame
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Network coordination games

On a locally finite simple graph, a player chooses between two behaviors and sums the payoffs
from coordinating with their neighbors. Matching on `false` pays `q`, matching on `true`
pays `1 - q`, and a mismatch pays zero. The normalization `0 ≤ q ≤ 1` is used for the threshold;
the payoff comparison and the evolution rules make sense for every real `q`.

The synchronous best-response step includes ties. The progressive step also keeps current
adopters; iterating it therefore describes adoption that cannot be reversed. The threshold is
the supremum of parameters in `[0, 1]` at which some finite initial adopter set suffices for
all vertices eventually to adopt. This does not require a common adoption time on infinite graphs.

## References

* Jon Kleinberg, *Cascading Behavior in Networks: Algorithmic and Economic Issues*, in
  *Algorithmic Game Theory*, Cambridge University Press, 2007.
* Stephen Morris, *Contagion*, Review of Economic Studies 67 (2000), 57–78.
-/

namespace MathlibExt.GameTheory.NetworkCoordination

variable {V : Type*} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]

/-- The number of neighbors of `v` in the adopter set `S`. -/
noncomputable def neighborAdopters (S : Set V) (v : V) : ℕ := by
  classical
  exact ((G.neighborFinset v).filter (· ∈ S)).card

/-- The normalized binary coordination game on a locally finite simple graph.
Players sum `q` per neighbor matching `false` and `1 - q` per neighbor matching `true`.
Nonmatching neighbors contribute zero. -/
noncomputable def game (q : ℝ) : StrategicGame V (fun _ => Bool) where
  payoff v s :=
    let m : ℝ := neighborAdopters G {w | s w = true} v
    if s v then (1 - q) * m else q * ((G.degree v : ℝ) - m)
  strategy_nonempty _ := ⟨false⟩

private theorem neighborAdopters_update [DecidableEq V] (s : V → Bool) (v : V) (b : Bool) :
    neighborAdopters G {w | Function.update s v b w = true} v =
      neighborAdopters G {w | s w = true} v := by
  classical
  unfold neighborAdopters
  congr 1
  ext w
  simp only [Finset.mem_filter]
  change (w ∈ G.neighborFinset v ∧ Function.update s v b w = true) ↔
    (w ∈ G.neighborFinset v ∧ s w = true)
  by_cases hw : w ∈ G.neighborFinset v
  · have hwv : w ≠ v := by
      intro h
      subst w
      exact G.notMem_neighborFinset_self v hw
    rw [Function.update_of_ne hwv]
  · simp [hw]

private theorem payoff_update [DecidableEq V] (q : ℝ) (s : V → Bool) (v : V) (b : Bool) :
    (game G q).payoff v (Function.update s v b) =
      if b then (1 - q) * neighborAdopters G {w | s w = true} v
      else q * ((G.degree v : ℝ) - neighborAdopters G {w | s w = true} v) := by
  simp only [game, Function.update_self, neighborAdopters_update]

/-- In the binary coordination game, adopting `true` is a best response exactly when
`q` times the vertex degree is at most the number of neighbors already playing `true`.
Ties and isolated vertices are included. -/
theorem isBestResponse_true_iff [DecidableEq V] (q : ℝ) (s : V → Bool) (v : V) :
    (game G q).IsBestResponse v s true ↔
      q * (G.degree v : ℝ) ≤ neighborAdopters G {w | s w = true} v := by
  have h : (game G q).payoff v (Function.update s v false) ≤
      (game G q).payoff v (Function.update s v true) ↔
      q * (G.degree v : ℝ) ≤ neighborAdopters G {w | s w = true} v := by
    simp only [payoff_update, Bool.false_eq_true, ite_false, ite_true]
    constructor <;> intro h <;> linarith only [h]
  constructor
  · intro hs
    exact h.mp (hs false)
  · intro hs b
    cases b
    · exact h.mpr hs
    · exact le_rfl

/-- One synchronous step: take every vertex at which adoption is a best response. -/
def bestResponseStep (q : ℝ) (S : Set V) : Set V :=
  {v | q * (G.degree v : ℝ) ≤ neighborAdopters G S v}

/-- A progressive step takes the union of the current adopters and the best-response set. -/
def progressiveStep (q : ℝ) (S : Set V) : Set V := S ∪ bestResponseStep G q S

/-- The set of adopters after `n` progressive steps, starting at `S`. -/
def adoptersAfter (q : ℝ) (S : Set V) : ℕ → Set V
  | 0 => S
  | n + 1 => progressiveStep G q (adoptersAfter q S n)

/-- Adoption persists under progressive updates. -/
theorem adoptersAfter_mono (q : ℝ) (S : Set V) : Monotone (adoptersAfter G q S) := by
  apply monotone_nat_of_le_succ
  intro n v hv
  exact Or.inl hv

/-- A seed set reaches every vertex permanently under progressive updates. -/
def IsContagious (q : ℝ) (S : Set V) : Prop :=
  ∀ v, ∃ n, ∀ k ≥ n, v ∈ adoptersAfter G q S k

/-- For progressive updates it suffices that each vertex is reached once. -/
theorem isContagious_iff_eventually_adopts (q : ℝ) (S : Set V) :
    IsContagious G q S ↔ ∀ v, ∃ n, v ∈ adoptersAfter G q S n := by
  constructor
  · intro h v
    obtain ⟨n, hn⟩ := h v
    exact ⟨n, hn n le_rfl⟩
  · intro h v
    obtain ⟨n, hn⟩ := h v
    exact ⟨n, fun _ hk => adoptersAfter_mono G q S hk hn⟩

/-- The **contagion threshold** for the coordination game is the supremum of the
normalized parameters for which a finite seed set reaches every vertex permanently. -/
noncomputable def contagionThreshold : ℝ :=
  sSup {q : ℝ | q ∈ Set.Icc 0 1 ∧ ∃ S : Finset V, IsContagious G q (S : Set V)}

end MathlibExt.GameTheory.NetworkCoordination
