/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import MathlibExt.GameTheory.StrategicGame

@[expose] public section

namespace MathlibExt.GameTheory.NetworkCoordinationWanted

/-- The number of neighbors of `v` belonging to the adopter set `S`. -/
noncomputable def neighborAdopters {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (S : Set V) (v : V) : ℕ := by
  classical
  exact ((G.neighborFinset v).filter (· ∈ S)).card

/-- The coordination game, with `false = A` and `true = B`. Matching neighbors
pay `q` for `A` and `1 - q` for `B`; mismatches pay zero. -/
noncomputable def game {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (q : ℝ) : StrategicGame V (fun _ => Bool) where
  payoff v σ :=
    let m : ℝ := neighborAdopters G {w | σ w = true} v
    if σ v then (1 - q) * m else q * ((G.degree v : ℝ) - m)
  strategy_nonempty _ := ⟨false⟩

/-- One synchronous best-response step, including ties. -/
def bestResponseStep {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (q : ℝ) (S : Set V) : Set V :=
  {v | q * (G.degree v : ℝ) ≤ neighborAdopters G S v}

/-- A progressive step retains the existing adopters. -/
def progressiveStep {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (q : ℝ) (S : Set V) : Set V := S ∪ bestResponseStep G q S

/-- The adopters after `n` progressive steps from the seed set `S`. -/
def adoptersAfter {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (q : ℝ) (S : Set V) : ℕ → Set V
  | 0 => S
  | n + 1 => progressiveStep G q (adoptersAfter G q S n)

/-- Every vertex eventually adopts permanently; adoption times may depend on the vertex. -/
def IsContagious {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (q : ℝ) (S : Set V) : Prop :=
  ∀ v, ∃ n, ∀ k ≥ n, v ∈ adoptersAfter G q S k

/-- The supremum of normalized parameters admitting a finite contagious seed set. -/
noncomputable def contagionThreshold {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] : ℝ :=
  sSup {q : ℝ | q ∈ Set.Icc 0 1 ∧ ∃ S : Set V, S.Finite ∧ IsContagious G q S}

/-- In the network coordination game, `B` is a best response precisely when
`q * degree(v)` is at most the number of adopting neighbors. This includes ties
and isolated vertices. The comparison holds for every real `q`; the contagion
threshold restricts `q` to `[0, 1]`. Synchronous adoption uses this inequality,
and progressive adoption retains current adopters. A finite seed is contagious
when each vertex eventually adopts permanently under progressive iteration.

Sources: Jon Kleinberg, "Cascading Behavior in Networks: Algorithmic and Economic
Issues", in *Algorithmic Game Theory*, Cambridge University Press, 2007;
Stephen Morris, "Contagion", *Review of Economic Studies* 67 (2000), 57–78. -/
theorem_wanted isBestResponse_true_iff {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] [DecidableEq V] (q : ℝ) (σ : V → Bool) (v : V) :
    (game G q).IsBestResponse v σ true ↔
      q * (G.degree v : ℝ) ≤ neighborAdopters G {w | σ w = true} v

end MathlibExt.GameTheory.NetworkCoordinationWanted
