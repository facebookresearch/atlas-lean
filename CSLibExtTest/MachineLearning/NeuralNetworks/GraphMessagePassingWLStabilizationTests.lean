/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassingWLStabilization
import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

/-! # Tests for 1-WL stabilization bounds -/

set_option autoImplicit false

namespace CSLibExtTest.MachineLearning.NeuralNetworks.GraphMessagePassingWLStabilization

open CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing


-- The two-vertex complete graph and two two-vertex empty graphs.
private def edge : SimpleGraph (Fin 2) := ⊤
private def empty : SimpleGraph (Fin 2) := ⊥
private def emptyB : SimpleGraph (Fin 2) := ⊥

private instance : DecidableRel edge.Adj :=
  fun v w => decidable_of_iff (v ≠ w) (by rfl)
private instance : DecidableRel empty.Adj :=
  fun v w => decidable_of_iff False (by rfl)
private instance : DecidableRel emptyB.Adj :=
  fun v w => decidable_of_iff False (by rfl)

-- A single isolated vertex, and the empty vertex type.
private def single : SimpleGraph (Fin 1) := ⊥
private def empty0 : SimpleGraph (Fin 0) := ⊥

private instance : DecidableRel single.Adj :=
  fun v w => decidable_of_iff False (by rfl)
private instance : DecidableRel empty0.Adj :=
  fun v w => decidable_of_iff False (by rfl)

-- Decidable equality on concrete colors, so `decide` can evaluate them.
private instance : DecidableEq (WLColor ℕ 0) := Nat.decEq
private instance : DecidableEq (WLColor ℕ 1) :=
  inferInstanceAs (DecidableEq (ℕ × Multiset ℕ))
private instance : DecidableEq (WLColor ℕ 2) :=
  inferInstanceAs (DecidableEq ((ℕ × Multiset ℕ) × Multiset (ℕ × Multiset ℕ)))

-- Later-round agreement implies earlier-round agreement.
example : wlColors empty (fun _ => (0 : ℕ)) 1 =
    wlColors emptyB (fun _ => (0 : ℕ)) 1 :=
  wlColors_eq_of_le empty emptyB (fun _ => (0 : ℕ)) (fun _ => (0 : ℕ))
    (k₁ := 1) (k₂ := 2) (by decide) (by decide)

-- Pointwise colors agree earlier once they agree later.
example : wlColor edge (fun _ => (0 : ℕ)) 0 0 =
    wlColor edge (fun _ => (0 : ℕ)) 0 1 :=
  wlColor_eq_of_le edge edge (fun _ => (0 : ℕ)) (fun _ => (0 : ℕ))
    (k₁ := 0) (k₂ := 2) (by decide) (v := 0) (w := 1) (by decide)

-- Distinguishability persists to later rounds.
example : wlDistinguishesAt edge empty (fun _ => (0 : ℕ))
    (fun _ => (0 : ℕ)) 5 := by
  have h1 : wlDistinguishesAt edge empty (fun _ => (0 : ℕ))
      (fun _ => (0 : ℕ)) 1 := by
    unfold wlDistinguishesAt
    decide
  exact wlDistinguishesAt_mono edge empty (fun _ => (0 : ℕ))
    (fun _ => (0 : ℕ)) (k₁ := 1) (k₂ := 5) (by decide) h1

-- The complete graph and the empty graph agree at round zero ...
example : ¬ wlDistinguishesAt edge empty (fun _ => (0 : ℕ))
    (fun _ => (0 : ℕ)) 0 := by
  unfold wlDistinguishesAt
  decide

-- ... but are distinguished at round one: the round-one bound is sharp.
example : wlDistinguishesAt edge empty (fun _ => (0 : ℕ))
    (fun _ => (0 : ℕ)) 1 := by
  unfold wlDistinguishesAt
  decide

-- A distinguishing round exists iff round one distinguishes.
example : (∃ k, wlDistinguishesAt edge empty (fun _ => (0 : ℕ))
      (fun _ => (0 : ℕ)) k) ↔
    wlDistinguishesAt edge empty (fun _ => (0 : ℕ)) (fun _ => (0 : ℕ)) 1 :=
  exists_wlDistinguishesAt_iff_of_le edge empty (fun _ => (0 : ℕ))
    (fun _ => (0 : ℕ)) (K := 1) (by decide)

-- Identical graphs have no distinguishing round.
example : ¬ ∃ k, wlDistinguishesAt edge edge (fun _ => (0 : ℕ))
    (fun _ => (0 : ℕ)) k := by
  have hiff := exists_wlDistinguishesAt_iff_of_le edge edge
    (fun _ => (0 : ℕ)) (fun _ => (0 : ℕ)) (K := 1) (by decide)
  rw [hiff]
  intro hcon
  exact hcon rfl

-- Single-graph stabilization: round three agrees with round `card - 1 = 1`.
example (u v : Fin 2) : wlColor edge (fun _ => (0 : ℕ)) 3 u =
    wlColor edge (fun _ => (0 : ℕ)) 3 v ↔
    wlColor edge (fun _ => (0 : ℕ)) (Fintype.card (Fin 2) - 1) u =
    wlColor edge (fun _ => (0 : ℕ)) (Fintype.card (Fin 2) - 1) v :=
  wlColor_eq_iff_at_card_sub_one edge (fun _ => (0 : ℕ)) (m := 3)
    (by decide) u v

-- Stabilization persistence on the empty graph from round zero.
example (u v : Fin 2) : wlColor empty (fun _ => (0 : ℕ)) 4 u =
    wlColor empty (fun _ => (0 : ℕ)) 4 v ↔
    wlColor empty (fun _ => (0 : ℕ)) 0 u =
    wlColor empty (fun _ => (0 : ℕ)) 0 v := by
  have hs1 : ∀ x y : Fin 2, wlColor empty (fun _ => (0 : ℕ)) 0 x =
      wlColor empty (fun _ => (0 : ℕ)) 0 y →
      wlColor empty (fun _ => (0 : ℕ)) 1 x =
      wlColor empty (fun _ => (0 : ℕ)) 1 y := by
    decide
  exact wlColor_eq_iff_of_stabilizes empty (fun _ => (0 : ℕ)) (k := 0)
    (m := 4) hs1 (by decide) u v

-- Cross-graph stabilization from round zero on two empty graphs.
example : wlColors empty (fun _ => (0 : ℕ)) 7 =
    wlColors emptyB (fun _ => (0 : ℕ)) 7 := by
  have hcol : wlColors empty (fun _ => (0 : ℕ)) 0 =
      wlColors emptyB (fun _ => (0 : ℕ)) 0 := by
    decide
  have hs1 : ∀ x y : Fin 2, wlColor empty (fun _ => (0 : ℕ)) 0 x =
      wlColor emptyB (fun _ => (0 : ℕ)) 0 y →
      wlColor empty (fun _ => (0 : ℕ)) 1 x =
      wlColor emptyB (fun _ => (0 : ℕ)) 1 y := by
    decide
  exact wlColors_eq_of_cross_stabilizes empty emptyB (fun _ => (0 : ℕ))
    (fun _ => (0 : ℕ)) (k := 0) hcol hs1 7

-- Cross-graph bound: agreement at `min - 1 = 1` gives agreement everywhere.
example : wlColors empty (fun _ => (0 : ℕ)) 9 =
    wlColors emptyB (fun _ => (0 : ℕ)) 9 := by
  have h1 : wlColors empty (fun _ => (0 : ℕ)) 1 =
      wlColors emptyB (fun _ => (0 : ℕ)) 1 := by
    decide
  exact wlColors_eq_of_eq_at_min_card_sub_one empty emptyB (fun _ => (0 : ℕ))
    (fun _ => (0 : ℕ)) h1 9

-- Boundary: single vertex type.
example (u v : Fin 1) : wlColor single (fun _ => (0 : ℕ)) 2 u =
    wlColor single (fun _ => (0 : ℕ)) 2 v ↔
    wlColor single (fun _ => (0 : ℕ)) (Fintype.card (Fin 1) - 1) u =
    wlColor single (fun _ => (0 : ℕ)) (Fintype.card (Fin 1) - 1) v :=
  wlColor_eq_iff_at_card_sub_one single (fun _ => (0 : ℕ)) (m := 2)
    (by decide) u v

-- Boundary: empty vertex type.
example (u v : Fin 0) : wlColor empty0 (fun _ => (0 : ℕ)) 3 u =
    wlColor empty0 (fun _ => (0 : ℕ)) 3 v ↔
    wlColor empty0 (fun _ => (0 : ℕ)) (Fintype.card (Fin 0) - 1) u =
    wlColor empty0 (fun _ => (0 : ℕ)) (Fintype.card (Fin 0) - 1) v :=
  wlColor_eq_iff_at_card_sub_one empty0 (fun _ => (0 : ℕ)) (m := 3)
    (by decide) u v

-- Unequal cardinalities: distinguished at round zero, hence at every round.
example : wlDistinguishesAt edge single (fun _ => (0 : ℕ))
    (fun _ => (0 : ℕ)) 4 := by
  have h0 : wlDistinguishesAt edge single (fun _ => (0 : ℕ))
      (fun _ => (0 : ℕ)) 0 := by
    unfold wlDistinguishesAt
    decide
  exact wlDistinguishesAt_mono edge single (fun _ => (0 : ℕ))
    (fun _ => (0 : ℕ)) (k₁ := 0) (k₂ := 4) (by decide) h0

-- Unequal cardinalities: the existence equivalence applies at round zero.
example : (∃ k, wlDistinguishesAt edge single (fun _ => (0 : ℕ))
      (fun _ => (0 : ℕ)) k) ↔
    wlDistinguishesAt edge single (fun _ => (0 : ℕ)) (fun _ => (0 : ℕ)) 0 :=
  exists_wlDistinguishesAt_iff_of_le edge single (fun _ => (0 : ℕ))
    (fun _ => (0 : ℕ)) (K := 0) (by decide)

#print axioms wlColor_eq_of_le
#print axioms wlColors_eq_of_le
#print axioms wlDistinguishesAt_mono
#print axioms wlColor_eq_iff_of_stabilizes
#print axioms wlColor_eq_iff_at_card_sub_one
#print axioms wlColors_eq_of_cross_stabilizes
#print axioms wlColors_eq_of_eq_at_min_card_sub_one
#print axioms exists_wlDistinguishesAt_iff_of_le

end CSLibExtTest.MachineLearning.NeuralNetworks.GraphMessagePassingWLStabilization
