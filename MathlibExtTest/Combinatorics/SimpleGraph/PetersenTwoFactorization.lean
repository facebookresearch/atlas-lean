/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.PetersenTwoFactorization

namespace PetersenTwoFactorizationTest
open SimpleGraph SimpleGraph.PetersenTwoFactorization Finset

-- Four different IDs with the very same endpoints. Any two make a spanning
-- two-cycle; a choice and its complement constitute an ordered factorization.
private def parallel : EdgeIndexedMultigraph (Fin 2) (Fin 4) where
  ends _ := s(0, 1)
  loopless := by decide +kernel
private abbrev all₄ : Finset (Fin 4) := univ
private abbrev red : Finset (Fin 4) := {0, 2}
example : ∀ v, (incident parallel all₄ v).card = 4 := by decide +kernel
example : (candidates parallel all₄).card = 6 ∧ (partitions parallel 2 all₄).card = 6 := by
  decide +kernel
example : all₄ \ red = {1, 3} ∧ (partitions parallel 1 (all₄ \ red)).card = 1 := by decide +kernel
example : Factors parallel all₄ (fun i : Fin 2 => if i = 0 then red else {1, 3}) := by
  unfold Factors Pairwise TwoFactor; decide +kernel
example : Nonempty (Routing parallel all₄ 2) :=
  (routing_iff parallel all₄ 2).mpr (by decide +kernel)
example : (partitions parallel 0 ∅).card = 1 ∧ (partitions parallel 0 {0}).card = 0 := by
  decide +kernel
-- With a fixed balanced direction not every undirected choice respects it.
private def tailAt (e : Fin 4) : Fin 2 := if e < 2 then 0 else 1
private def headAt (e : Fin 4) : Fin 2 := if e < 2 then 1 else 0
example : Balanced parallel all₄ 2 tailAt headAt := by unfold Balanced; decide +kernel
example : DirectedFactor tailAt headAt red ∧ ¬DirectedFactor tailAt headAt {0, 1} := by
  unfold DirectedFactor; decide +kernel
example : ∃ H : Fin 1 → Finset (Fin 4), Factors parallel (all₄ \ red) H := by
  apply complete_prescribed parallel (F := fun _ : Fin 1 => red) (by decide)
  · unfold Factors Pairwise TwoFactor; decide +kernel
  · decide +kernel
-- The wrong local degrees are rejected even if the number of IDs looks plausible.
private def irregular : EdgeIndexedMultigraph (Fin 4) (Fin 4) where
  ends _ := s(0, 1)
  loopless := by decide +kernel
example : (partitions irregular 1 univ).card = 0 := by decide +kernel

-- Two disconnected double edges. No connected Euler-tour hypothesis is available.
private def separate : EdgeIndexedMultigraph (Fin 4) (Fin 4) where
  ends e := if e < 2 then s(0, 1) else s(2, 3)
  loopless := by decide +kernel
example : (partitions separate 1 univ).card = 1 ∧ TwoFactor separate univ := by
  unfold TwoFactor; decide +kernel

-- K₅: steps +1 and +2 modulo 5 give the rim pentagon and the pentagram. All
-- ten original unordered pairs occur exactly once; each layer has five IDs.
private abbrev ID := Fin 2 × Fin 5
private def five : EdgeIndexedMultigraph (Fin 5) ID where
  ends e := s(e.2, e.2 + (if e.1 = 0 then 1 else 2))
  loopless := by decide +kernel
private def pentagons (i : Fin 2) : Finset ID := univ.filter fun e => e.1 = i
private theorem pentagons_ok : Factors five univ pentagons := by
  unfold Factors Pairwise TwoFactor; decide +kernel
example : Function.Injective five.ends := by intro e d; revert d e; decide +kernel
example : five.underlying = ⊤ := by
  ext u v; rw [five.underlying_adj]; revert u v; decide +kernel
example : (pentagons 0).card = 5 ∧ (pentagons 1).card = 5 ∧
    ∀ v, (incident five univ v).card = 4 := by decide +kernel
example : ∃ D : Routing five univ 2, D.layer five = pentagons :=
  routing_of_factors five pentagons_ok
example : (candidates five univ).card = 12 := by decide +kernel
example : ∀ v, (restrict five (pentagons 1)).degree v = 2 := fun v =>
  (restrict_degree five (pentagons 1) v).trans (pentagons_ok.2.2 1 v)

end PetersenTwoFactorizationTest
