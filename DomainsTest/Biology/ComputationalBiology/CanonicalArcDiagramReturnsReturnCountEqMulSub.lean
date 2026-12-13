/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.CanonicalArcDiagramReturnsReturnCountEqMulSub

/-!
# Tests for canonical arc diagram return counts

Two stacks of length two give a return at position seven and an isolated vertex at position
eight, whose cut is closed. The examples check canonicality, a positive return count, and the
counting formula with a nonempty suffix.

## References

E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
proof of Proposition 2 (the count in the numerator of equation (7.7)).
-/

namespace DomainsTest.Biology.ComputationalBiology.CanonicalArcDiagramReturnsReturnCountEqMulSub

open MetaMathlibExt (PartialChordDiagram)
open WantedExt.Biology.ComputationalBiology.CanonicalArcDiagramReturnsWanted
open Domains.Biology.ComputationalBiology.TopologicalRNAStructures

private def stackedDiagram : PartialChordDiagram 16 :=
  ⟨Equiv.swap 0 6 * Equiv.swap 1 5 * Equiv.swap 8 15 * Equiv.swap 9 14, by decide +kernel⟩

private theorem stacked_canonical : IsCanonical stackedDiagram 2 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨l, r, hl, hmonoR, hlr, he⟩
    have h01 : l 0 < l 1 := hl (by decide)
    have h10 := hlr 1 0
    have hr01 : r 0 = stackedDiagram.val (l 0) := (he 0).symm
    have hr11 : r 1 = stackedDiagram.val (l 1) := (he 1).symm
    have hrr : r 0 < r 1 := hmonoR (by decide)
    rw [hr01] at h10
    rw [hr01, hr11] at hrr
    have hc : ∀ a b : Fin 16, a < b → b < stackedDiagram.val a →
        stackedDiagram.val a < stackedDiagram.val b → False := by decide +kernel
    exact hc (l 0) (l 1) h01 h10 hrr
  · unfold HasMinArcLength
    decide +kernel
  · unfold HasMinStackLength IsArcAt
    decide +kernel

private theorem stacked_return : HasReturn stackedDiagram 7 := by
  unfold HasReturn
  decide +kernel

example : ∀ j : Fin 16, j.val < 8 → (stackedDiagram.val j).val < 8 := by
  decide +kernel

example : ¬ HasReturn stackedDiagram 8 := by
  unfold HasReturn
  decide +kernel

example : 0 < returnCount 2 2 16 7 := by
  rw [returnCount]
  exact Nat.card_pos_iff.mpr ⟨⟨⟨stackedDiagram, stacked_canonical, stacked_return⟩⟩, inferInstance⟩

example : returnCount 2 2 16 7 =
    diagramCount 2 2 9 * (diagramCount 2 2 7 - diagramCount 2 2 6) := by
  exact returnCount_eq_mul_sub 2 2 16 7 (by decide) (by decide) (by decide) (by decide)

end DomainsTest.Biology.ComputationalBiology.CanonicalArcDiagramReturnsReturnCountEqMulSub
