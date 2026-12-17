/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.TwoLift
import Mathlib.Tactic.NormNum

open SimpleGraph

private abbrev square : SimpleGraph (Fin 2 ⊕ Fin 2) := completeBipartiteGraph (Fin 2) (Fin 2)

private instance : DecidableRel square.Adj
  | .inl _, .inl _ => isFalse (by simp [square])
  | .inl _, .inr _ => isTrue (by simp [square])
  | .inr _, .inl _ => isTrue (by simp [square])
  | .inr _, .inr _ => isFalse (by simp [square])

-- Both signs occur on this 4-cycle: only the edge between the two `0` vertices is negative.
private def signing : square.EdgeLabeling (Fin 2) :=
  fun e ↦ if e.1 = s(Sum.inl 0, Sum.inr 0) then 1 else 0

example : signing.signedAdjMatrix (.inl 0) (.inr 1) = 1 ∧
    signing.signedAdjMatrix (.inl 0) (.inr 0) = -1 ∧
    signing.signedAdjMatrix (.inr 0) (.inl 0) = -1 ∧
    signing.signedAdjMatrix (.inl 0) (.inl 1) = 0 := by
  simp only [EdgeLabeling.signedAdjMatrix_apply]
  have hpos : signing.get (.inl 0) (.inr 1) (by decide) = 0 := by decide
  have hneg : signing.get (.inl 0) (.inr 0) (by decide) = 1 := by decide
  have hneg' : signing.get (.inr 0) (.inl 0) (by decide) = 1 := by decide
  have hnon : ¬ square.Adj (.inl 0) (.inl 1) := by decide
  norm_num [hnon, show square.Adj (.inl 0) (.inr 1) by decide,
    show square.Adj (.inl 0) (.inr 0) by decide,
    show square.Adj (.inr 0) (.inl 0) by decide, hpos, hneg, hneg']

example : signing.twoLift.Adj (.inl 0, 0) (.inr 1, 0) ∧
    signing.twoLift.Adj (.inl 0, 1) (.inr 1, 1) ∧
    ¬ signing.twoLift.Adj (.inl 0, 0) (.inr 1, 1) := by decide

example : signing.twoLift.Adj (.inl 0, 0) (.inr 0, 1) ∧
    signing.twoLift.Adj (.inl 0, 1) (.inr 0, 0) ∧
    ¬ signing.twoLift.Adj (.inl 0, 0) (.inr 0, 0) ∧
    ¬ signing.twoLift.Adj (.inl 0, 0) (.inl 0, 1) := by decide

example : signing.twoLift.IsRegularOfDegree 2 := by
  apply signing.isRegularOfDegree_twoLift
  change ∀ v, square.degree v = 2
  decide

example : signing.twoLift.degree (.inl 0, 0) = 2 ∧ signing.twoLift.degree (.inl 0, 1) = 2 := by
  decide

example : signing.twoLift.IsBipartite :=
  signing.isBipartite_twoLift (IsBipartite.completeBipartiteGraph _ _)

example : Fintype.card (Fin 2 ⊕ Fin 2) * 2 = Fintype.card ((Fin 2 ⊕ Fin 2) × Fin 2) := by
  simp
