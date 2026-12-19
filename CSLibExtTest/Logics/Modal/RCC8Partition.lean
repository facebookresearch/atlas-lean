/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.RCC8Partition
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.DenselyOrdered

open Cslib.Modal.RCC8

private def interval (a b : ℝ) (h : a < b) : Region ℝ :=
  ⟨Set.Icc a b, ⟨a, le_rfl, h.le⟩, by rw [interior_Icc, closure_Ioo h.ne]⟩

private def left : Region ℝ := interval 0 1 (by norm_num)
private def right : Region ℝ := interval 1 2 (by norm_num)

private theorem touches : Rel.ec.Holds left right := by
  change Disjoint (interior (Set.Icc (0 : ℝ) 1)) (interior (Set.Icc 1 2)) ∧
    ¬ Disjoint (Set.Icc (0 : ℝ) 1) (Set.Icc 1 2)
  simp only [interior_Icc]
  refine ⟨Set.disjoint_left.mpr (fun _ hx hy => lt_asymm hx.2 hy.1), ?_⟩
  intro h
  have hleft : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  exact Set.disjoint_left.mp h hleft (by norm_num)

-- The intervals meet at one endpoint; no other label describes that pair.
example {r : Rel} (h : r.Holds left right) : r = .ec := rel_eq_of_holds h touches

example : ∃! r : Rel, r.Holds left right := existsUnique_rel left right

-- Equal regions cannot also be classified as proper parts or as disconnected.
example (s : Region ℝ) {r : Rel} (h : r.Holds s s) : r = .eq :=
  rel_eq_of_holds h (show Rel.eq.Holds s s from rfl)
