/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BlockLatticeVarietyKourovka11Problem93
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Setoid.Basic

/-!
# Regression tests for Kourovka Notebook Problem 9.62

## References

The five-point partition computation adapts `partition_counterexample` from
`MathlibExt.GroupTheory.BlockLatticeVarietyKourovka11Problem93` by relabeling the points.
-/

open MathlibExt.GroupTheory.BlockLatticeVarietyKourovka11Problem93Wanted
open MathlibExt.GroupTheory.BlockLatticeVarietyFiniteLatticesKourovka9Problem62Wanted
open scoped Pointwise

-- With every variable assigned the sole nonempty block of the trivial group, both
-- comparison terms evaluate to that block. Compute each value before comparing them.
example :
    let v : ℕ → Set PUnit := fun _ ↦ (1 : PUnit) • ((⊤ : Subgroup PUnit) : Set PUnit)
    let x := LatticeTerm.var 0
    let y := LatticeTerm.var 1
    let z := LatticeTerm.var 2
    let a := LatticeTerm.var 3
    let b := LatticeTerm.var 4
    let w := (x.inf z).inf y
    (w.inf (b.sup (a.inf ((x.inf z).sup (y.inf z))))).evalBlock v = v 0 ∧
      (w.inf (b.sup (a.inf (((x.inf z).sup y).inf z)))).evalBlock v = v 0 := by
  simp only [LatticeTerm.evalBlock_var, LatticeTerm.evalBlock_inf, LatticeTerm.evalBlock_sup,
    Set.inter_self, blockSup_cosets, sup_idem, and_self]

-- The left term separates 2 and 4; the right term connects them. The assignments are
-- explicit class labels, and the right side is computed by two paths in joins of setoids.
example : ∃ (v : ℕ → Setoid (Fin 5)) (p q : LatticeTerm), ¬ (p.eval v) 2 4 ∧ (q.eval v) 2 4 := by
  let v : ℕ → Setoid (Fin 5) := fun n ↦ match n with
    | 0 => Setoid.ker (![2, 0, 0, 3, 0] : Fin 5 → ℕ)
    | 1 => Setoid.ker (![0, 1, 0, 1, 0] : Fin 5 → ℕ)
    | 2 => Setoid.ker (![2, 0, 0, 2, 0] : Fin 5 → ℕ)
    | 3 => Setoid.ker (![2, 1, 0, 2, 4] : Fin 5 → ℕ)
    | _ => Setoid.ker (![0, 1, 0, 3, 3] : Fin 5 → ℕ)
  let x := LatticeTerm.var 0
  let y := LatticeTerm.var 1
  let z := LatticeTerm.var 2
  let a := LatticeTerm.var 3
  let b := LatticeTerm.var 4
  let w := (x.inf z).inf y
  refine ⟨v, w.inf (b.sup (a.inf ((x.inf z).sup (y.inf z)))),
    w.inf (b.sup (a.inf (((x.inf z).sup y).inf z))), ?_⟩
  have hleft : (w.inf (b.sup (a.inf ((x.inf z).sup (y.inf z))))).eval v =
      ((v 0 ⊓ v 2) ⊓ v 1) ⊓ (v 4 ⊔ v 3 ⊓ (v 0 ⊓ v 2 ⊔ v 1 ⊓ v 2)) := by
    simp only [w, x, y, z, a, b, LatticeTerm.eval_var, LatticeTerm.eval_inf, LatticeTerm.eval_sup]
  have hright : (w.inf (b.sup (a.inf (((x.inf z).sup y).inf z)))).eval v =
      ((v 0 ⊓ v 2) ⊓ v 1) ⊓ (v 4 ⊔ v 3 ⊓ ((v 0 ⊓ v 2 ⊔ v 1) ⊓ v 2)) := by
    simp only [w, x, y, z, a, b, LatticeTerm.eval_var, LatticeTerm.eval_inf, LatticeTerm.eval_sup]
  rw [hleft, hright]
  constructor
  · have hyz : v 1 ⊓ v 2 ≤ v 0 := by
      simp only [v, Setoid.le_def, Setoid.inf_iff_and, Setoid.ker_def]
      decide
    have hax : v 3 ⊓ v 0 ≤ v 4 := by
      simp only [v, Setoid.le_def, Setoid.inf_iff_and, Setoid.ker_def]
      decide
    have hl : ((v 0 ⊓ v 2) ⊓ v 1) ⊓ (v 4 ⊔ v 3 ⊓ (v 0 ⊓ v 2 ⊔ v 1 ⊓ v 2)) ≤ v 4 :=
      inf_le_right.trans (sup_le le_rfl ((inf_le_inf_left _ (sup_le inf_le_left hyz)).trans hax))
    have h24 : ¬ v 4 2 4 := by
      simp only [v, Setoid.ker_def]
      decide
    exact fun h ↦ h24 (hl h)
  · let j := v 0 ⊓ v 2 ⊔ v 1
    have hjl : v 0 ⊓ v 2 ≤ j := le_sup_left
    have hjr : v 1 ≤ j := le_sup_right
    have hy02 : v 1 0 2 := rfl
    have hxz21 : (v 0 ⊓ v 2) 2 1 := ⟨rfl, rfl⟩
    have hy13 : v 1 1 3 := rfl
    have hj03 : j 0 3 := j.trans (hjr hy02) (j.trans (hjl hxz21) (hjr hy13))
    let k := v 4 ⊔ v 3 ⊓ (j ⊓ v 2)
    have hkl : v 4 ≤ k := le_sup_left
    have hkr : v 3 ⊓ (j ⊓ v 2) ≤ k := le_sup_right
    have hb20 : v 4 2 0 := rfl
    have ha03 : (v 3 ⊓ (j ⊓ v 2)) 0 3 := ⟨rfl, hj03, rfl⟩
    have hb34 : v 4 3 4 := rfl
    exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, k.trans (hkl hb20) (k.trans (hkr ha03) (hkl hb34))⟩

example : ¬ blockLatticeVarietyContainsFiniteLattices :=
  blockLatticeVarietyContainsFiniteLattices_refuted
