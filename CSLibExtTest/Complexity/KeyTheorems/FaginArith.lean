/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.Fagin.Arith

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin.Arith.Tests

open MetaMathlibExt.Complexity.KeyTheorems.Fagin NFO Arith

-- Base-`n` values, most significant digit first.
example : tval 3 [] = 0 := rfl
example : tval 3 [(1 : Fin 3), 2] = 5 := by decide
example : tval 10 [(4 : Fin 10), 0, 7] = 407 := by decide
example : tval 3 [(2 : Fin 3), 2] + 1 = 3 ^ 2 := by decide
example : tval 3 [(2 : Fin 3), 1] ≠ tval 3 [(1 : Fin 3), 2] := by decide

/-- Relations on `Fin 3`: symbol `0` is the standard order, `1` the binary counter
(`[v, i]` holds when bit `i` of `v + 1` is set), `2` addition of three single digits. -/
private def S3 (i : ℕ) (l : List (Fin 3)) : Prop :=
  match i, l with
  | 0, [a, b] => a < b
  | 1, [v, j] => Nat.testBit (v.val + 1) j.val = true
  | 2, [a, b, c] => a.val + b.val = c.val
  | _, _ => False

private theorem hlt3 : ∀ a b : Fin 3, S3 0 [a, b] ↔ a < b := fun _ _ => Iff.rfl

private def ρ0 : ℕ → Fin 3 := fun _ => 0

/-- Variables `1, 2` hold the digits `0, 2` (value `2`), variables `3, 4` hold `1, 0`
(value `3`). -/
private def ρ1 : ℕ → Fin 3 := fun i => [0, 0, 2, 1, 0].getD i 0

private theorem names1 : Names ([1, 2] ++ [3, 4]) 5 := ⟨by decide, by decide⟩

-- The standard order satisfies the order axioms; the counter relation is not irreflexive.
example : Eval S3 (orderAx 0) ρ0 :=
  (eval_orderAx S3 0 ρ0).2 ⟨fun a => lt_irrefl a, fun _ _ _ => lt_trans,
    fun _ _ h => lt_or_gt_of_ne h⟩
example : ¬ Eval S3 (orderAx 1) ρ0 := fun h =>
  (eval_orderAx S3 1 ρ0).1 h |>.1 0 (rfl : Nat.testBit (0 + 1) 0 = true)

-- First vertex and successor.
example : Eval S3 (isFirst 0 0 1) ρ0 := (eval_isFirst hlt3 (by norm_num) ρ0).2 rfl
example : ¬ Eval S3 (isFirst 0 2 3) ρ1 := fun h =>
  absurd ((eval_isFirst hlt3 (by norm_num) ρ1).1 h) (by decide)
example : Eval S3 (succV 0 4 3 5) ρ1 := (eval_succV hlt3 (by norm_num) (by norm_num) ρ1).2 rfl
example : ¬ Eval S3 (succV 0 3 4 5) ρ1 := fun h =>
  absurd ((eval_succV hlt3 (by norm_num) (by norm_num) ρ1).1 h) (by decide)

-- `3 = 2 + 1` on two-digit numbers, and the comparison `2 < 3`.
example : Eval S3 (tSucc 0 [1, 2] [3, 4] 5) ρ1 :=
  (eval_tSucc hlt3 names1 rfl ρ1).2 (by decide)
example : ¬ Eval S3 (tSucc 0 [3, 4] [1, 2] 5) ρ1 := fun h =>
  absurd ((eval_tSucc hlt3 (ys := [1, 2]) (xs := [3, 4]) ⟨by decide, by decide⟩ rfl ρ1).1 h)
    (by decide)
example : Eval S3 (tLt 0 [1, 2] [3, 4] 5) ρ1 := (eval_tLt hlt3 names1 rfl ρ1).2 (by decide)
example : ¬ Eval S3 (tLt 0 [3, 4] [1, 2] 5) ρ1 := fun h =>
  absurd ((eval_tLt hlt3 (ys := [1, 2]) (xs := [3, 4]) ⟨by decide, by decide⟩ rfl ρ1).1 h)
    (by decide)

-- Constants, embeddings and adding a constant.
example : Eval S3 (tConst 0 2 [1, 2] 5) ρ1 :=
  (eval_tConst hlt3 (by norm_num) ⟨by decide, by decide⟩ (by simp) ρ1).2 (by decide)
example : ¬ Eval S3 (tConst 0 2 [3, 4] 5) ρ1 := fun h =>
  absurd ((eval_tConst hlt3 (by norm_num) ⟨by decide, by decide⟩ (by simp) ρ1).1 h) (by decide)
example : Eval S3 (tPow 0 1 [3, 4] 5) ρ1 :=
  (eval_tPow hlt3 (by norm_num) ⟨by decide, by decide⟩ (by simp) ρ1).2 (by decide)
example : Eval S3 (tEmb2 0 [3, 4] 3 4 5) ρ1 :=
  (eval_tEmb2 hlt3 ⟨by decide, by decide⟩ (by norm_num) (by norm_num) (by simp) ρ1).2 (by decide)
example : Eval S3 (tAddConst 0 1 [1, 2] [3, 4] 5) ρ1 :=
  (eval_tAddConst hlt3 1 names1 rfl ρ1).2 (by decide)
example : ¬ Eval S3 (tAddConst 0 2 [1, 2] [3, 4] 5) ρ1 := fun h =>
  absurd ((eval_tAddConst hlt3 2 names1 rfl ρ1).1 h) (by decide)

-- The counting axioms hold of the counter relation and fail for addition.
example : Eval S3 (cntAx 0 1) ρ0 := (eval_cntAx hlt3 1 ρ0).2 fun _ _ => Iff.rfl
example : ¬ Eval S3 (cntAx 0 2) ρ0 := fun h =>
  (((eval_cntAx hlt3 2 ρ0).1 h 0 0).2 (by decide) : False)

-- The addition axioms for one-digit numbers hold of addition and fail for the counter.
example : Eval S3 (addAx 0 2 1) ρ0 := by
  refine (eval_addAx hlt3 2 1 ρ0).2 fun a b c ha hb hc => ?_
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 ha
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 hb
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.1 hc
  simp only [tval_singleton]
  exact Iff.rfl
example : ¬ Eval S3 (addAx 0 1 1) ρ0 := fun h =>
  (((eval_addAx hlt3 1 1 ρ0).1 h [0] [0] [0] rfl rfl rfl).2 (by decide) : False)

end MetaMathlibExt.Complexity.KeyTheorems.Fagin.Arith.Tests
