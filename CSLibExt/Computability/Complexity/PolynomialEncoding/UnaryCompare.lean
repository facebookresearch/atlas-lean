/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnarySubtract

/-!
# Comparing two generated unary counts without changing them

Copy the first count, subtract the second from the copy, and test for zero. The difference
word is reclaimed, and the bound charges the full copies and cleanup, not just the Boolean
result. This comparison is used for the increasing orientation of numbered cost keys.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.TM2Program
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- Subtract slot 1 from the copied first count at 2, with loop scratch at 4. -/
def unaryLeSubtractIndices : Fin 3 ↪ Fin 5 where
  toFun i := match i.val with
    | 0 => 1
    | 1 => 4
    | _ => 2
  inj' := by decide

/-- Test whether the count at 0 is at most the count at 1. -/
noncomputable def unaryLe (l : Fin 5 ↪ K) : Program K Bool :=
  bind (copy (l 0) (l 2) (l 3)) fun _ =>
    bind (subtractUnary (unaryLeSubtractIndices.trans l)) fun _ =>
      bind (empty (l 2)) fun ok => bind (clear (l 2)) (fun _ => pure ok)

/-- Both input counts and all scratch stacks are unchanged at the end of the comparison. -/
theorem unaryLe_run (l : Fin 5 ↪ K) (S : Store K) (a b : ℕ)
    (ha : S (l 0) = cnt true a) (hb : S (l 1) = cnt true b)
    (he₂ : S (l 2) = []) (he₃ : S (l 3) = []) (he₄ : S (l 4) = []) :
    Works (unaryLe l) (3 * a + 4 * b + 7) S (some (decide (a ≤ b), S)) := by
  let p := unaryLeSubtractIndices.trans l
  let T := update S (l 2) (cnt true a)
  let U := update S (l 2) (cnt true (a - b))
  have ne {i j : Fin 5} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hCopy := addUnary_run (l 0) (l 2) (l 3) (ne (by decide)) (ne (by decide))
    (ne (by decide)) S a 0 ha he₂ he₃
  rw [Nat.add_zero] at hCopy
  have ht₁ : T (p 0) = cnt true b := (update_of_ne (ne (by decide)) _ _).trans hb
  have ht₄ : T (p 1) = [] := (update_of_ne (ne (by decide)) _ _).trans he₄
  have ht₂ : T (p 2) = cnt true a := update_self _ _ _
  have hSub := subtractUnary_run p T b a ht₁ ht₄ ht₂
  have hU : update T (p 2) (cnt true (a - b)) = U := by
    change update T (l 2) (cnt true (a - b)) = U
    simp only [T, U, update_idem]
  rw [hU] at hSub
  have hu₂ : U (l 2) = cnt true (a - b) := update_self _ _ _
  have hbool : (cnt true (a - b)).isEmpty = decide (a ≤ b) := by
    by_cases h : a ≤ b
    · simp [Nat.sub_eq_zero_of_le h, cnt, h]
    · have ht : 0 < a - b := by omega
      cases heq : a - b with
      | zero => omega
      | succ c => simp [cnt, h]
  have hCheck := empty_run (l 2) U
  rw [hu₂, hbool] at hCheck
  have hClear := clear_run (l 2) U
  have hStore : update U (l 2) [] = S := by
    simp only [U, update_idem, ← he₂, update_eq_self]
  rw [hu₂, hStore] at hClear
  simp only [cnt, List.length_replicate] at hClear
  let finish (ok : Bool) : Program K Bool := bind (clear (l 2)) (fun _ => pure ok)
  have hLast := bind_some (q := fun _ => pure (decide (a ≤ b))) hClear (pure_run _ S)
  have hTail := bind_some (q := fun _ => bind (empty (l 2)) finish) hSub
    (bind_some (q := finish) hCheck hLast)
  have h := bind_some (q := fun _ => bind (subtractUnary p) (fun _ => bind (empty (l 2)) finish))
    hCopy hTail
  exact h.mono (by omega)

end Cslib.Complexity.PolynomialEncoding.StackWords
