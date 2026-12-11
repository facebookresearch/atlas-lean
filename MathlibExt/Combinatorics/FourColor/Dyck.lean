/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/dyck.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/
module

public import Mathlib.Data.Nat.Notation

/-!
# Dyck numbers

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`dyck.v`).

`dyck n` is the number of balanced bracket words of length `n`, and `genDyck m n` the number of
balanced bracket word fragments of length `n` with `m - 1` extra closing brackets, so that
`dyck n = genDyck 1 n`. Thus `dyck (2 n)` is the Catalan number `C n` and `dyck (2 n + 1) = 0`.
The numbers are defined by a non-standard recurrence that simplifies the correctness proofs of the
initial colour and chromogram trees of the reducibility check: Dyck numbers are the only link
between those two trees.

## Main definitions

* `MetaMathlibExt.FourColor.genDyck`, `MetaMathlibExt.FourColor.dyck`.

## Main statements

* `MetaMathlibExt.FourColor.genDyck_max`, `MetaMathlibExt.FourColor.genDyck_all_close`,
  `MetaMathlibExt.FourColor.even_dyck_pos`.

## Gonthier names

| Gonthier | Lean |
| --- | --- |
| `gen_dyck` | `genDyck` |
| `dyck` | `dyck` |
| `gen_dyck_max` | `genDyck_max` |
| `gen_dyck_all_close` | `genDyck_all_close` |
| `even_dyck_pos` | `even_dyck_pos` |

## References

* G. Gonthier, *Formal proof — the four-color theorem*, Notices Amer. Math. Soc. 55 (2008),
  1382–1393; the Coq development math-comp/fourcolor.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- **Generalised Dyck numbers** (Gonthier's `gen_dyck`): `genDyck m n` counts the bracket words
of length `n` that close `m - 1` brackets more than they open and never close more than that
before the end; by the recurrence `genDyck 1 0 = 1`, `genDyck m 0 = 0` for `m ≠ 1`,
`genDyck 0 (n + 1) = 0` and `genDyck (m + 1) (n + 1) = genDyck (m + 2) n + genDyck m n`. -/
def genDyck : ℕ → ℕ → ℕ
  | 1, 0 => 1
  | m + 1, n + 1 => genDyck (m + 2) n + genDyck m n
  | _, _ => 0
termination_by structural _ n => n

@[simp] theorem genDyck_zero_succ (n : ℕ) : genDyck 0 (n + 1) = 0 := rfl

@[simp] theorem genDyck_zero_left (n : ℕ) : genDyck 0 n = 0 := by
  cases n <;> rfl

theorem genDyck_succ_succ (m n : ℕ) :
    genDyck (m + 1) (n + 1) = genDyck (m + 2) n + genDyck m n := by
  cases m <;> rfl

/-- **Dyck numbers** (Gonthier's `dyck`): `dyck n = genDyck 1 n`, the number of balanced bracket
words of length `n`. -/
def dyck (n : ℕ) : ℕ := genDyck 1 n

/-- **Too many closing brackets** (Gonthier's `gen_dyck_max`): if `n + 1 < m` then
`genDyck m n = 0`. -/
theorem genDyck_max {m n : ℕ} (h : n + 1 < m) : genDyck m n = 0 := by
  induction n generalizing m with
  | zero =>
    match m, h with
    | m + 2, _ => rfl
  | succ n ih =>
    match m, h with
    | m + 1, h => rw [genDyck, ih (by omega), ih (by omega)]

/-- **Closing all brackets** (Gonthier's `gen_dyck_all_close`): `genDyck (m + 1) m = 1`. -/
theorem genDyck_all_close (m : ℕ) : genDyck (m + 1) m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [genDyck, ih, genDyck_max (by omega)]

/-- **Even Dyck numbers are positive** (Gonthier's `even_dyck_pos`): `0 < dyck (2 n)`. -/
theorem even_dyck_pos (n : ℕ) : 0 < dyck (2 * n) := by
  suffices h : ∀ m, 0 < genDyck (m + 1) (m + 2 * n) by simpa [dyck] using h 0
  induction n with
  | zero => intro m; simp [genDyck_all_close]
  | succ n ih =>
    intro m
    rw [show m + 2 * (n + 1) = (m + 2 * n + 1) + 1 by omega, genDyck,
      show m + 2 * n + 1 = (m + 1) + 2 * n by omega]
    exact Nat.lt_of_lt_of_le (ih (m + 1)) (Nat.le_add_right _ _)

end MetaMathlibExt.FourColor
