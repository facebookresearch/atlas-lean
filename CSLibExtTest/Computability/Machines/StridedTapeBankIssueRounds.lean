/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.StridedTapeBankIssueRounds
public meta import CSLibExt.Computability.Machines.StridedTapeBankIssueRounds

open BankIssue
example : ∃ f : Fin 6 → Fin 2,Legal (fun i : Fin 6 => (1+4*i.val)%6) f :=
  (capacity 6 6 4 1 2 (by decide)).2 (by decide)
example : ¬∃ f : Fin 7 → Fin 2,Legal (fun i : Fin 7 => (1+4*i.val)%6) f :=
  fun h => (by decide : ¬7 ≤ 2*(6/Nat.gcd 6 4)) ((capacity 7 6 4 1 2 (by decide)).1 h)
example : ¬∃ f : Fin 3 → Fin 2,Legal (fun i : Fin 3 => (1+0*i.val)%5) f :=
  fun h => (by decide : ¬3 ≤ 2*(5/Nat.gcd 5 0)) ((capacity 3 5 0 1 2 (by decide)).1 h)
example : ∃ f : Fin 0 → Fin 0,Legal (fun i : Fin 0 => (7+3*i.val)%9) f :=
  (capacity 0 9 3 7 0 (by decide)).2 (by decide)
