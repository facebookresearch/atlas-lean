/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.TerminatingNormalizing

/-!
# Tests for termination and normalization

These examples apply
`MathlibExt.Logic.TerminatingNormalizingWanted.terminating_implies_normalizing` to strict
descent on natural numbers and to both starting states of the Boolean counterexample.
They also check the counterexample's nontermination and its self-loop.
-/

namespace MathlibExtTest.Logic.TerminatingNormalizing

open Relation MathlibExt.Logic.TerminatingNormalizingWanted

example : (2 : Nat) < 3 ∧ ReflTransGen (fun x y : Nat => y < x) 3 0 ∧
    Normal (fun x y : Nat => y < x) 0 := by
  refine ⟨by decide, ?_, ?_⟩
  · obtain ⟨n, hpath, hnormal⟩ :=
      (terminating_implies_normalizing Nat (fun x y => y < x)).1 Nat.lt_wfRel.wf 3
    have hn : n = 0 := by
      by_contra h
      exact hnormal ⟨0, Nat.pos_of_ne_zero h⟩
    exact hn ▸ hpath
  · rintro ⟨n, hn⟩
    exact Nat.not_lt_zero n hn

example : ReflTransGen (fun x _ : Bool => x = false) false true ∧
    ReflTransGen (fun x _ : Bool => x = false) true true := by
  have paths (x : Bool) : ReflTransGen (fun x _ : Bool => x = false) x true := by
    obtain ⟨n, hpath, hnormal⟩ :=
      (terminating_implies_normalizing Bool (fun x _ => x = false)).2.1 x
    cases n with
    | false => exact (hnormal ⟨false, rfl⟩).elim
    | true => exact hpath
  exact ⟨paths false, paths true⟩

example : ¬ Terminating (fun x _ : Bool => x = false) ∧
    (fun x _ : Bool => x = false) false false ∧
    (fun x _ : Bool => x = false) false true := by
  exact ⟨(terminating_implies_normalizing Bool (fun x _ => x = false)).2.2, rfl, rfl⟩

end MathlibExtTest.Logic.TerminatingNormalizing
