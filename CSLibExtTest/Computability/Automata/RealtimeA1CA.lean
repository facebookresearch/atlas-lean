/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.RealtimeA1CA
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.NormNum

open Cslib.RealtimeA1CAWanted

private def retest : RealtimeA1CA Unit Bool where
  kind := fun _ ↦ .ex
  init := false
  accept := true
  trans := fun
    | false, .marker .left, .zero => {(false, .dec)}
    | false, .marker .left, .nonzero => {(true, .inc)}
    | true, .sym (), .zero => {(true, .zero)}
    | true, .marker .right, .zero => {(true, .zero)}
    | _, _, _ => ∅

-- The second step on the left end-marker must test the updated counter, which is −1.
example : a1ca_accepts retest [()] := by
  norm_num [a1ca_accepts, retest, extendInput, List.foldr, counterTest, CounterIncr.toInt]

private def fork (k : StateKind) : RealtimeA1CA Unit (Option Bool) where
  kind := fun
    | none => k
    | some _ => .ex
  init := none
  accept := some true
  trans := fun
    | none, _, _ => {(some true, .zero), (some false, .zero)}
    | some b, _, _ => {(some b, .zero)}

-- A true and a false child accept existentially but not universally. Even the empty
-- word is processed with both end-markers, so the first transition must be taken.
example : a1ca_accepts (fork .ex) [] ∧ ¬ a1ca_accepts (fork .univ) [] := by
  simp [a1ca_accepts, fork, extendInput, List.foldr, CounterIncr.toInt,
    Finset.forall_mem_insert, or_and_right, exists_or]

private def stuck : RealtimeA1CA Unit Unit where
  kind := fun _ ↦ .univ
  init := ()
  accept := ()
  trans := fun _ _ _ ↦ ∅

-- Being in the accepting state does not make a stuck branch accept before the end.
example : ¬ a1ca_accepts stuck [] := by
  simp [a1ca_accepts, stuck, extendInput, List.foldr]
