/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.CompactInputSafety

open ControlTheory

variable {U : Type*} [TopologicalSpace U] [CompactSpace U] [T2Space U]

private def copyInput : Cslib.FLTS U U := ⟨fun _ u => u⟩

-- Horizon zero imposes no input permission, even if every permission set is empty.
example (x : U) (input : Nat → U) (safe : Nat → Set U) (hx : x ∈ safe 0) :
    SafePermittedThrough copyInput safe (fun _ => ∅) x input 0 := by
  refine ⟨fun n hn => ?_, fun n hn => (Nat.not_lt_zero n hn).elim⟩
  have zero : n = 0 := Nat.eq_zero_of_le_zero hn
  simpa only [zero, trajectory_zero] using hx

-- A diagonal permission preserves the chosen initial value and checks it against each target.
example (starts : Set U) (compact : IsCompact starts) (target : Nat → Set U)
    (closed : ∀ k, IsClosed (target k))
    (finiteChecks : ∀ h, ∃ x ∈ starts, ∀ k < h, x ∈ target k) :
    ∃ x ∈ starts, ∀ k, x ∈ target k := by
  let permit (k : Nat) : Set (U × U) := {p | p.1 = p.2} ∩ Prod.snd ⁻¹' target k
  have closedPermit (k : Nat) : IsClosed (permit k) :=
    (isClosed_eq continuous_fst continuous_snd).inter ((closed k).preimage continuous_snd)
  have update : Continuous (fun p : U × U => copyInput.tr p.1 p.2) := continuous_snd
  have prefixChecks (h : Nat) : ∃ x ∈ starts, ∃ input : Nat → U,
      SafePermittedThrough copyInput (fun _ => Set.univ) permit x input h := by
    obtain ⟨x, inStarts, each⟩ := finiteChecks h
    have state (n : Nat) : trajectory copyInput x (fun _ => x) n = x := by
      cases n with
      | zero => exact trajectory_zero _ _ _
      | succ n => exact trajectory_succ _ _ _ n
    exact ⟨x, inStarts, fun _ => x, fun _ _ => Set.mem_univ _,
      fun n hn => ⟨state n, each n hn⟩⟩
  obtain ⟨x, inStarts, input, _, allowed⟩ :=
    (exists_compactSafeRun_iff copyInput update starts compact (fun _ => Set.univ)
      permit (fun _ => isClosed_univ) closedPermit).mpr prefixChecks
  have state (n : Nat) : trajectory copyInput x input n = x := by
    induction n with
    | zero => exact trajectory_zero _ _ _
    | succ n ih =>
      have successor : trajectory copyInput x input (n + 1) = input n := trajectory_succ _ _ _ n
      exact successor.trans ((allowed n).1.symm.trans ih)
  refine ⟨x, inStarts, fun n => ?_⟩
  have same : input n = x := (allowed n).1.symm.trans (state n)
  exact same ▸ (allowed n).2
