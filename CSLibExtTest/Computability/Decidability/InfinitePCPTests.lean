/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.InfinitePCP
import CSLibExt.Foundations.Data.OmegaSequence.UltimatelyPeriodic
import Mathlib.Data.Fintype.EquivFin

/-!
# Tests for infinite Post correspondence

For a single-letter input alphabet, compare two erasures, a first-symbol mismatch,
and a pair with images of different lengths that agrees along the whole stream.
-/

open Cslib Cslib.Decidability.Post

private def erase : FreeMonoid Unit →* FreeMonoid Bool := FreeMonoid.lift fun _ ↦ 1

example : InfinitePCP erase erase :=
  infinitePCP_of_erasing () (FreeMonoid.lift_eval_of _ _) (FreeMonoid.lift_eval_of _ _)

private def zeroLetter : FreeMonoid Unit →* FreeMonoid Bool :=
  FreeMonoid.lift fun _ ↦ FreeMonoid.of false

private def oneLetter : FreeMonoid Unit →* FreeMonoid Bool :=
  FreeMonoid.lift fun _ ↦ FreeMonoid.of true

example : ¬InfinitePCP zeroLetter oneLetter := by
  rw [infinitePCP_iff_forall_prefix]
  rintro ⟨ω, hω⟩
  have h := hω (ω.take 1) fun i ↦ by simp
  simp [zeroLetter, oneLetter] at h

private def oneCopy : FreeMonoid Unit →* FreeMonoid Unit :=
  FreeMonoid.lift fun _ ↦ FreeMonoid.of ()

private def twoCopies : FreeMonoid Unit →* FreeMonoid Unit :=
  FreeMonoid.lift fun _ ↦ FreeMonoid.ofList [(), ()]

private theorem unary_images (u : List Unit) :
    (oneCopy (FreeMonoid.ofList u)).toList = List.replicate u.length () ∧
    (twoCopies (FreeMonoid.ofList u)).toList = List.replicate (2 * u.length) () := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [FreeMonoid.ofList_cons, map_mul, map_mul, FreeMonoid.toList_mul, FreeMonoid.toList_mul]
    rw [ih.1, ih.2]
    simp only [oneCopy, twoCopies, FreeMonoid.lift_eval_of, FreeMonoid.toList_of,
      FreeMonoid.toList_ofList, List.length_cons, Nat.mul_succ]
    constructor
    · simp [List.replicate_succ]
    · rw [Nat.add_comm (2 * u.length) 2, ← List.replicate_append_replicate]
      rfl

example : InfinitePCP oneCopy twoCopies := by
  refine (infinitePCP_iff_forall_prefix _ _).2 ⟨ωSequence.const (), fun u _ ↦ Or.inl ?_⟩
  rw [(unary_images u).1, (unary_images u).2]
  exact ⟨List.replicate u.length (), by simp [two_mul]⟩

-- The same morphisms have no nonempty finite PCP solution: lengths would be n and 2n.
example : ¬PCP [([()], [(), ()])] := by
  let e : Fin (Fintype.card Unit) ≃ Unit := (Fintype.equivFin Unit).symm
  have he : (List.ofFn fun i ↦ ((oneCopy (FreeMonoid.of (e i))).toList,
      (twoCopies (FreeMonoid.of (e i))).toList)) = [([()], [(), ()])] := by
    simp [oneCopy, twoCopies, List.ofFn_succ]
  rw [← he, pcp_iff_exists_nonempty_word e oneCopy twoCopies]
  rintro ⟨u, hu, heq⟩
  have hlen := congrArg (fun w : FreeMonoid Unit ↦ w.toList.length) heq
  simp only [(unary_images u).1, (unary_images u).2, List.length_replicate] at hlen
  exact hu (List.length_eq_zero_iff.mp (by omega))

-- The initial true is not repeated; the suffix from position one repeats false.
example : MetaMathlibExt.IsUltimatelyPeriodic ⇑(ωSequence.mk fun n ↦ n == 0) := by
  apply (ωSequence.isUltimatelyPeriodic_iff_exists_append _).2
  refine ⟨[true], [false], by decide, ωSequence.ext fun n ↦ ?_⟩
  cases n with
  | zero => simp
  | succ n =>
    rw [ωSequence.get_append_right' (by simp)]
    simp

-- The identity stream cannot take the same value a positive block length apart.
example : ¬MetaMathlibExt.IsUltimatelyPeriodic ⇑(ωSequence.mk id : ωSequence ℕ) := by
  rw [ωSequence.isUltimatelyPeriodic_iff_exists_append]
  rintro ⟨u, v, hv, he⟩
  have h₀ := congrArg (fun s : ωSequence ℕ ↦ s (u.length + 0)) he
  have h₁ := congrArg (fun s : ωSequence ℕ ↦ s (u.length + v.length)) he
  simp only [ωSequence.get_append_right, ωSequence.get_fun, Nat.zero_mod, Nat.mod_self, id_eq]
    at h₀ h₁
  omega

-- This test deliberately checks that the defining equation is available to importers.
example {A B : Type*} [Finite A] [Finite B] (h g : FreeMonoid A →* FreeMonoid B) :
    InfinitePCP h g ↔ ∃ ω : ωSequence A, IsInfiniteSolution h g ω :=
  Iff.rfl

example (h g : FreeMonoid Empty →* FreeMonoid Unit) : ¬InfinitePCP h g := by
  rw [infinitePCP_iff_forall_prefix]
  rintro ⟨ω, -⟩
  exact (ω 0).elim
