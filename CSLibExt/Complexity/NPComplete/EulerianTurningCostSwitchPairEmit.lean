/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrameAppend
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrames
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryEmitLoop

/-!
# Writing one distinct ordered switch pair

The switch block visits two increasing finite intervals. Their unary loop registers hold the
one-based indices so they can be compared and framed without changing either loop counter.
Omit the diagonal and emit the two counts in order for all other pairs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- A switch record stores the two one-based wire counters in unary. -/
def switchPairWord (i j : ℕ) : List Bool :=
  delimit (cnt true (i + 1)) ++ delimit (cnt true (j + 1))

/-- The diagonal contributes no switch. -/
def switchFragment (i j : ℕ) : List Bool := if i = j then [] else switchPairWord i j

/-- Both count fields share the output accumulator and dedicated frame-copy scratch. -/
def switchFrameIndices (second : Bool) : Fin 4 ↪ Fin 7 where
  toFun i := match i.val with
    | 0 => if second then 1 else 0
    | 1 => 6
    | 2 => 4
    | _ => 5
  inj' := by cases second <;> decide

/-- Compare the one-based counters and print the distinct pair. -/
noncomputable def emitSwitchPair (l : Fin 7 ↪ K) : Program K Unit :=
  bind (equalWord (l 0) (l 1) (l 2) (l 3)) fun same =>
    if same then pure () else bind (frameReverseCopy ((switchFrameIndices false).trans l))
      (fun _ => frameReverseCopy ((switchFrameIndices true).trans l))

/-- The exact distinct-pair fragment is produced by a bounded actual run, preserving both
read-only counters and restoring every work register. -/
theorem emitSwitchPair_run (l : Fin 7 ↪ K) (S : Store K) (i j : ℕ)
    (h₀ : S (l 0) = cnt true (i + 1)) (h₁ : S (l 1) = cnt true (j + 1))
    (he : ∀ x : Fin 7, 2 ≤ x.val → x.val < 6 → S (l x) = []) :
    Works (emitSwitchPair l) (6 * i + 3 * j + 18) S
      (some ((), update S (l 6) ((switchFragment i j).reverse ++ S (l 6)))) := by
  let p := (switchFrameIndices false).trans l
  let q := (switchFrameIndices true).trans l
  let w := (delimit (cnt true (i + 1))).reverse
  let v := (delimit (cnt true (j + 1))).reverse
  let T := update S (l 6) (w ++ S (l 6))
  have ne {a b : Fin 7} (h : a ≠ b) : l a ≠ l b := fun e => h (l.injective e)
  have hd : Distinct4 (l 0) (l 1) (l 2) (l 3) :=
    ⟨ne (by decide), ne (by decide), ne (by decide), ne (by decide), ne (by decide), ne (by decide)⟩
  have hCompare := equalWord_run _ _ _ _ hd S (he 2 (by decide) (by decide))
    (he 3 (by decide) (by decide))
  have hL : (S (l 0)).length = i + 1 := by simp [h₀, cnt]
  rw [hL] at hCompare
  let finish (same : Bool) : Program K Unit := if same then pure () else
    bind (frameReverseCopy p) (fun _ => frameReverseCopy q)
  by_cases h : i = j
  · have heq : S (l 0) = S (l 1) := by rw [h₀, h₁, h]
    have hC : Works (equalWord (l 0) (l 1) (l 2) (l 3)) (3 * (i + 1) + 3)
        S (some (true, S)) := by simpa [heq] using hCompare
    have hF : Works (finish true) 1 S (some ((), S)) := pure_run () S
    have hOut : update S (l 6) ((switchFragment i j).reverse ++ S (l 6)) = S := by
      simp [switchFragment, h, update_eq_self]
    rw [hOut]
    exact (bind_some (q := finish) hC hF).mono (by omega)
  · have heq : S (l 0) ≠ S (l 1) := by
      intro heq
      have hl := congrArg List.length heq
      rw [h₀, h₁] at hl
      simp only [cnt, List.length_replicate] at hl
      exact h (by omega)
    have hC : Works (equalWord (l 0) (l 1) (l 2) (l 3)) (3 * (i + 1) + 3)
        S (some (false, S)) := by simpa [heq] using hCompare
    have hp := frameReverseCopy_run p S (he 4 (by decide) (by decide))
      (he 5 (by decide) (by decide))
    have hp₀ : S (p 0) = cnt true (i + 1) := h₀
    rw [hp₀] at hp
    have ht₀ : T (q 0) = cnt true (j + 1) := (update_of_ne (ne (by decide)) _ _).trans h₁
    have ht₂ : T (q 2) = [] :=
      (update_of_ne (ne (by decide)) _ _).trans (he 4 (by decide) (by decide))
    have ht₃ : T (q 3) = [] :=
      (update_of_ne (ne (by decide)) _ _).trans (he 5 (by decide) (by decide))
    have ht₁ : T (q 1) = w ++ S (l 6) := update_self _ _ _
    have hq := frameReverseCopy_run q T ht₂ ht₃
    rw [ht₀, ht₁] at hq
    have hStore : update T (q 1) (v ++ (w ++ S (l 6))) =
        update S (l 6) ((switchFragment i j).reverse ++ S (l 6)) := by
      change update T (l 6) (v ++ (w ++ S (l 6))) = _
      simp only [T, update_idem, switchFragment, ite_eq_right h, switchPairWord, v, w,
        List.reverse_append, List.append_assoc]
    change Works (frameReverseCopy q) _ T (some ((), update T (q 1) (v ++ (w ++ S (l 6))))) at hq
    rw [hStore] at hq
    have hF := bind_some (q := fun _ => frameReverseCopy q) hp hq
    have hRun := bind_some (q := finish) hC hF
    refine hRun.mono ?_
    simp only [cnt, List.length_replicate]
    omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
