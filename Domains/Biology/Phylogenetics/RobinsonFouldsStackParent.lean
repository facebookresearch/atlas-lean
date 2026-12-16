/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsRawAudit
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackPreservedNatOrder
import Mathlib.Tactic.SplitIfs

/-!
# Resolve a raw RF parent field without unbounded iteration

The audit reads an invalid parent as the supplied root. The machine compares
raw numeric values before converting the parent to a physical index. It
normalizes an in-range payload and copies the root in the other case.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial
open Cslib.Complexity.FramedCNF

variable {K : Type} [DecidableEq K]

/-- **The bounded comparison uses the candidate and the vertex count.** Scratch starts at 4.

Source: derived here. -/
def resolveParentOrderStacks (k : Fin 9 ↪ K) : Fin 7 ↪ K where
  toFun i := k ⟨if i.val < 2 then i.val else i.val + 2, by split <;> omega⟩
  inj' := by
    intro i j he
    have h := congrArg (fun p : Fin 9 => p.val) (k.injective he)
    change (if i.val < 2 then i.val else i.val + 2) =
      (if j.val < 2 then j.val else j.val + 2) at h
    apply Fin.ext
    split_ifs at h <;> omega

/-- **Normalize an in-range parent or use the root.** Stacks 0, 1 and 2 are the raw candidate,
canonical vertex count and canonical root. Stack 3 receives the result, and 4–8 are scratch.

Source: derived here. -/
noncomputable def resolveParentWord (k : Fin 9 ↪ K) : Program K Unit :=
  bind (preservedNatOrder (resolveParentOrderStacks k)) fun ord =>
    if ord = .lt then
      normalizeWord (k 0) (k 3) (k 4) (k.injective.ne (by decide))
        (k.injective.ne (by decide)) (k.injective.ne (by decide))
    else bind (clear (k 0)) fun _ => copy (k 2) (k 3) (k 4)

/-- **An actual linear-time run implementing the original parent fallback.** The candidate is
consumed; the other inputs and unrelated stacks are preserved, and scratch finishes empty.

Source: derived here. -/
theorem resolveParentWord_run (k : Fin 9 ↪ K) (S : Store K) {n : ℕ} (root : Fin n)
    (h1 : S (k 1) = encodeNat n) (h2 : S (k 2) = encodeNat root.val)
    (he : ∀ i : Fin 9, 3 ≤ i.val → S (k i) = []) :
    Works (resolveParentWord k)
      (7 * (S (k 0)).length + 5 * (S (k 1)).length + 2 * (S (k 2)).length + 16) S
      (some ((), setTwo S (k 0) (k 3) []
        (encodeNat (if decodeNat (S (k 0)) < n then decodeNat (S (k 0)) else root.val)))) := by
  let a := k 0
  let b := k 1
  let r := k 2
  let dst := k 3
  let s := k 4
  let x := decodeNat (S a)
  let B := 7 * (S a).length + 5 * (S b).length + 2 * (S r).length + 16
  let A := preservedNatOrder (resolveParentOrderStacks k)
  let P := normalizeWord a dst s (k.injective.ne (by decide))
    (k.injective.ne (by decide)) (k.injective.ne (by decide))
  let Q := bind (clear a) fun _ => copy r dst s
  let C (ord : Ordering) := if ord = .lt then P else Q
  have hA : Works A (5 * ((S a).length + (S b).length) + 13) S (some (compare x n, S)) := by
    have h := preservedNatOrder_run (resolveParentOrderStacks k) S
      (he 4 (by decide)) (he 5 (by decide)) (he 6 (by decide))
      (he 7 (by decide)) (he 8 (by decide))
    change Works A (5 * ((S a).length + (S b).length) + 13) S
      (some (compare x (decodeNat (S b)), S)) at h
    simpa only [show S b = encodeNat n from h1, decode_encodeNat] using h
  have hdst : S dst = [] := he 3 (by decide)
  have hs : S s = [] := he 4 (by decide)
  change Works (bind A C) B S _
  by_cases h : x < n
  · have hc : compare x n = .lt := Nat.compare_eq_lt.mpr h
    have hP := normalizeWord_run a dst s (k.injective.ne (by decide)) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) S hs
    have hP' : Works (C (compare x n)) (2 * (S a).length + 3) S
        (some ((), setTwo S a dst [] (encodeNat x))) := by
      simpa only [C, hc, ite_true, hdst, List.append_nil, normalizeNat_eq_encode_decode] using hP
    have hRun := bind_some (q := C) hA hP'
    have htime : 5 * ((S a).length + (S b).length) + 13 + (2 * (S a).length + 3) ≤ B := by
      dsimp only [B]; omega
    simpa only [show decodeNat (S (k 0)) < n from h, ite_true] using hRun.mono htime
  · have hc : compare x n ≠ .lt := fun heq => h (Nat.compare_eq_lt.mp heq)
    let T := update S a []
    have ha {i : Fin 9} (hi : i ≠ 0) : T (k i) = S (k i) :=
      update_of_ne (k.injective.ne hi) _ _
    have hTr : T r = S r := ha (by decide)
    have hTs : T s = [] := (ha (by decide)).trans hs
    have hTd : T dst = [] := (ha (by decide)).trans hdst
    have hcP := copy_run r dst s (k.injective.ne (by decide)) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) T hTs
    have hcP' : Works (copy r dst s) (2 * (S r).length + 2) T
        (some ((), setTwo S a dst [] (encodeNat root.val))) := by
      simpa only [hTr, hTd, List.append_nil, show S r = encodeNat root.val from h2, T, setTwo]
        using hcP
    have hQ : Works (C (compare x n)) ((S a).length + 1 + (2 * (S r).length + 2)) S
        (some ((), setTwo S a dst [] (encodeNat root.val))) := by
      simpa only [C, ite_eq_right hc] using
        bind_some (q := fun _ : Unit => copy r dst s) (clear_run a S) hcP'
    have hRun := bind_some (q := C) hA hQ
    have htime : 5 * ((S a).length + (S b).length) + 13 +
        ((S a).length + 1 + (2 * (S r).length + 2)) ≤ B := by dsimp only [B]; omega
    simpa only [ite_eq_right (show ¬decodeNat (S (k 0)) < n from h)] using hRun.mono htime

/-- **The resolved value agrees with the raw audit's original default rule.**

Source: derived here. -/
theorem resolvedParent_eq_audParent {n : ℕ} (root v : Fin n) (parents : List ℕ) :
    (if parents.getD v.val 0 < n then parents.getD v.val 0 else root.val) =
      (audParent root parents v).val := by
  unfold audParent
  by_cases h : parents.getD v.val 0 < n
  · rw [ite_eq_left h, dite_eq_left h]
  · rw [ite_eq_right h, dite_eq_right h]

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
