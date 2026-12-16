/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackBoundedIndex
import Mathlib.Tactic.SplitIfs

/-!
# Reuse a physical fuel word for bounded index conversion

Run the bounded conversion on a copy of the caller's fuel word. Clear the
remaining copy and the binary counter before returning the unary index.
The binary target and the original fuel are preserved.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function Computability StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Route the target, binary scratch, copied fuel and output into the bounded conversion.**

Source: derived here. -/
def indexCopyStacks (k : Fin 7 ↪ K) : Fin 6 ↪ K where
  toFun i := k ⟨if i.val = 0 then 0 else if i.val = 3 then 1 else i.val + 1 +
    (if i.val < 3 then 1 else 0), by split_ifs <;> omega⟩
  inj' := by
    intro a b h
    have hm := congrArg (fun i : Fin 7 => i.val) (k.injective h)
    change (if a.val = 0 then 0 else if a.val = 3 then 1 else a.val + 1 +
      (if a.val < 3 then 1 else 0)) =
      (if b.val = 0 then 0 else if b.val = 3 then 1 else b.val + 1 +
        (if b.val < 3 then 1 else 0)) at hm
    exact Fin.ext (by split_ifs at hm <;> omega)

/-- **Convert a canonical index while preserving its word and its bounding fuel.** The target
is on stack 0, the result is prepended to stack 1, and stack 2 holds reusable fuel.

Source: derived here. -/
noncomputable def indexedUnaryCopy (k : Fin 7 ↪ K) : Program K Unit :=
  bind (copy (k 2) (k 4) (k 6)) fun _ =>
    bind (boundedUnaryIndex (indexCopyStacks k)) fun _ =>
      bind (clear (k 4)) fun _ => clear (k 3)

/-- **Actual polynomial bound for reusable bounded index conversion.** Success returns exactly
the requested unary length and clears temporary storage. A target beyond the physical bound
rejects, even if its binary value is very large.

Source: derived here. -/
theorem indexedUnaryCopy_run (k : Fin 7 ↪ K) (S : Store K) (i : ℕ)
    (h0 : S (k 0) = encodeNat i) (h3 : S (k 3) = []) (h4 : S (k 4) = [])
    (h5 : S (k 5) = []) (h6 : S (k 6) = []) :
    let L := (S (k 2)).length
    let N := (S (k 0)).length
    Works (indexedUnaryCopy k) ((L + 1) * (3 * N + 2 * L + 8) + 3 * L + N + 4) S
      (if i ≤ L then some ((), update S (k 1) (List.replicate i true ++ S (k 1))) else none) := by
  let a := k 0
  let d := k 1
  let f := k 2
  let b := k 3
  let c := k 4
  let t := k 6
  let L := (S f).length
  let N := (S a).length
  let B := (L + 1) * (3 * N + 2 * L + 8)
  let P := copy f c t
  let Q := boundedUnaryIndex (indexCopyStacks k)
  let U := update S c (S f)
  let V := update (setTwo U c b ((S f).drop i) (encodeNat i)) d
    (List.replicate i true ++ S d)
  let W := update V c []
  let R := update S d (List.replicate i true ++ S d)
  have hu {j : Fin 7} (hj : j ≠ 4) : U (k j) = S (k j) :=
    update_of_ne (k.injective.ne hj) _ _
  have hUc : U c = S f := update_self _ _ _
  have hUd : U d = S d := hu (by decide)
  have hUa : U a = S a := hu (by decide)
  have hP : Works P (2 * L + 2) S (some ((), U)) := by
    have hr := copy_run f c t (k.injective.ne (by decide)) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) S h6
    simpa only [show S c = [] from h4, List.append_nil] using hr
  have hQ := boundedUnaryIndex_run (indexCopyStacks k) U i (hUa.trans h0)
    ((hu (by decide)).trans h3) ((hu (by decide)).trans h5) ((hu (by decide)).trans h6)
  change Works Q (((U c).length + 1) * (3 * (U a).length + 2 * (U c).length + 8)) U
    (if i ≤ (U c).length then
      some ((), update (setTwo U c b ((U c).drop i) (encodeNat i)) d
        (List.replicate i true ++ U d)) else none) at hQ
  rw [hUc, hUd, hUa] at hQ
  by_cases hi : i ≤ L
  · have hQ' : Works Q B U (some ((), V)) := by
      simpa only [show i ≤ (S f).length from hi, ite_true] using hQ
    have hdC : c ≠ d := k.injective.ne (by decide)
    have hcB : c ≠ b := k.injective.ne (by decide)
    have hdB : b ≠ d := k.injective.ne (by decide)
    have hVc : V c = (S f).drop i := by
      simp only [V, setTwo, update_of_ne hdC, update_of_ne hcB, update_self]
    have hWb : W b = encodeNat i := by
      simp only [W, V, setTwo, update_of_ne hdB, update_of_ne hcB.symm, update_self]
    have hf : update W b [] = R := by
      funext j
      by_cases jd : j = d
      · subst j
        simp only [R, W, V, update_of_ne hdC.symm, update_of_ne hdB.symm, update_self]
      by_cases jc : j = c
      · subst j
        simp only [R, W, update_of_ne jd, update_of_ne hcB, update_self, show S c = [] from h4]
      by_cases jb : j = b
      · subst j
        simp only [R, update_self, update_of_ne jd, show S b = [] from h3]
      simp only [R, W, V, U, setTwo, update_of_ne jd, update_of_ne jc, update_of_ne jb]
    have hclear := clear_run c V
    have hdone := clear_run b W
    rw [hVc] at hclear
    rw [hWb, hf] at hdone
    have h := bind_some (q := fun _ : Unit => bind Q fun _ => bind (clear c) fun _ => clear b) hP
      (bind_some (q := fun _ : Unit => bind (clear c) fun _ => clear b) hQ'
        (bind_some (q := fun _ : Unit => clear b) hclear hdone))
    have hlen : ((S f).drop i).length ≤ L := by rw [List.length_drop]; exact Nat.sub_le _ _
    have hkey : (encodeNat i).length = N := congrArg List.length h0.symm
    have hbudget : 2 * L + 2 + (B + ((((S f).drop i).length + 1) +
        ((encodeNat i).length + 1))) ≤ B + 3 * L + N + 4 := by omega
    change Works (bind P (fun _ => bind Q (fun _ => bind (clear c) (fun _ => clear b))))
      (B + 3 * L + N + 4) S _
    simpa only [show i ≤ (S (k 2)).length from hi, ite_true] using h.mono hbudget
  · have hQ' : Works Q B U none := by
      simpa only [ite_eq_right (show ¬i ≤ (S f).length from hi)] using hQ
    have h := bind_some (q := fun _ : Unit => bind Q fun _ => bind (clear c) fun _ => clear b) hP
      (bind_none (q := fun _ : Unit => bind (clear c) fun _ => clear b) hQ')
    have hbudget : 2 * L + 2 + B ≤ B + 3 * L + N + 4 := by omega
    change Works (bind P (fun _ => bind Q (fun _ => bind (clear c) (fun _ => clear b))))
      (B + 3 * L + N + 4) S _
    simpa only [ite_eq_right (show ¬i ≤ (S (k 2)).length from hi)] using h.mono hbudget

end Cslib.Complexity.PolynomialEncoding.StackWords
