/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFieldScan
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds

/-!
# Validate a raw natural list without consuming it

The table's framing is checked by the existing physical list counter on a
copy. The count is not needed for validation and is cleared. Every numeric
payload is left as written, including noncanonical natural words.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt BitstringEncoding StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- Validate the copy at stack 1 using the two shared scratch stacks.
def countNatTableCopy (k : Fin 4 ↪ K) : Program K Unit :=
  countNatList (k 1) (k 2) (k 3) (k.injective.ne (by decide))
    (k.injective.ne (by decide)) (k.injective.ne (by decide))

/-- **Reject malformed framing and otherwise leave the complete raw natural table unchanged.**

Source: derived here. -/
noncomputable def checkNatTable (k : Fin 4 ↪ K) : Program K Unit :=
  bind (copy (k 0) (k 1) (k 2)) fun _ =>
    bind (countNatTableCopy k) fun _ => clear (k 3)

/-- **Actual linear-time framing validation; the result uses the stock list decoder.**

Source: derived here. -/
theorem checkNatTable_run (k : Fin 4 ↪ K) (S : Store K)
    (h1 : S (k 1) = []) (h2 : S (k 2) = []) (h3 : S (k 3) = []) :
    Works (checkNatTable k) (7 * (S (k 0)).length + 5) S
      ((bitDecode (α := List ℕ) (S (k 0))).map fun _ => ((), S)) := by
  let P := copy (k 0) (k 1) (k 2)
  let Q := countNatTableCopy k
  let R := clear (k 3)
  let L := (S (k 0)).length
  let T := update S (k 1) (S (k 0))
  have hT1 : T (k 1) = S (k 0) := update_self _ _ _
  have hT2 : T (k 2) = [] :=
    (update_of_ne (k.injective.ne (by decide : (2 : Fin 4) ≠ 1)) _ _).trans h2
  have hT3 : T (k 3) = [] :=
    (update_of_ne (k.injective.ne (by decide : (3 : Fin 4) ≠ 1)) _ _).trans h3
  have hP : Works P (2 * L + 2) S (some ((), T)) := by
    have h := copy_run (k 0) (k 1) (k 2) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) (k.injective.ne (by decide)) S h2
    simpa only [h1, List.append_nil] using h
  have hQ := countNatList_run (k 1) (k 2) (k 3) (k.injective.ne (by decide))
    (k.injective.ne (by decide)) (k.injective.ne (by decide)) T hT2 hT3
  rw [hT1] at hQ
  change Works Q (4 * L + 2) T
    ((bitDecode (α := List ℕ) (S (k 0))).map fun as =>
      ((), setTwo T (k 1) (k 3) [] (List.replicate as.length true))) at hQ
  change Works (bind P (fun _ => bind Q (fun _ => R))) (7 * L + 5) S _
  cases hd : bitDecode (α := List ℕ) (S (k 0)) with
  | none =>
    have hq : Works Q (4 * L + 2) T none := by simpa only [hd, Option.map_none] using hQ
    have h := bind_some (q := fun _ : Unit => bind Q fun _ => R) hP
      (bind_none (q := fun _ : Unit => R) hq)
    exact h.mono (by omega)
  | some as =>
    let U := setTwo T (k 1) (k 3) [] (List.replicate as.length true)
    have hq : Works Q (4 * L + 2) T (some ((), U)) := by
      simpa only [hd, Option.map_some] using hQ
    have hU : U (k 3) = List.replicate as.length true := update_self _ _ _
    have hEnd : update U (k 3) [] = S := by
      have hk1 : update T (k 1) [] = S := by
        unfold T
        rw [update_idem, ← h1, update_eq_self]
      unfold U setTwo
      rw [update_idem, hk1, ← h3, update_eq_self]
    have hR := clear_run (k 3) U
    rw [hU, List.length_replicate, hEnd] at hR
    have hlen : as.length ≤ L := decoded_list_length_le hd
    have h := bind_some (q := fun _ : Unit => bind Q fun _ => R) hP
      (bind_some (q := fun _ : Unit => R) hq hR)
    exact h.mono (by omega)

end Cslib.Complexity.PolynomialEncoding.StackWords
