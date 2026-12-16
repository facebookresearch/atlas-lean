/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackAuditRoot
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackPaddedLookup
public import Mathlib.Data.Fin.VecNotation

/-!
# Read an original leaf row and check its target range on TM2

Read the raw payload at the existing row position. Check its decoded value
against the original target vertex count and normalize it for later graph
and label queries. The raw row table is not rewritten or padded.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- Table, physical position, raw field, and frame-reading scratch.
def leafIndexLookupSlots : Fin 6 ↪ Fin 10 := ⟨![0, 1, 2, 3, 4, 5], by decide⟩

-- Validate the looked-up field and put its canonical form in stack 9.
def leafIndexRangeSlots : Fin 8 ↪ Fin 10 := ⟨![2, 6, 3, 4, 5, 7, 8, 9], by decide⟩

/-- **Read and validate the target of one original row.** The table, source position and
target bound are preserved. On success stack 9 receives the canonical vertex word.

Source: derived here. -/
noncomputable def stackLeafRowIndex (k : Fin 10 ↪ K) : Program K Unit :=
  bind (peekIndexedFrame (leafIndexLookupSlots.trans k)) fun _ =>
    stackAuditRoot (leafIndexRangeSlots.trans k)

/-- **Actual bounded run on an existing original leaf row.** The encoded target is produced
exactly when its decoded natural is a vertex of the target graph.

Source: derived here. -/
theorem stackLeafRowIndex_run (k : Fin 10 ↪ K) (S : Store K) (rows : List ℕ) (u v n : ℕ)
    (h0 : bitDecode (α := List ℕ) (S (k 0)) = some rows) (h1 : (S (k 1)).length = u)
    (hrow : rows[u]? = some v) (h6 : S (k 6) = encodeNat n)
    (he : ∀ i : Fin 10, 2 ≤ i.val → i ≠ 6 → S (k i) = []) :
    let L := (S (k 0)).length
    let B := (S (k 6)).length
    Works (stackLeafRowIndex k)
      (3 * L + 2 * u + 5 + ((u + 1) * (2 * L + 7)) + (7 * L + 5 * B + 16)) S
      (if v < n then some ((), update S (k 9) (encodeNat v)) else none) := by
  let L := (S (k 0)).length
  let B := (S (k 6)).length
  let ka := leafIndexLookupSlots.trans k
  let kb := leafIndexRangeSlots.trans k
  let P := peekIndexedFrame ka
  let Q := stackAuditRoot kb
  have hi : rows[(S (ka 1)).length]? = some v := by
    change rows[(S (k 1)).length]? = some v
    rwa [h1]
  obtain ⟨p, hv, hLen, hPeek⟩ := peekNatTable_run ka S rows v h0 hi
    (he 2 (by decide) (by decide)) (he 3 (by decide) (by decide))
    (he 4 (by decide) (by decide)) (he 5 (by decide) (by decide))
  let T := update S (k 2) p
  change Works P (3 * L + 2 * (S (k 1)).length + 5 +
    (((S (k 1)).length + 1) * (2 * L + 7))) S (some ((), T)) at hPeek
  rw [h1] at hPeek
  have hte {i : Fin 10} (hi : i ≠ 2) : T (k i) = S (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hpos : ∀ i : Fin 8, 2 ≤ i.val →
      2 ≤ (leafIndexRangeSlots i).val ∧ leafIndexRangeSlots i ≠ 2 ∧
        leafIndexRangeSlots i ≠ 6 := by decide
  have hQ := stackAuditRoot_run kb T n ((hte (by decide)).trans h6) (fun i hi => by
    obtain ⟨hlo, hn, hn6⟩ := hpos i hi
    exact (hte hn).trans (he _ hlo hn6))
  have hT2 : T (k 2) = p := update_self _ _ _
  have hT6 : T (k 6) = S (k 6) := hte (by decide)
  have hEnd : setTwo T (k 2) (k 9) [] (encodeNat v) = update S (k 9) (encodeNat v) := by
    unfold T setTwo
    rw [update_idem, ← he 2 (by decide) (by decide), update_eq_self]
  change Works Q (7 * (T (k 2)).length + 5 * (T (k 6)).length + 16) T
    (if decodeNat (T (k 2)) < n then
      some ((), setTwo T (k 2) (k 9) [] (encodeNat (decodeNat (T (k 2))))) else none) at hQ
  rw [hT2, hT6, hv, hEnd] at hQ
  have hBudget : 7 * p.length + 5 * (S (k 6)).length + 16 ≤ 7 * L + 5 * B + 16 := by
    have hl : p.length ≤ L := hLen
    dsimp only [B]
    omega
  have hQ' := hQ.mono hBudget
  change Works (bind P (fun _ => Q)) _ S _
  by_cases h : v < n
  · rw [ite_eq_left h] at hQ' ⊢
    exact bind_some (q := fun _ : Unit => Q) hPeek hQ'
  · rw [ite_eq_right h] at hQ' ⊢
    exact bind_some (q := fun _ : Unit => Q) hPeek hQ'

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
