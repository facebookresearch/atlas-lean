/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackLookup
import CSLibExt.Computability.Complexity.PolynomialEncoding.StackDedupStepRun

/-!
# Looking up an index without consuming the table

Copy the canonical frame list, run the first-match search, and clear the remaining scratch.
The whole original table and its query remain available. The retained unary ordinal is bounded
by the number of table entries, irrespective of the query's numeric interpretation.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- The first eight registers are the local lookup layout. -/
def copiedLookupLayout (l : Fin 10 ↪ K) : Fin 8 ↪ K :=
  (Fin.castLEEmb (by decide : 8 ≤ 10)).trans l

/-- Read the table at slot 8 and query at slot 1, returning the unary ordinal at slot 6. -/
noncomputable def lookupCopiedIndex (l : Fin 10 ↪ K) : Program K Unit :=
  bind (copy (l 8) (l 0) (l 9)) fun _ =>
    bind (lookupProgram (copiedLookupLayout l)) fun _ =>
      bind (clear (l 0)) (fun _ => clear (l 7))

/-- The input table and query are preserved exactly. This same bounded run returns the table
length in the miss case, so the polynomial contract does not rely on finding a match. -/
theorem lookupCopiedIndex_run (l : Fin 10 ↪ K) (S : Store K) (rows : List (List Bool))
    (q : List Bool) (N : ℕ) (hTable : S (l 8) = rows.flatMap delimit)
    (hN : (S (l 8)).length ≤ N) (hq : S (l 1) = q)
    (he : ∀ i : Fin 10, i ≠ 1 → i ≠ 8 → S (l i) = []) :
    Works (lookupCopiedIndex l) ((N + 1) * (5 * N + 12) + 3 * N + 5) S
      (some ((), update S (l 6) (cnt true (rows.idxOf q)))) := by
  let p := copiedLookupLayout l
  let T := update S (l 0) (S (l 8))
  have ne {i j : Fin 10} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hCopy := copy_run (l 8) (l 0) (l 9) (ne (by decide)) (ne (by decide))
    (ne (by decide)) S (he 9 (by decide) (by decide))
  rw [he 0 (by decide) (by decide), List.append_nil] at hCopy
  have ht₀ : T (p 0) = rows.flatMap delimit := (update_self _ _ _).trans hTable
  have htN : (T (p 0)).length ≤ N := by rw [ht₀, ← hTable]; exact hN
  have ht₁ : T (p 1) = q := (update_of_ne (ne (by decide)) _ _).trans hq
  have hOther (i : Fin 10) (hi : i ≠ 0) : T (l i) = S (l i) := update_of_ne (ne hi) _ _
  have hs (i : Fin 10) (h0 : i ≠ 0) (h1 : i ≠ 1) (h8 : i ≠ 8) : T (l i) = [] :=
    (hOther i h0).trans (he i h1 h8)
  have hR : LookupReady p T rows q 0 :=
    ⟨ht₀, ht₁, hs 2 (by decide) (by decide) (by decide), hs 3 (by decide) (by decide) (by decide),
      hs 4 (by decide) (by decide) (by decide), hs 5 (by decide) (by decide) (by decide),
      hs 6 (by decide) (by decide) (by decide), hs 7 (by decide) (by decide) (by decide)⟩
  obtain ⟨U, hr, hu₆, hu₇, huLen, huFrame⟩ := lookupProgram_framed_run p T rows q 0 N hR htN
  let V := update U (l 0) []
  have hCl₀ := clear_run (l 0) U
  have hCl₇ := clear_run (l 7) V
  have hV7 : V (l 7) = (if q ∈ rows then [true] else []) :=
    (update_of_ne (ne (by decide)) _ _).trans hu₇
  have hVLen : (V (l 7)).length ≤ 1 := by
    rw [hV7]
    split <;> simp
  have huLen' : (U (l 0)).length ≤ N := huLen.trans htN
  have hOut : update V (l 7) [] = update S (l 6) (cnt true (rows.idxOf q)) := by
    funext k
    by_cases h0 : k = l 0
    · subst k
      simp [V, he 0 (by decide) (by decide)]
    by_cases h7 : k = l 7
    · subst k
      simp [he 7 (by decide) (by decide)]
    by_cases h6 : k = l 6
    · subst k
      change U (l 6) = cnt true (0 + rows.idxOf q) at hu₆
      rw [Nat.zero_add] at hu₆
      simp [V, hu₆]
    have hh : U k = T k := huFrame k h0 h6 h7
    simp only [V, update_of_ne h0, update_of_ne h6, update_of_ne h7, hh, T]
  rw [hOut] at hCl₇
  have hClean := bind_some (q := fun _ => clear (l 7)) hCl₀ hCl₇
  have hMiddle := bind_some (q := fun _ => bind (clear (l 0)) (fun _ => clear (l 7))) hr hClean
  have h := bind_some (q := fun _ => bind (lookupProgram p) fun _ =>
    bind (clear (l 0)) (fun _ => clear (l 7))) hCopy hMiddle
  refine h.mono ?_
  have hRows : rows.length ≤ N := by
    rw [hTable] at hN
    exact (frameCount_le rows).trans hN
  have hh := Nat.mul_le_mul_right (5 * N + 12) (Nat.add_le_add_right hRows 1)
  omega

end Cslib.Complexity.PolynomialEncoding.StackWords
