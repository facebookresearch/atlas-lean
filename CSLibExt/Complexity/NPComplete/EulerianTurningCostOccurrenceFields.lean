/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostVariableRecord
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostNameFrames
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackSuffixCountRun
import CSLibExt.Computability.Complexity.PolynomialEncoding.StackDedupStepRun

/-!
# Reading the metadata for one input occurrence

Read a literal and preserve its unbounded raw binary name as a word. Locate its ring by compact
ordinal, then count its matches in the separately accumulated earlier-name table. This supplies
its junction count, numeric vertex base, and local rank, for the terminal-slot calculation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The raw literal is stored at 0, its name at 1, and its decoder scratch at 8. -/
def rawOccurrenceIndices : Fin 3 ↪ Fin 17 where
  toFun i := match i.val with
    | 0 => 0
    | 1 => 1
    | _ => 8
  inj' := by decide

/-- Position the ring lookup's tables in slots 1–3 and return fields 5 and 6. -/
def occurrenceRingIndices : Fin 13 ↪ Fin 17 where
  toFun i := match i.val with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 9
    | 4 => 5
    | 5 => 6
    | _ => ⟨i.val + 4, by have := i.isLt; omega⟩
  inj' := by decide

/-- Count in a copy of the encountered-name table at 4, keeping its count at 7. -/
def occurrenceRankIndices : Fin 11 ↪ Fin 17 where
  toFun i := match i.val with
    | 0 => 4
    | 1 => 1
    | 2 => 0
    | 3 => 8
    | 7 => 7
    | _ => ⟨i.val + 6, by have := i.isLt; omega⟩
  inj' := by decide

/-- Count the earlier occurrences of the selected name, leaving their word table intact. -/
noncomputable def occurrenceRankProgram (l : Fin 17 ↪ K) : Program K Unit :=
  let p := occurrenceRankIndices.trans l
  bind (copy (p 0) (p 4) (p 10)) (fun _ => countFramedMatches (suffixCountLayout p))

/-- Read a canonical literal and obtain its metadata from the three read-only tables. -/
noncomputable def occurrenceFields (l : Fin 17 ↪ K) : Program K Bool :=
  bind (readRawLiteral (rawOccurrenceIndices.trans l)) fun sign =>
    bind (lookupVariableRecord (occurrenceRingIndices.trans l)) fun _ =>
      bind (occurrenceRankProgram l) (fun _ => pure sign)

/-- The precise store following the literal and metadata scans. -/
def occurrenceFieldsStore (l : Fin 17 ↪ K) (S : Store K) (a size base rank : ℕ) : Store K :=
  update (setTwo (setTwo S (l 0) (l 1) [] (encodeNat a)) (l 5) (l 6)
    (cnt true size) (cnt true base)) (l 7) (cnt true rank)

/-- The local machine returns both the polarity and its exact ring metadata. Its step count is
polynomial in the framed inputs, despite the numerical value of the raw name being unbounded. -/
theorem occurrenceFields_run (l : Fin 17 ↪ K) (S : Store K) (a : ℕ) (sign : Bool)
    (keys before : List (List Bool)) (sizes : List ℕ) (N M : ℕ)
    (hk : encodeNat a ∈ keys) (hSize : sizes.length = keys.length)
    (h₀ : S (l 0) = bitEncode (a, sign)) (h₁ : S (l 1) = [])
    (h₂ : S (l 2) = keys.flatMap delimit) (h₃ : S (l 3) = ringCountsWord sizes)
    (h₄ : S (l 4) = before.flatMap delimit)
    (hn₀ : (S (l 0)).length ≤ N) (hn₂ : (S (l 2)).length ≤ N)
    (hn₃ : (S (l 3)).length ≤ M) (hn₄ : (S (l 4)).length ≤ N)
    (he : ∀ i : Fin 17, 5 ≤ i.val → S (l i) = []) :
    Works (occurrenceFields l)
      (variableRecordBound N M + (N + 1) * (5 * N + 12) + 3 * N + 7) S
      (some (sign, occurrenceFieldsStore l S a
        (sizes.get ⟨keys.idxOf (encodeNat a), hSize.symm ▸ List.idxOf_lt_length_of_mem hk⟩)
        (3 * (sizes.take (keys.idxOf (encodeNat a))).sum)
        (numWordMatches (encodeNat a) before))) := by
  let w := encodeNat a
  let p := rawOccurrenceIndices.trans l
  let r := occurrenceRingIndices.trans l
  let q := occurrenceRankIndices.trans l
  let k := keys.idxOf w
  let m := sizes.get ⟨k, hSize.symm ▸ List.idxOf_lt_length_of_mem hk⟩
  let b := 3 * (sizes.take k).sum
  let T := setTwo S (l 0) (l 1) [] w
  let U := setTwo T (l 5) (l 6) (cnt true m) (cnt true b)
  let V := occurrenceFieldsStore l S a m b (numWordMatches w before)
  have ne {i j : Fin 17} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hLit := readRawLiteral_run p S a sign h₀ h₁ (he 8 (by decide))
  have ht₁ : T (l 1) = w := update_self _ _ _
  have htOther (j : Fin 17) (h0 : j ≠ 0) (h1 : j ≠ 1) : T (l j) = S (l j) := by
    simp only [T, setTwo, update_of_ne (ne h0), update_of_ne (ne h1)]
  have ht₂ : T (r 1) = keys.flatMap delimit :=
    (htOther 2 (by decide) (by decide)).trans h₂
  have ht₃ : T (r 2) = ringCountsWord sizes :=
    (htOther 3 (by decide) (by decide)).trans h₃
  have ht₂N : (T (r 1)).length ≤ N := by rw [ht₂, ← h₂]; exact hn₂
  have ht₃M : (T (r 2)).length ≤ M := by rw [ht₃, ← h₃]; exact hn₃
  have htWork (j : Fin 13) (hj : 3 ≤ j.val) : T (r j) = [] := by
    have hx : ∀ j : Fin 13, 3 ≤ j.val → 5 ≤ (occurrenceRingIndices j).val := by decide
    have hz := hx j hj
    exact (htOther _ (by intro h; have hh := congrArg Fin.val h; omega)
      (by intro h; have hh := congrArg Fin.val h; omega)).trans (he _ hz)
  have hRecord := lookupVariableRecord_run r T keys sizes w N M hk hSize ht₁ ht₂ ht₃ ht₂N ht₃M
    htWork
  have huOther (j : Fin 17) (h5 : j ≠ 5) (h6 : j ≠ 6) : U (l j) = T (l j) := by
    simp only [U, setTwo, update_of_ne (ne h5), update_of_ne (ne h6)]
  have hu₄ : U (q 0) = before.flatMap delimit :=
    (huOther 4 (by decide) (by decide)).trans ((htOther 4 (by decide) (by decide)).trans h₄)
  have huLen : (U (q 0)).length ≤ N := by rw [hu₄, ← h₄]; exact hn₄
  have hu₁ : U (q 1) = w := (huOther 1 (by decide) (by decide)).trans ht₁
  have huWork (j : Fin 11) (hj : 4 ≤ j.val) : U (q j) = [] := by
    have hx : ∀ j : Fin 11, 4 ≤ j.val → 7 ≤ (occurrenceRankIndices j).val := by decide
    have hz := hx j hj
    have nz (i : Fin 17) (hi : i.val < 7) : occurrenceRankIndices j ≠ i := by
      intro h
      have hh := congrArg Fin.val h
      omega
    exact (huOther _ (nz 5 (by decide)) (nz 6 (by decide))).trans
      ((htOther _ (nz 0 (by decide)) (nz 1 (by decide))).trans (he _ (by omega)))
  have hCount := dedupSuffixCount_run q U before w N hu₄ huLen hu₁ huWork
  have hLast := bind_some (q := fun _ => pure sign) hCount (pure_run sign V)
  have hMid := bind_some (q := fun _ => bind (occurrenceRankProgram l) (fun _ => pure sign))
    hRecord hLast
  have h := bind_some (q := fun s => bind (lookupVariableRecord r) fun _ =>
    bind (occurrenceRankProgram l) (fun _ => pure s)) hLit hMid
  refine h.mono ?_
  have hRows : before.length ≤ N := (frameCount_le before).trans (h₄ ▸ hn₄)
  have hScan := Nat.mul_le_mul_right (5 * N + 12) (Nat.add_le_add_right hRows 1)
  change (S (l 0)).length + 4 + (variableRecordBound N M +
    (2 * N + 2 + (before.length + 1) * (5 * N + 12) + 1)) ≤ _
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
