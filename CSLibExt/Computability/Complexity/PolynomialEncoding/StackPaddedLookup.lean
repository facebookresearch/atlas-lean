/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackZeroPadding
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackPeekIndexed
import CSLibExt.Computability.CookLevin

/-!
# Default-aware bounded lookups for the raw tree audit

After successful validation of a table's framing, append enough canonical
zero frames to cover all relevant indices. The lookup consumes neither the
table nor the physical index. It returns the raw field, including any
noncanonical representation, with the exact decoded default-zero value.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function Computability MetaMathlibExt.BitstringEncoding StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

private theorem indexedFrame_payload_le {n : ℕ} {raw payload rest : List Bool}
    (h : indexedFrame n raw = some (payload, rest)) : payload.length ≤ raw.length := by
  induction n generalizing raw with
  | zero =>
    change undelimit raw = some (payload, rest) at h
    rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h, List.length_append, length_delimit]
    omega
  | succ n ih =>
    cases hs : undelimit raw with
    | none => simp only [indexedFrame, hs, Option.bind, reduceCtorEq] at h
    | some pr =>
      obtain ⟨p, r⟩ := pr
      have h₀ : indexedFrame n r = some (payload, rest) := by
        simpa only [indexedFrame, hs, Option.bind] using h
      have hr : r.length ≤ raw.length := by
        rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hs, List.length_append]
        omega
      exact (ih h₀).trans hr

/-- **The actual lookup returns the raw payload for the original `getD` value.** The returned
payload fits within the table's bit length. A short original table contributes default zeros.

Source: derived here. -/
theorem peekPaddedNatTable_run (k : Fin 6 ↪ K) (S : Store K)
    (raw : List Bool) (table : List ℕ) (pad : ℕ)
    (hraw : bitDecode (α := List ℕ) raw = some table)
    (h0 : S (k 0) = raw ++ List.replicate pad false) (hi : (S (k 1)).length < pad)
    (h2 : S (k 2) = []) (h3 : S (k 3) = []) (h4 : S (k 4) = []) (h5 : S (k 5) = []) :
    ∃ payload : List Bool,
      decodeNat payload = table.getD (S (k 1)).length 0 ∧ payload.length ≤ (S (k 0)).length ∧
      Works (peekIndexedFrame k)
        (3 * (S (k 0)).length + 2 * (S (k 1)).length + 5 +
          ((S (k 1)).length + 1) * (2 * (S (k 0)).length + 7)) S
        (some ((), update S (k 2) payload)) := by
  have hp := paddedNat_getD raw table hraw hi
  rw [← h0] at hp
  obtain ⟨⟨payload, rest⟩, hget, hdecode⟩ := Option.map_eq_some_iff.mp hp
  have hlen := indexedFrame_payload_le hget
  refine ⟨payload, hdecode, hlen, ?_⟩
  simpa only [hget, Option.map_some] using peekIndexedFrame_run k S h2 h3 h4 h5

/-- **An unpadded lookup returns the exact raw payload of an existing list entry.** It
preserves the table, physical index and scratch, and does not canonicalize the payload.

Source: derived here. -/
theorem peekNatTable_run (k : Fin 6 ↪ K) (S : Store K) (table : List ℕ) (value : ℕ)
    (hraw : bitDecode (α := List ℕ) (S (k 0)) = some table)
    (hi : table[(S (k 1)).length]? = some value)
    (h2 : S (k 2) = []) (h3 : S (k 3) = []) (h4 : S (k 4) = []) (h5 : S (k 5) = []) :
    ∃ payload : List Bool, decodeNat payload = value ∧ payload.length ≤ (S (k 0)).length ∧
      Works (peekIndexedFrame k)
        (3 * (S (k 0)).length + 2 * (S (k 1)).length + 5 +
          ((S (k 1)).length + 1) * (2 * (S (k 0)).length + 7)) S
        (some ((), update S (k 2) payload)) := by
  have hp := indexedFrame_decodeNat_getElem? (S (k 0)) table hraw (S (k 1)).length
  rw [hi] at hp
  obtain ⟨⟨payload, rest⟩, hget, hdecode⟩ := Option.map_eq_some_iff.mp hp
  refine ⟨payload, hdecode, indexedFrame_payload_le hget, ?_⟩
  simpa only [hget, Option.map_some] using peekIndexedFrame_run k S h2 h3 h4 h5

end Cslib.Complexity.PolynomialEncoding.StackWords
