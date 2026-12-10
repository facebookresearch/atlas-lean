/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.PrefixFreePRFEncoding

/-!
# A prefix-free PRF composed with a prefix-free encoding (tests)

Concrete instances of `prfSecure_prefixFreeEncoding`: a one-bit encoding with
equal-length codewords and a three-message prefix code with codewords of varying
lengths, each proved to be a bounded prefix-free encoding and used to derive the
security of the composed PRF from the security of the underlying block PRF.
-/

namespace CSLibExtTest.ComputerScience.PrefixFreePRFEncoding

open Cslib.Crypto.PrefixFreePRFEncoding
open Cslib.Crypto.PRF (PRFSecure)
open Cslib.Crypto.Framework (OracleComp)
open Cslib.Crypto.SymmetricKey (IsBoundedPrefixFreeEncoding)

/-! ## One-bit messages encoded as single blocks -/

/-- One-bit encoding: each message is its own single-block codeword. -/
private def pfBool : Bool → {xs : List Bool // xs.length ≤ 1} := fun b => ⟨[b], by simp⟩

/-- Block sequences of length at most one over `Bool`: `[]`, `[false]`, `[true]`. -/
private instance : Fintype {xs : List Bool // xs.length ≤ 1} := by
  refine ⟨{⟨[], by decide⟩, ⟨[false], by decide⟩, ⟨[true], by decide⟩}, ?_⟩
  rintro ⟨l, h⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  cases l with
  | nil => simp
  | cons b rest =>
    cases b <;> cases rest with
    | nil => simp
    | cons _ _ => exact (by simp only [List.length] at h; omega : False).elim

/-- The one-bit encoding is a bounded prefix-free encoding: distinct messages have
incomparable codewords, checked on all four message pairs. -/
private theorem hpfBool : IsBoundedPrefixFreeEncoding 1 (fun m => (pfBool m).val) := by
  refine ⟨?_, ?_⟩
  · intro a b hne hpre
    cases a <;> cases b <;> simp_all [pfBool, List.IsPrefix]
  · intro a
    cases a <;> decide

/-- Composing a block PRF with the one-bit encoding gives a message PRF. -/
theorem prfSecure_boolEncoding (F : (n : ℕ) → Bool → {xs : List Bool // xs.length ≤ 1} → Bool)
    (AdmM : ((n : ℕ) → Unit → OracleComp Bool Bool Bool) → Prop)
    (AdmF : ((n : ℕ) → Unit → OracleComp {xs : List Bool // xs.length ≤ 1} Bool Bool) → Prop)
    (hencode : ∀ D, AdmM D →
      AdmF (fun n s => OracleComp.reindex pfBool (fun _ y => y) (D n s)))
    (hsec : PRFSecure F (fun D => AdmF D ∧ ∀ n, HasPrefixFreeQueries (D n))) :
    PRFSecure (fun n k m => F n k (pfBool m)) AdmM := by
  have : ∀ _ : ℕ, Fintype Bool := fun _ => inferInstance
  have : ∀ _ : ℕ, Nonempty Bool := fun _ => inferInstance
  have : ∀ _ : ℕ, DecidableEq Bool := fun _ => inferInstance
  have : ∀ _ : ℕ, Fintype Unit := fun _ => inferInstance
  have : ∀ _ : ℕ, Nonempty Unit := fun _ => inferInstance
  have : ∀ _ : ℕ, Fintype {xs : List Bool // xs.length ≤ 1} := fun _ => inferInstance
  have : ∀ _ : ℕ, DecidableEq {xs : List Bool // xs.length ≤ 1} := fun _ => inferInstance
  exact prfSecure_prefixFreeEncoding (fun _ => 1) F (fun _ => pfBool) (fun _ => hpfBool)
    AdmM AdmF hencode hsec

/-! ## A three-message prefix code with varying codeword lengths -/

/-- Three-message prefix code: `[false]`, `[true, false]`, `[true, true]`. -/
private def pfCode : Fin 3 → {xs : List Bool // xs.length ≤ 2}
  | 0 => ⟨[false], by decide⟩
  | 1 => ⟨[true, false], by decide⟩
  | 2 => ⟨[true, true], by decide⟩

/-- Block sequences of length at most two over `Bool`. -/
private instance : Fintype {xs : List Bool // xs.length ≤ 2} := by
  refine ⟨{⟨[], by decide⟩, ⟨[false], by decide⟩, ⟨[true], by decide⟩,
    ⟨[false, false], by decide⟩, ⟨[false, true], by decide⟩,
    ⟨[true, false], by decide⟩, ⟨[true, true], by decide⟩}, ?_⟩
  rintro ⟨l, h⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  cases l with
  | nil => simp
  | cons b rest =>
    cases b <;> cases rest with
    | nil => simp
    | cons b₂ rest₂ =>
      cases b₂ <;> cases rest₂ with
      | nil => simp
      | cons _ _ => exact (by simp only [List.length] at h; omega : False).elim

/-- The three-message code is a bounded prefix-free encoding: no codeword is a proper
prefix of another, checked on all nine message pairs, and every codeword has length at
most two. -/
private theorem hpfCode :
    IsBoundedPrefixFreeEncoding 2 (fun m => (pfCode m).val) := by
  refine ⟨?_, ?_⟩
  · intro a b hne hpre
    fin_cases a <;> fin_cases b <;> simp_all [pfCode, List.IsPrefix]
  · intro a
    fin_cases a <;> decide

/-- Composing a block PRF with the three-message prefix code gives a message PRF. -/
theorem prfSecure_fin3Encoding
    (F : (n : ℕ) → Bool → {xs : List Bool // xs.length ≤ 2} → Bool)
    (AdmM : ((n : ℕ) → Unit → OracleComp (Fin 3) Bool Bool) → Prop)
    (AdmF : ((n : ℕ) → Unit → OracleComp {xs : List Bool // xs.length ≤ 2} Bool Bool) → Prop)
    (hencode : ∀ D, AdmM D →
      AdmF (fun n s => OracleComp.reindex pfCode (fun _ y => y) (D n s)))
    (hsec : PRFSecure F (fun D => AdmF D ∧ ∀ n, HasPrefixFreeQueries (D n))) :
    PRFSecure (fun n k m => F n k (pfCode m)) AdmM := by
  have : ∀ _ : ℕ, Fintype Bool := fun _ => inferInstance
  have : ∀ _ : ℕ, Nonempty Bool := fun _ => inferInstance
  have : ∀ _ : ℕ, Fintype (Fin 3) := fun _ => inferInstance
  have : ∀ _ : ℕ, DecidableEq (Fin 3) := fun _ => inferInstance
  have : ∀ _ : ℕ, Fintype Unit := fun _ => inferInstance
  have : ∀ _ : ℕ, Nonempty Unit := fun _ => inferInstance
  have : ∀ _ : ℕ, Fintype {xs : List Bool // xs.length ≤ 2} := fun _ => inferInstance
  have : ∀ _ : ℕ, DecidableEq {xs : List Bool // xs.length ≤ 2} := fun _ => inferInstance
  exact prfSecure_prefixFreeEncoding (fun _ => 2) F (fun _ => pfCode) (fun _ => hpfCode)
    AdmM AdmF hencode hsec

end CSLibExtTest.ComputerScience.PrefixFreePRFEncoding
