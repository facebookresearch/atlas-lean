/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackCheckNatTable

/-!
# Validate a fixed collection of raw natural-list fields

All frames are checked with the original list decoder. Every successful
field test restores the store, so the same physical scratch can be shared
by the entire finite schedule.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt BitstringEncoding StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Validate each raw table in the fixed finite-control schedule.**

Source: derived here. -/
noncomputable def checkNatTables : List (Fin 4 ↪ K) → Program K Unit
  | [] => pure ()
  | k :: ks => bind (checkNatTable k) fun _ => checkNatTables ks

/-- **Actual bounded validation of all scheduled frames.** All checks are exact on raw
bitstrings, and on success the full input store is preserved.

Source: derived here. -/
theorem checkNatTables_run (ks : List (Fin 4 ↪ K)) (S : Store K) (L : ℕ)
    (he : ∀ k ∈ ks, S (k 1) = [] ∧ S (k 2) = [] ∧ S (k 3) = [])
    (hL : ∀ k ∈ ks, (S (k 0)).length ≤ L) :
    Works (checkNatTables ks) (ks.length * (7 * L + 5) + 1) S
      (if ∀ k ∈ ks, (bitDecode (α := List ℕ) (S (k 0))).isSome = true then
        some ((), S) else none) := by
  let C := 7 * L + 5
  induction ks with
  | nil =>
    have H : ∀ k ∈ ([] : List (Fin 4 ↪ K)),
        (bitDecode (α := List ℕ) (S (k 0))).isSome = true := fun _ h => (List.not_mem_nil h).elim
    simpa only [checkNatTables, List.length_nil, Nat.zero_mul, Nat.zero_add, ite_eq_left H]
      using pure_run () S
  | cons k ks ih =>
    let H (k : Fin 4 ↪ K) := (bitDecode (α := List ℕ) (S (k 0))).isSome = true
    have hK := he k List.mem_cons_self
    have hp := checkNatTable_run k S hK.1 hK.2.1 hK.2.2
    have hBudget : 7 * (S (k 0)).length + 5 ≤ C := by
      have h := hL k List.mem_cons_self
      dsimp only [C]
      omega
    have hp' := hp.mono hBudget
    let next (_ : Unit) := checkNatTables ks
    have hSpec : (∀ j ∈ k :: ks, H j) ↔ H k ∧ ∀ j ∈ ks, H j := by
      simp only [List.forall_mem_cons]
    change Works (bind (checkNatTable k) next) (((k :: ks).length) * C + 1) S
      (if ∀ j ∈ k :: ks, H j then some ((), S) else none)
    cases hd : bitDecode (α := List ℕ) (S (k 0)) with
    | none =>
      rw [hd, Option.map_none] at hp'
      have hn : ¬ (∀ j ∈ k :: ks, H j) := by
        intro h
        have hx := (hSpec.mp h).1
        simp only [H, hd, Option.isSome_none, Bool.false_eq_true] at hx
      rw [ite_eq_right hn]
      have hb : C ≤ (k :: ks).length * C + 1 := by
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      exact (bind_none (q := next) hp').mono hb
    | some xs =>
      rw [hd, Option.map_some] at hp'
      have hYes : H k := by simp only [H, hd, Option.isSome_some]
      have hEq : (∀ j ∈ ks, H j) ↔ ∀ j ∈ k :: ks, H j := (and_iff_right hYes).symm.trans hSpec.symm
      have hQ := ih (fun j hj => he j (List.mem_cons_of_mem _ hj))
        (fun j hj => hL j (List.mem_cons_of_mem _ hj))
      change Works (checkNatTables ks) (ks.length * C + 1) S
        (if ∀ j ∈ ks, H j then some ((), S) else none) at hQ
      have hh := bind_some (q := next) hp' hQ
      have hTime : C + (ks.length * C + 1) = (k :: ks).length * C + 1 := by
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      simpa only [hEq, hTime] using hh

end Cslib.Complexity.PolynomialEncoding.StackWords
