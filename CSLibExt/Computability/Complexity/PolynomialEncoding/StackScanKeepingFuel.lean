/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackCounterLoop
public import Mathlib.Data.Fin.VecNotation

/-!
# Scan a bounded range while preserving the caller's workspace

A copy of the supplied physical fuel bounds the number of rows. On success,
all loop state is cleared, making this scan suitable as the row of another
scan. On a rejection the caller need not reuse the scratch contents.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function Computability MetaMathlibExt StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Place the private copy of the fuel and the three local stacks.**

Source: derived here. -/
def reusedScanCounters (k : Fin 5 ↪ K) : Fin 4 ↪ K :=
  (⟨![1, 2, 3, 4], by decide⟩ : Fin 4 ↪ Fin 5).trans k

/-- **The prepared store at a row of a scan whose original fuel is preserved.**

Source: derived here. -/
def reusedScanStore (k : Fin 5 ↪ K) (S : Store K) (i : ℕ) : Store K :=
  counterStore (reusedScanCounters k) (update S (k 1) (S (k 0))) 0 i

/-- **Scan all positions and restore the store before returning true.** A bad row only rejects.

Source: derived here. -/
noncomputable def scanKeepingFuel (k : Fin 5 ↪ K) (test : Program K Bool) : Program K Bool :=
  bind (copy (k 0) (k 1) (k 4)) fun _ =>
    bind (testCounter (reusedScanCounters k) test) fun _ =>
      bind (clear (k 2)) fun _ => bind (clear (k 3)) fun _ => pure true

private theorem canonicalCounterLength_le {i n : ℕ} (hi : i ≤ n) : (encodeNat i).length ≤ n := by
  have h : n < 2 ^ n := by
    clear hi
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
  exact hi.trans_lt h

open Classical in
/-- **Actual bounded scan that can itself be a checked row.** A failed row may take the failure
continuation. On success all intermediate counters and the fuel copy have been cleared.

Source: derived here. -/
theorem scanKeepingFuel_run (k : Fin 5 ↪ K) (test : Program K Bool) (S : Store K) (perRow : ℕ)
    (passes : ℕ → Bool) (h1 : S (k 1) = []) (h2 : S (k 2) = []) (h3 : S (k 3) = [])
    (h4 : S (k 4) = [])
    (hrow : ∀ i < (S (k 0)).length,
      CounterRowWorks test perRow (reusedScanStore k S i) (passes i)) :
    let n := (S (k 0)).length
    Works (scanKeepingFuel k test)
      (2 * n + 2 + ((n + 1) * (perRow + 2 * n + 6) + (n + 1 + (n + 1 + 1)))) S
      (if ∀ i < n, passes i = true then some (true, S) else none) := by
  let n := (S (k 0)).length
  let k' := reusedScanCounters k
  let T := update S (k 1) (S (k 0))
  let U := counterStore k' T 0 n
  let V := update U (k 2) []
  let P := copy (k 0) (k 1) (k 4)
  let Q := testCounter k' test
  let cleanup : Program K Bool := bind (clear (k 2)) fun _ => bind (clear (k 3)) fun _ => pure true
  let firstCost := 2 * n + 2
  let scanCost := (n + 1) * (perRow + 2 * n + 6)
  let cleanCost := n + 1 + (n + 1 + 1)
  have hp := copy_run (k 0) (k 1) (k 4) (k.injective.ne (by decide))
    (k.injective.ne (by decide)) (k.injective.ne (by decide)) S h4
  have hP : Works P firstCost S (some ((), T)) := by
    simpa only [h1, List.append_nil] using hp
  have hT {i : Fin 5} (hi : i ≠ 1) : T (k i) = S (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hcnt : (T (k' 0)).length = n := congrArg List.length (update_self _ _ _)
  have hc0 : T (k' 1) = encodeNat 0 := (hT (by decide)).trans h2
  have ht0 : T (k' 3) = [] := (hT (by decide)).trans h4
  have hroom (i : ℕ) (hi : i ≤ n) : (encodeNat (0 + i)).length ≤ n := by
    rw [Nat.zero_add]
    exact canonicalCounterLength_le hi
  have hrow' (i : ℕ) (hi : i < n) :
      CounterRowWorks test perRow (counterStore k' T 0 i) (passes (0 + i)) := by
    rw [Nat.zero_add]
    exact hrow i hi
  have hQ := testCounter_checked_run k' test T 0 n n perRow passes hcnt hc0 ht0 hroom hrow'
  have hAll : (∀ i < n, passes (0 + i) = true) ↔ ∀ i < n, passes i = true := by
    simp only [Nat.zero_add]
  have hQ' : Works Q scanCost T (if ∀ i < n, passes i = true then some ((), U) else none) := by
    simpa only [hAll] using hQ
  change Works (bind P (fun _ => bind Q (fun _ => cleanup))) (firstCost + (scanCost + cleanCost)) S
    (if ∀ i < n, passes i = true then some (true, S) else none)
  by_cases hYes : ∀ i < n, passes i = true
  · have hq : Works Q scanCost T (some ((), U)) := by
      simpa only [ite_eq_left hYes] using hQ'
    have h12 : k 1 ≠ k 2 := k.injective.ne (by decide)
    have h13 : k 1 ≠ k 3 := k.injective.ne (by decide)
    have h23 : k 2 ≠ k 3 := k.injective.ne (by decide)
    have hU₂ : U (k 2) = encodeNat n := by
      change (update (setTwo T (k 1) (k 2) ((T (k 1)).drop n) (encodeNat (0 + n)))
        (k 3) (List.replicate n true ++ T (k 3))) (k 2) = _
      simp only [setTwo, update_of_ne h23, update_self, Nat.zero_add]
    have hV₃ : V (k 3) = List.replicate n true := by
      have hT₃ : T (k 3) = [] := (hT (by decide)).trans h3
      change (update (update (setTwo T (k 1) (k 2) ((T (k 1)).drop n) (encodeNat (0 + n)))
        (k 3) (List.replicate n true ++ T (k 3))) (k 2) []) (k 3) = _
      simp only [update_of_ne h23.symm, update_self, hT₃, List.append_nil]
    have hEnd : update V (k 3) [] = S := by
      have hDrop : (T (k 1)).drop n = [] := by
        have hl : (T (k 1)).length = n := hcnt
        rw [← hl, List.drop_length]
      funext j
      by_cases h₃ : j = k 3
      · subst j
        simp only [update_self, h3]
      by_cases h₂ : j = k 2
      · subst j
        simp only [V, update_of_ne h₃, update_self, h2]
      change update (update (update (setTwo T (k 1) (k 2) ((T (k 1)).drop n) (encodeNat (0 + n)))
        (k 3) (List.replicate n true ++ T (k 3))) (k 2) []) (k 3) [] j = _
      by_cases h₁ : j = k 1
      · subst j
        simp only [setTwo, update_of_ne h₃, update_of_ne h₂, update_self, hDrop, h1]
      simp only [T, setTwo, update_of_ne h₁, update_of_ne h₂, update_of_ne h₃]
    have hclear₂ := clear_run (k 2) U
    rw [hU₂] at hclear₂
    have hclear₃ := clear_run (k 3) V
    rw [hV₃, List.length_replicate, hEnd] at hclear₃
    have hC : Works cleanup cleanCost U (some (true, S)) :=
      bind_some (q := fun _ : Unit => bind (clear (k 3)) fun _ => pure true)
        (hclear₂.mono (Nat.add_le_add_right (canonicalCounterLength_le (Nat.le_refl n)) 1))
        (bind_some (q := fun _ : Unit => pure true) hclear₃ (pure_run true S))
    have h := bind_some (q := fun _ : Unit => bind Q fun _ => cleanup) hP
      (bind_some (q := fun _ : Unit => cleanup) hq hC)
    simpa only [ite_eq_left hYes] using h
  · have hq : Works Q scanCost T none := by simpa only [ite_eq_right hYes] using hQ'
    have h := bind_some (q := fun _ : Unit => bind Q fun _ => cleanup) hP
      (bind_none (q := fun _ : Unit => cleanup) hq)
    have htime : firstCost + scanCost ≤ firstCost + (scanCost + cleanCost) := by omega
    simpa only [ite_eq_right hYes] using h.mono htime

end Cslib.Complexity.PolynomialEncoding.StackWords
