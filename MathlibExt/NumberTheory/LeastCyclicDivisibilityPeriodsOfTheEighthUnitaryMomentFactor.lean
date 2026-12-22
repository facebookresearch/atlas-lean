/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Determine the least cyclic divisibility periods of the eighth unitary moment factor -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def raw (n : ℕ) : ℕ :=
  (n + 1) ^ 1 * (n + 2) ^ 2 * (n + 3) ^ 3 * (n + 4) ^ 4 * (n + 5) ^ 3 * (n + 6) ^ 2 *
    (n + 7) ^ 1

private def u (n : ℕ) : ℕ :=
  raw n / 870912000

private def factTerm (j : ℕ) : ℚ :=
  ((j.factorial : ℚ) * ((j + 8).factorial : ℚ)) / ((j + 4).factorial : ℚ) ^ 2

private def a16 : List ℕ :=
  [4, 10, 11, 12, 13, 14, 20, 26, 27, 28, 29, 30, 36, 42, 43, 44, 45, 46, 52, 57, 58, 59, 60,
    61, 62, 63]

private def a27 : List ℕ :=
  [4, 5, 6, 13, 14, 15, 20, 21, 22, 23, 24, 25, 26]

private def test (m n : ℕ) : Bool :=
  decide (u n % m = 0)

private def periodC (m p : ℕ) : Prop :=
  ∀ n : Fin 1728, test m ((n.val + p) % 1728) = test m n.val

private theorem termEq (n : ℕ) :
    factTerm n =
      (((n : ℚ) + 5) * ((n : ℚ) + 6) * ((n : ℚ) + 7) * ((n : ℚ) + 8)) /
        (((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) + 3) * ((n : ℚ) + 4)) := by
  unfold factTerm
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have h : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp; ring

private theorem rectangle (n : ℕ) :
    (∏ j ∈ Finset.range n, factTerm j) = (raw n : ℚ) / 870912000 := by
  induction n with
  | zero => norm_num [raw]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, termEq]; unfold raw; push_cast; field_simp
    ring

private def cond (n : ℕ) : Prop :=
  raw n % 870912000 = 0 ∧
    (test 16 n = true ↔ n % 64 ∈ a16) ∧
      (test 27 n = true ↔ n % 27 ∈ a27) ∧ (test 432 n = true ↔ n % 64 ∈ a16 ∧ n % 27 ∈ a27)

private theorem condCC0 : ∀ t : Fin 48, cond (0 + t.val) := by unfold cond; decide +kernel

private theorem condCC1 : ∀ t : Fin 48, cond (48 + t.val) := by unfold cond; decide +kernel

private theorem condCC2 : ∀ t : Fin 48, cond (96 + t.val) := by unfold cond; decide +kernel

private theorem condCC3 : ∀ t : Fin 48, cond (144 + t.val) := by unfold cond; decide +kernel

private theorem condCC4 : ∀ t : Fin 48, cond (192 + t.val) := by unfold cond; decide +kernel

private theorem condCC5 : ∀ t : Fin 48, cond (240 + t.val) := by unfold cond; decide +kernel

private theorem condCC6 : ∀ t : Fin 48, cond (288 + t.val) := by unfold cond; decide +kernel

private theorem condCC7 : ∀ t : Fin 48, cond (336 + t.val) := by unfold cond; decide +kernel

private theorem condCC8 : ∀ t : Fin 48, cond (384 + t.val) := by unfold cond; decide +kernel

private theorem condCC9 : ∀ t : Fin 48, cond (432 + t.val) := by unfold cond; decide +kernel

private theorem condCC10 : ∀ t : Fin 48, cond (480 + t.val) := by unfold cond; decide +kernel

private theorem condCC11 : ∀ t : Fin 48, cond (528 + t.val) := by unfold cond; decide +kernel

private theorem condCC12 : ∀ t : Fin 48, cond (576 + t.val) := by unfold cond; decide +kernel

private theorem condCC13 : ∀ t : Fin 48, cond (624 + t.val) := by unfold cond; decide +kernel

private theorem condCC14 : ∀ t : Fin 48, cond (672 + t.val) := by unfold cond; decide +kernel

private theorem condCC15 : ∀ t : Fin 48, cond (720 + t.val) := by unfold cond; decide +kernel

private theorem condCC16 : ∀ t : Fin 48, cond (768 + t.val) := by unfold cond; decide +kernel

private theorem condCC17 : ∀ t : Fin 48, cond (816 + t.val) := by unfold cond; decide +kernel

private theorem condCC18 : ∀ t : Fin 48, cond (864 + t.val) := by unfold cond; decide +kernel

private theorem condCC19 : ∀ t : Fin 48, cond (912 + t.val) := by unfold cond; decide +kernel

private theorem condCC20 : ∀ t : Fin 48, cond (960 + t.val) := by unfold cond; decide +kernel

private theorem condCC21 : ∀ t : Fin 48, cond (1008 + t.val) := by unfold cond; decide +kernel

private theorem condCC22 : ∀ t : Fin 48, cond (1056 + t.val) := by unfold cond; decide +kernel

private theorem condCC23 : ∀ t : Fin 48, cond (1104 + t.val) := by unfold cond; decide +kernel

private theorem condCC24 : ∀ t : Fin 48, cond (1152 + t.val) := by unfold cond; decide +kernel

private theorem condCC25 : ∀ t : Fin 48, cond (1200 + t.val) := by unfold cond; decide +kernel

private theorem condCC26 : ∀ t : Fin 48, cond (1248 + t.val) := by unfold cond; decide +kernel

private theorem condCC27 : ∀ t : Fin 48, cond (1296 + t.val) := by unfold cond; decide +kernel

private theorem condCC28 : ∀ t : Fin 48, cond (1344 + t.val) := by unfold cond; decide +kernel

private theorem condCC29 : ∀ t : Fin 48, cond (1392 + t.val) := by unfold cond; decide +kernel

private theorem condCC30 : ∀ t : Fin 48, cond (1440 + t.val) := by unfold cond; decide +kernel

private theorem condCC31 : ∀ t : Fin 48, cond (1488 + t.val) := by unfold cond; decide +kernel

private theorem condCC32 : ∀ t : Fin 48, cond (1536 + t.val) := by unfold cond; decide +kernel

private theorem condCC33 : ∀ t : Fin 48, cond (1584 + t.val) := by unfold cond; decide +kernel

private theorem condCC34 : ∀ t : Fin 48, cond (1632 + t.val) := by unfold cond; decide +kernel

private theorem condCC35 : ∀ t : Fin 48, cond (1680 + t.val) := by unfold cond; decide +kernel

private theorem condC (n : ℕ) (hn : n ≤ 1727) : cond n := by
  let b : Fin 36 := ⟨n / 48, by omega⟩; let t : Fin 48 := Fin.ofNat 48 n;
  have h : ∀ b : Fin 36, cond (48 * b.val + t.val) := by
    intro b; fin_cases b
    · exact condCC0 t
    · exact condCC1 t
    · exact condCC2 t
    · exact condCC3 t
    · exact condCC4 t
    · exact condCC5 t
    · exact condCC6 t
    · exact condCC7 t
    · exact condCC8 t
    · exact condCC9 t
    · exact condCC10 t
    · exact condCC11 t
    · exact condCC12 t
    · exact condCC13 t
    · exact condCC14 t
    · exact condCC15 t
    · exact condCC16 t
    · exact condCC17 t
    · exact condCC18 t
    · exact condCC19 t
    · exact condCC20 t
    · exact condCC21 t
    · exact condCC22 t
    · exact condCC23 t
    · exact condCC24 t
    · exact condCC25 t
    · exact condCC26 t
    · exact condCC27 t
    · exact condCC28 t
    · exact condCC29 t
    · exact condCC30 t
    · exact condCC31 t
    · exact condCC32 t
    · exact condCC33 t
    · exact condCC34 t
    · exact condCC35 t
  have e : 48 * b.val + t.val = n := by change 48 * (n / 48) + n % 48 = n; omega
  exact e ▸ h b

private theorem valueC (n : Fin 1728) : (∏ j ∈ Finset.range n, factTerm j) = (u n : ℚ) := by
  rw [rectangle]; apply (div_eq_iff (by norm_num : (870912000 : ℚ) ≠ 0)).mpr
  exact_mod_cast (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (condC n (by omega)).1)).symm

private def wit16G0 : Array ℕ :=
  #[0, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 0, 0, 0, 0, 4, 41, 3, 2, 1]

private def wit16G1 : Array ℕ :=
  #[0, 4, 5, 3, 2, 1, 0, 0, 0, 0, 0, 4, 25, 3, 2, 1, 0, 4, 5, 3]

private def wit16G2 : Array ℕ :=
  #[2, 1, 0, 0, 0, 0, 0, 4, 9, 3, 2, 1, 0, 5, 3, 2, 1, 0, 0, 0]

private def wit16G3 : Array ℕ :=
  #[0, 0, 0, 0]

private def wit16 (n : ℕ) : ℕ :=
  let bank : Fin 4 → Array ℕ := ![wit16G0, wit16G1, wit16G2, wit16G3];
  (bank (Fin.ofNat 4 (n / 20)))[n % 20]!

private def fail16 (p : ℕ) : Prop :=
  p = 0 ∨ test 16 ((wit16 p + p) % 1728) ≠ test 16 (wit16 p) ∧ wit16 p < 1728

private theorem small16C0 : ∀ t : Fin 48, fail16 (0 + t.val) := by
  unfold fail16
  decide +kernel

private theorem small16C1 : ∀ t : Fin 16, fail16 (48 + t.val) := by
  unfold fail16
  decide +kernel

private theorem small16 (n : ℕ) (hn : n ≤ 63) : fail16 n := by
  by_cases high : 48 ≤ n
  · let t : Fin 16 := ⟨n - 48, by omega⟩; have e : 48 + t.val = n := by dsimp [t]; omega
    exact e ▸ small16C1 t
  let b : Fin 1 := ⟨n / 48, by omega⟩; let t : Fin 48 := Fin.ofNat 48 n;
  have h : ∀ b : Fin 1, fail16 (48 * b.val + t.val) := by
    intro b; fin_cases b
    · exact small16C0 t
  have e : 48 * b.val + t.val = n := by change 48 * (n / 48) + n % 48 = n; omega
  exact e ▸ h b

private theorem min16 : ∀ p : ℕ, 0 < p → periodC 16 p → 64 ≤ p := by
  intro p hp h; by_contra hn
  rcases small16 p (by omega) with hz | ⟨hne, hw⟩
  · omega
  · exact hne (h ⟨wit16 p, hw⟩)

private def shift16 (n : ℕ) : Prop :=
  test 16 ((n + 64) % 1728) = test 16 n

private theorem pass16C0 : ∀ t : Fin 96, shift16 (0 + t.val) := by
  unfold shift16
  decide +kernel

private theorem pass16C1 : ∀ t : Fin 96, shift16 (96 + t.val) := by
  unfold shift16
  decide +kernel

private theorem pass16C2 : ∀ t : Fin 96, shift16 (192 + t.val) := by
  unfold shift16
  decide +kernel

private theorem pass16C3 : ∀ t : Fin 96, shift16 (288 + t.val) := by
  unfold shift16
  decide +kernel

private theorem pass16C4 : ∀ t : Fin 96, shift16 (384 + t.val) := by
  unfold shift16
  decide +kernel

private theorem pass16C5 : ∀ t : Fin 96, shift16 (480 + t.val) := by
  unfold shift16
  decide +kernel

private theorem pass16C6 : ∀ t : Fin 96, shift16 (576 + t.val) := by
  unfold shift16
  decide +kernel

private theorem pass16C7 : ∀ t : Fin 96, shift16 (672 + t.val) := by
  unfold shift16
  decide +kernel

private theorem pass16C8 : ∀ t : Fin 96, shift16 (768 + t.val) := by
  unfold shift16
  decide +kernel

private theorem pass16C9 : ∀ t : Fin 96, shift16 (864 + t.val) := by
  unfold shift16
  decide +kernel

private theorem pass16C10 : ∀ t : Fin 96, shift16 (960 + t.val) := by
  unfold shift16
  decide +kernel

private theorem pass16C11 : ∀ t : Fin 96, shift16 (1056 + t.val) := by
  unfold shift16
  decide +kernel

private theorem pass16C12 : ∀ t : Fin 96, shift16 (1152 + t.val) := by
  unfold shift16
  decide +kernel

private theorem pass16C13 : ∀ t : Fin 96, shift16 (1248 + t.val) := by
  unfold shift16
  decide +kernel

private theorem pass16C14 : ∀ t : Fin 96, shift16 (1344 + t.val) := by
  unfold shift16
  decide +kernel

private theorem pass16C15 : ∀ t : Fin 96, shift16 (1440 + t.val) := by
  unfold shift16
  decide +kernel

private theorem pass16C16 : ∀ t : Fin 96, shift16 (1536 + t.val) := by
  unfold shift16
  decide +kernel

private theorem pass16C17 : ∀ t : Fin 96, shift16 (1632 + t.val) := by
  unfold shift16
  decide +kernel

private theorem pass16 (n : ℕ) (hn : n ≤ 1727) : shift16 n := by
  let b : Fin 18 := ⟨n / 96, by omega⟩; let t : Fin 96 := Fin.ofNat 96 n;
  have h : ∀ b : Fin 18, shift16 (96 * b.val + t.val) := by
    intro b; fin_cases b
    · exact pass16C0 t
    · exact pass16C1 t
    · exact pass16C2 t
    · exact pass16C3 t
    · exact pass16C4 t
    · exact pass16C5 t
    · exact pass16C6 t
    · exact pass16C7 t
    · exact pass16C8 t
    · exact pass16C9 t
    · exact pass16C10 t
    · exact pass16C11 t
    · exact pass16C12 t
    · exact pass16C13 t
    · exact pass16C14 t
    · exact pass16C15 t
    · exact pass16C16 t
    · exact pass16C17 t
  have e : 96 * b.val + t.val = n := by change 96 * (n / 96) + n % 96 = n; omega
  exact e ▸ h b

private def wit27G0 : Array ℕ :=
  #[0, 3, 2, 1, 0, 0, 0, 4, 4, 11, 3, 2, 1, 0, 0, 0, 7, 3, 2, 1]

private def wit27G1 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0]

private def wit27 (n : ℕ) : ℕ :=
  let bank : Fin 2 → Array ℕ := ![wit27G0, wit27G1];
  (bank (Fin.ofNat 2 (n / 20)))[n % 20]!

private def fail27 (p : ℕ) : Prop :=
  p = 0 ∨ test 27 ((wit27 p + p) % 1728) ≠ test 27 (wit27 p) ∧ wit27 p < 1728

private theorem small27C0 : ∀ t : Fin 27, fail27 (0 + t.val) := by
  unfold fail27
  decide +kernel

private theorem small27 (n : ℕ) (hn : n ≤ 26) : fail27 n := by
  by_cases high : 0 ≤ n
  · let t : Fin 27 := ⟨n - 0, by omega⟩; have e : 0 + t.val = n := by dsimp [t]; omega
    exact e ▸ small27C0 t
  let b : Fin 0 := ⟨n / 48, by omega⟩; let t : Fin 48 := Fin.ofNat 48 n;
  have h : ∀ b : Fin 0, fail27 (48 * b.val + t.val) := by intro b; fin_cases b
  have e : 48 * b.val + t.val = n := by change 48 * (n / 48) + n % 48 = n; omega
  exact e ▸ h b

private theorem min27 : ∀ p : ℕ, 0 < p → periodC 27 p → 27 ≤ p := by
  intro p hp h; by_contra hn
  rcases small27 p (by omega) with hz | ⟨hne, hw⟩
  · omega
  · exact hne (h ⟨wit27 p, hw⟩)

private def shift27 (n : ℕ) : Prop :=
  test 27 ((n + 27) % 1728) = test 27 n

private theorem pass27C0 : ∀ t : Fin 96, shift27 (0 + t.val) := by
  unfold shift27
  decide +kernel

private theorem pass27C1 : ∀ t : Fin 96, shift27 (96 + t.val) := by
  unfold shift27
  decide +kernel

private theorem pass27C2 : ∀ t : Fin 96, shift27 (192 + t.val) := by
  unfold shift27
  decide +kernel

private theorem pass27C3 : ∀ t : Fin 96, shift27 (288 + t.val) := by
  unfold shift27
  decide +kernel

private theorem pass27C4 : ∀ t : Fin 96, shift27 (384 + t.val) := by
  unfold shift27
  decide +kernel

private theorem pass27C5 : ∀ t : Fin 96, shift27 (480 + t.val) := by
  unfold shift27
  decide +kernel

private theorem pass27C6 : ∀ t : Fin 96, shift27 (576 + t.val) := by
  unfold shift27
  decide +kernel

private theorem pass27C7 : ∀ t : Fin 96, shift27 (672 + t.val) := by
  unfold shift27
  decide +kernel

private theorem pass27C8 : ∀ t : Fin 96, shift27 (768 + t.val) := by
  unfold shift27
  decide +kernel

private theorem pass27C9 : ∀ t : Fin 96, shift27 (864 + t.val) := by
  unfold shift27
  decide +kernel

private theorem pass27C10 : ∀ t : Fin 96, shift27 (960 + t.val) := by
  unfold shift27
  decide +kernel

private theorem pass27C11 : ∀ t : Fin 96, shift27 (1056 + t.val) := by
  unfold shift27
  decide +kernel

private theorem pass27C12 : ∀ t : Fin 96, shift27 (1152 + t.val) := by
  unfold shift27
  decide +kernel

private theorem pass27C13 : ∀ t : Fin 96, shift27 (1248 + t.val) := by
  unfold shift27
  decide +kernel

private theorem pass27C14 : ∀ t : Fin 96, shift27 (1344 + t.val) := by
  unfold shift27
  decide +kernel

private theorem pass27C15 : ∀ t : Fin 96, shift27 (1440 + t.val) := by
  unfold shift27
  decide +kernel

private theorem pass27C16 : ∀ t : Fin 96, shift27 (1536 + t.val) := by
  unfold shift27
  decide +kernel

private theorem pass27C17 : ∀ t : Fin 96, shift27 (1632 + t.val) := by
  unfold shift27
  decide +kernel

private theorem pass27 (n : ℕ) (hn : n ≤ 1727) : shift27 n := by
  let b : Fin 18 := ⟨n / 96, by omega⟩; let t : Fin 96 := Fin.ofNat 96 n;
  have h : ∀ b : Fin 18, shift27 (96 * b.val + t.val) := by
    intro b; fin_cases b
    · exact pass27C0 t
    · exact pass27C1 t
    · exact pass27C2 t
    · exact pass27C3 t
    · exact pass27C4 t
    · exact pass27C5 t
    · exact pass27C6 t
    · exact pass27C7 t
    · exact pass27C8 t
    · exact pass27C9 t
    · exact pass27C10 t
    · exact pass27C11 t
    · exact pass27C12 t
    · exact pass27C13 t
    · exact pass27C14 t
    · exact pass27C15 t
    · exact pass27C16 t
    · exact pass27C17 t
  have e : 96 * b.val + t.val = n := by change 96 * (n / 96) + n % 96 = n; omega
  exact e ▸ h b

private def wit432G0 : Array ℕ :=
  #[0, 3, 2, 1, 0, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0, 4, 10, 3, 2, 1]

private def wit432G1 : Array ℕ :=
  #[0, 4, 13, 3, 2, 1, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 13, 3]

private def wit432G2 : Array ℕ :=
  #[2, 1, 0, 4, 4, 4, 4, 4, 10, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 0]

private def wit432G3 : Array ℕ :=
  #[0, 4, 4, 4, 10, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 0, 0, 0, 0, 4]

private def wit432G4 : Array ℕ :=
  #[4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 13, 3, 2, 1, 0, 4, 4, 4, 4, 4]

private def wit432G5 : Array ℕ :=
  #[4, 4, 5, 3, 2, 1, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 3, 2]

private def wit432G6 : Array ℕ :=
  #[1, 0, 0, 0, 4, 4, 4, 4, 11, 3, 2, 1, 0, 4, 4, 5, 3, 2, 1, 0]

private def wit432G7 : Array ℕ :=
  #[0, 0, 4, 4, 11, 3, 2, 1, 0, 4, 4, 5, 3, 2, 1, 0, 0, 0, 0, 4]

private def wit432G8 : Array ℕ :=
  #[4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]

private def wit432G9 : Array ℕ :=
  #[4, 5, 3, 2, 1, 0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 3]

private def wit432G10 : Array ℕ :=
  #[2, 1, 0, 0, 0, 4, 4, 4, 12, 3, 2, 1, 0, 4, 4, 4, 5, 3, 2, 1]

private def wit432G11 : Array ℕ :=
  #[0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0, 0, 4]

private def wit432G12 : Array ℕ :=
  #[4, 4, 4, 4, 4, 13, 3, 2, 1, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]

private def wit432G13 : Array ℕ :=
  #[4, 4, 5, 3, 2, 1, 0, 0, 0, 0, 4, 4, 11, 3, 2, 1, 0, 4, 4, 5]

private def wit432G14 : Array ℕ :=
  #[3, 2, 1, 0, 0, 0, 4, 4, 20, 3, 2, 1, 0, 4, 4, 4, 4, 5, 3, 2]

private def wit432G15 : Array ℕ :=
  #[1, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0, 0]

private def wit432G16 : Array ℕ :=
  #[4, 4, 4, 4, 4, 4, 13, 3, 2, 1, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4]

private def wit432G17 : Array ℕ :=
  #[4, 4, 5, 3, 2, 1, 0, 0, 0, 0, 0, 4, 12, 3, 2, 1, 0, 4, 4, 4]

private def wit432G18 : Array ℕ :=
  #[5, 3, 2, 1, 0, 0, 0, 4, 9, 3, 2, 1, 0, 9, 3, 2, 1, 0, 5, 3]

private def wit432G19 : Array ℕ :=
  #[2, 1, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 10, 3, 2, 1, 0, 4]

private def wit432G20 : Array ℕ :=
  #[10, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 0, 4, 4, 4, 4, 10, 3, 2, 1]

private def wit432G21 : Array ℕ :=
  #[0, 4, 5, 3, 2, 1, 0, 0, 0, 0, 0, 4, 15, 3, 2, 1, 0, 4, 4, 4]

private def wit432G22 : Array ℕ :=
  #[4, 5, 3, 2, 1, 0, 0, 0, 10, 3, 2, 1, 0, 4, 13, 3, 2, 1, 0, 4]

private def wit432G23 : Array ℕ :=
  #[4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 13, 3, 2, 1, 0, 4, 4, 4, 4, 4]

private def wit432G24 : Array ℕ :=
  #[10, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 0, 0, 4, 4, 4, 10, 3, 2, 1]

private def wit432G25 : Array ℕ :=
  #[0, 4, 5, 3, 2, 1, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4]

private def wit432G26 : Array ℕ :=
  #[4, 4, 13, 3, 2, 1, 0, 4, 4, 4, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0]

private def wit432G27 : Array ℕ :=
  #[4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0, 4, 4, 4, 4]

private def wit432G28 : Array ℕ :=
  #[11, 3, 2, 1, 0, 4, 4, 5, 3, 2, 1, 0, 0, 0, 4, 4, 11, 3, 2, 1]

private def wit432G29 : Array ℕ :=
  #[0, 4, 4, 5, 3, 2, 1, 0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4]

private def wit432G30 : Array ℕ :=
  #[4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0]

private def wit432G31 : Array ℕ :=
  #[0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0, 0, 4, 4, 4]

private def wit432G32 : Array ℕ :=
  #[12, 3, 2, 1, 0, 4, 4, 4, 5, 3, 2, 1, 0, 0, 0, 4, 4, 4, 4, 4]

private def wit432G33 : Array ℕ :=
  #[4, 4, 4, 4, 5, 3, 2, 1, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4]

private def wit432G34 : Array ℕ :=
  #[4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0, 0]

private def wit432G35 : Array ℕ :=
  #[0, 0, 4, 4, 11, 3, 2, 1, 0, 4, 4, 5, 3, 2, 1, 0, 0, 0, 4, 4]

private def wit432G36 : Array ℕ :=
  #[20, 3, 2, 1, 0, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0, 4, 4, 4, 4, 4]

private def wit432G37 : Array ℕ :=
  #[4, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0, 4, 4, 4, 4, 4, 4, 5, 3, 2]

private def wit432G38 : Array ℕ :=
  #[1, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0]

private def wit432G39 : Array ℕ :=
  #[0, 0, 0, 4, 12, 3, 2, 1, 0, 4, 4, 4, 5, 3, 2, 1, 0, 0, 0, 4]

private def wit432G40 : Array ℕ :=
  #[13, 3, 2, 1, 0, 4, 4, 4, 4, 4, 13, 3, 2, 1, 0, 4, 4, 4, 4, 4]

private def wit432G41 : Array ℕ :=
  #[4, 9, 3, 2, 1, 0, 5, 3, 2, 1, 0, 0, 10, 3, 2, 1, 0, 4, 5, 3]

private def wit432G42 : Array ℕ :=
  #[2, 1, 0, 0, 4, 4, 4, 4, 10, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 0]

private def wit432G43 : Array ℕ :=
  #[0, 0, 0, 4, 25, 3, 2, 1, 0, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0, 4]

private def wit432G44 : Array ℕ :=
  #[9, 3, 2, 1, 0, 5, 3, 2, 1, 0, 0, 13, 3, 2, 1, 0, 4, 4, 4, 4]

private def wit432G45 : Array ℕ :=
  #[4, 4, 13, 3, 2, 1, 0, 4, 4, 4, 4, 4, 10, 3, 2, 1, 0, 4, 5, 3]

private def wit432G46 : Array ℕ :=
  #[2, 1, 0, 0, 0, 4, 4, 4, 10, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 0]

private def wit432G47 : Array ℕ :=
  #[0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0]

private def wit432G48 : Array ℕ :=
  #[4, 4, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4]

private def wit432G49 : Array ℕ :=
  #[4, 4, 5, 3, 2, 1, 0, 0, 4, 4, 4, 4, 11, 3, 2, 1, 0, 4, 4, 5]

private def wit432G50 : Array ℕ :=
  #[3, 2, 1, 0, 0, 0, 4, 4, 11, 3, 2, 1, 0, 4, 4, 5, 3, 2, 1, 0]

private def wit432G51 : Array ℕ :=
  #[0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]

private def wit432G52 : Array ℕ :=
  #[4, 4, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4]

private def wit432G53 : Array ℕ :=
  #[4, 4, 5, 3, 2, 1, 0, 0, 0, 4, 4, 4, 12, 3, 2, 1, 0, 4, 4, 4]

private def wit432G54 : Array ℕ :=
  #[5, 3, 2, 1, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 3, 2, 1]

private def wit432G55 : Array ℕ :=
  #[0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]

private def wit432G56 : Array ℕ :=
  #[4, 4, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0, 0, 0, 4, 4, 11, 3, 2, 1]

private def wit432G57 : Array ℕ :=
  #[0, 4, 4, 5, 3, 2, 1, 0, 0, 0, 4, 4, 20, 3, 2, 1, 0, 4, 4, 4]

private def wit432G58 : Array ℕ :=
  #[4, 5, 3, 2, 1, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 3, 2]

private def wit432G59 : Array ℕ :=
  #[1, 0, 0, 4, 4, 4, 4, 4, 4, 4, 13, 3, 2, 1, 0, 4, 4, 4, 4, 4]

private def wit432G60 : Array ℕ :=
  #[4, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0, 0, 0, 0, 0, 4, 12, 3, 2, 1]

private def wit432G61 : Array ℕ :=
  #[0, 4, 4, 4, 5, 3, 2, 1, 0, 0, 0, 4, 13, 3, 2, 1, 0, 4, 4, 4]

private def wit432G62 : Array ℕ :=
  #[4, 4, 13, 3, 2, 1, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 10, 3]

private def wit432G63 : Array ℕ :=
  #[2, 1, 0, 4, 9, 3, 2, 1, 0, 5, 3, 2, 1, 0, 0, 0, 4, 4, 4, 4]

private def wit432G64 : Array ℕ :=
  #[10, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 0, 0, 0, 0, 4, 41, 3, 2, 1]

private def wit432G65 : Array ℕ :=
  #[0, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0, 4, 10, 3, 2, 1, 0, 4, 13, 3]

private def wit432G66 : Array ℕ :=
  #[2, 1, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0, 9]

private def wit432G67 : Array ℕ :=
  #[3, 2, 1, 0, 10, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 0, 0, 4, 4, 4]

private def wit432G68 : Array ℕ :=
  #[10, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4]

private def wit432G69 : Array ℕ :=
  #[4, 4, 4, 4, 4, 4, 13, 3, 2, 1, 0, 4, 4, 4, 4, 4, 4, 5, 3, 2]

private def wit432G70 : Array ℕ :=
  #[1, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0]

private def wit432G71 : Array ℕ :=
  #[4, 4, 4, 4, 11, 3, 2, 1, 0, 4, 4, 5, 3, 2, 1, 0, 0, 0, 4, 4]

private def wit432G72 : Array ℕ :=
  #[11, 3, 2, 1, 0, 4, 4, 5, 3, 2, 1, 0, 0, 0, 0, 4, 4, 4, 4, 4]

private def wit432G73 : Array ℕ :=
  #[4, 4, 4, 4, 4, 4, 4, 13, 3, 2, 1, 0, 4, 4, 4, 4, 4, 4, 5, 3]

private def wit432G74 : Array ℕ :=
  #[2, 1, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0]

private def wit432G75 : Array ℕ :=
  #[0, 4, 4, 4, 12, 3, 2, 1, 0, 4, 4, 4, 5, 3, 2, 1, 0, 0, 0, 4]

private def wit432G76 : Array ℕ :=
  #[4, 4, 4, 4, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0, 0, 0, 4, 4, 4, 4]

private def wit432G77 : Array ℕ :=
  #[4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 3]

private def wit432G78 : Array ℕ :=
  #[2, 1, 0, 0, 0, 0, 4, 4, 11, 3, 2, 1, 0, 4, 4, 5, 3, 2, 1, 0]

private def wit432G79 : Array ℕ :=
  #[0, 0, 4, 4, 15, 3, 2, 1, 0, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0, 0]

private def wit432G80 : Array ℕ :=
  #[4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 3, 2, 1, 0, 0, 4, 4, 4, 4, 4]

private def wit432G81 : Array ℕ :=
  #[4, 4, 13, 3, 2, 1, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 3]

private def wit432G82 : Array ℕ :=
  #[2, 1, 0, 0, 0, 0, 0, 4, 12, 3, 2, 1, 0, 4, 4, 4, 5, 3, 2, 1]

private def wit432G83 : Array ℕ :=
  #[0, 0, 0, 4, 13, 3, 2, 1, 0, 4, 4, 4, 4, 4, 13, 3, 2, 1, 0, 4]

private def wit432G84 : Array ℕ :=
  #[4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 10, 3, 2, 1, 0, 4, 10, 3, 2, 1]

private def wit432G85 : Array ℕ :=
  #[0, 4, 5, 3, 2, 1, 0, 0, 4, 4, 4, 4, 9, 3, 2, 1, 0, 5, 3, 2]

private def wit432G86 : Array ℕ :=
  #[1, 0, 0, 0, 0, 0, 0, 0]

private def wit432 (n : ℕ) : ℕ :=
  let bank : Fin 87 → Array ℕ :=
    ![wit432G0, wit432G1, wit432G2, wit432G3, wit432G4, wit432G5, wit432G6, wit432G7,
      wit432G8, wit432G9, wit432G10, wit432G11, wit432G12, wit432G13, wit432G14, wit432G15,
      wit432G16, wit432G17, wit432G18, wit432G19, wit432G20, wit432G21, wit432G22, wit432G23,
      wit432G24, wit432G25, wit432G26, wit432G27, wit432G28, wit432G29, wit432G30, wit432G31,
      wit432G32, wit432G33, wit432G34, wit432G35, wit432G36, wit432G37, wit432G38, wit432G39,
      wit432G40, wit432G41, wit432G42, wit432G43, wit432G44, wit432G45, wit432G46, wit432G47,
      wit432G48, wit432G49, wit432G50, wit432G51, wit432G52, wit432G53, wit432G54, wit432G55,
      wit432G56, wit432G57, wit432G58, wit432G59, wit432G60, wit432G61, wit432G62, wit432G63,
      wit432G64, wit432G65, wit432G66, wit432G67, wit432G68, wit432G69, wit432G70, wit432G71,
      wit432G72, wit432G73, wit432G74, wit432G75, wit432G76, wit432G77, wit432G78, wit432G79,
      wit432G80, wit432G81, wit432G82, wit432G83, wit432G84, wit432G85, wit432G86];
  (bank (Fin.ofNat 87 (n / 20)))[n % 20]!

private def fail432 (p : ℕ) : Prop :=
  p = 0 ∨ test 432 ((wit432 p + p) % 1728) ≠ test 432 (wit432 p) ∧ wit432 p < 1728

private theorem small432C0 : ∀ t : Fin 48, fail432 (0 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C1 : ∀ t : Fin 48, fail432 (48 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C2 : ∀ t : Fin 48, fail432 (96 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C3 : ∀ t : Fin 48, fail432 (144 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C4 : ∀ t : Fin 48, fail432 (192 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C5 : ∀ t : Fin 48, fail432 (240 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C6 : ∀ t : Fin 48, fail432 (288 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C7 : ∀ t : Fin 48, fail432 (336 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C8 : ∀ t : Fin 48, fail432 (384 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C9 : ∀ t : Fin 48, fail432 (432 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C10 : ∀ t : Fin 48, fail432 (480 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C11 : ∀ t : Fin 48, fail432 (528 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C12 : ∀ t : Fin 48, fail432 (576 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C13 : ∀ t : Fin 48, fail432 (624 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C14 : ∀ t : Fin 48, fail432 (672 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C15 : ∀ t : Fin 48, fail432 (720 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C16 : ∀ t : Fin 48, fail432 (768 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C17 : ∀ t : Fin 48, fail432 (816 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C18 : ∀ t : Fin 48, fail432 (864 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C19 : ∀ t : Fin 48, fail432 (912 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C20 : ∀ t : Fin 48, fail432 (960 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C21 : ∀ t : Fin 48, fail432 (1008 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C22 : ∀ t : Fin 48, fail432 (1056 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C23 : ∀ t : Fin 48, fail432 (1104 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C24 : ∀ t : Fin 48, fail432 (1152 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C25 : ∀ t : Fin 48, fail432 (1200 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C26 : ∀ t : Fin 48, fail432 (1248 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C27 : ∀ t : Fin 48, fail432 (1296 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C28 : ∀ t : Fin 48, fail432 (1344 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C29 : ∀ t : Fin 48, fail432 (1392 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C30 : ∀ t : Fin 48, fail432 (1440 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C31 : ∀ t : Fin 48, fail432 (1488 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C32 : ∀ t : Fin 48, fail432 (1536 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C33 : ∀ t : Fin 48, fail432 (1584 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C34 : ∀ t : Fin 48, fail432 (1632 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432C35 : ∀ t : Fin 48, fail432 (1680 + t.val) := by
  unfold fail432
  decide +kernel

private theorem small432 (n : ℕ) (hn : n ≤ 1727) : fail432 n := by
  let b : Fin 36 := ⟨n / 48, by omega⟩; let t : Fin 48 := Fin.ofNat 48 n;
  have h : ∀ b : Fin 36, fail432 (48 * b.val + t.val) := by
    intro b; fin_cases b
    · exact small432C0 t
    · exact small432C1 t
    · exact small432C2 t
    · exact small432C3 t
    · exact small432C4 t
    · exact small432C5 t
    · exact small432C6 t
    · exact small432C7 t
    · exact small432C8 t
    · exact small432C9 t
    · exact small432C10 t
    · exact small432C11 t
    · exact small432C12 t
    · exact small432C13 t
    · exact small432C14 t
    · exact small432C15 t
    · exact small432C16 t
    · exact small432C17 t
    · exact small432C18 t
    · exact small432C19 t
    · exact small432C20 t
    · exact small432C21 t
    · exact small432C22 t
    · exact small432C23 t
    · exact small432C24 t
    · exact small432C25 t
    · exact small432C26 t
    · exact small432C27 t
    · exact small432C28 t
    · exact small432C29 t
    · exact small432C30 t
    · exact small432C31 t
    · exact small432C32 t
    · exact small432C33 t
    · exact small432C34 t
    · exact small432C35 t
  have e : 48 * b.val + t.val = n := by change 48 * (n / 48) + n % 48 = n; omega
  exact e ▸ h b

private theorem min432 : ∀ p : ℕ, 0 < p → periodC 432 p → 1728 ≤ p := by
  intro p hp h; by_contra hn
  rcases small432 p (by omega) with hz | ⟨hne, hw⟩
  · omega
  · exact hne (h ⟨wit432 p, hw⟩)

private def shift432 (n : ℕ) : Prop :=
  test 432 ((n + 1728) % 1728) = test 432 n

private theorem pass432C0 : ∀ t : Fin 96, shift432 (0 + t.val) := by
  unfold shift432
  decide +kernel

private theorem pass432C1 : ∀ t : Fin 96, shift432 (96 + t.val) := by
  unfold shift432
  decide +kernel

private theorem pass432C2 : ∀ t : Fin 96, shift432 (192 + t.val) := by
  unfold shift432
  decide +kernel

private theorem pass432C3 : ∀ t : Fin 96, shift432 (288 + t.val) := by
  unfold shift432
  decide +kernel

private theorem pass432C4 : ∀ t : Fin 96, shift432 (384 + t.val) := by
  unfold shift432
  decide +kernel

private theorem pass432C5 : ∀ t : Fin 96, shift432 (480 + t.val) := by
  unfold shift432
  decide +kernel

private theorem pass432C6 : ∀ t : Fin 96, shift432 (576 + t.val) := by
  unfold shift432
  decide +kernel

private theorem pass432C7 : ∀ t : Fin 96, shift432 (672 + t.val) := by
  unfold shift432
  decide +kernel

private theorem pass432C8 : ∀ t : Fin 96, shift432 (768 + t.val) := by
  unfold shift432
  decide +kernel

private theorem pass432C9 : ∀ t : Fin 96, shift432 (864 + t.val) := by
  unfold shift432
  decide +kernel

private theorem pass432C10 : ∀ t : Fin 96, shift432 (960 + t.val) := by
  unfold shift432
  decide +kernel

private theorem pass432C11 : ∀ t : Fin 96, shift432 (1056 + t.val) := by
  unfold shift432
  decide +kernel

private theorem pass432C12 : ∀ t : Fin 96, shift432 (1152 + t.val) := by
  unfold shift432
  decide +kernel

private theorem pass432C13 : ∀ t : Fin 96, shift432 (1248 + t.val) := by
  unfold shift432
  decide +kernel

private theorem pass432C14 : ∀ t : Fin 96, shift432 (1344 + t.val) := by
  unfold shift432
  decide +kernel

private theorem pass432C15 : ∀ t : Fin 96, shift432 (1440 + t.val) := by
  unfold shift432
  decide +kernel

private theorem pass432C16 : ∀ t : Fin 96, shift432 (1536 + t.val) := by
  unfold shift432
  decide +kernel

private theorem pass432C17 : ∀ t : Fin 96, shift432 (1632 + t.val) := by
  unfold shift432
  decide +kernel

private theorem pass432 (n : ℕ) (hn : n ≤ 1727) : shift432 n := by
  let b : Fin 18 := ⟨n / 96, by omega⟩; let t : Fin 96 := Fin.ofNat 96 n;
  have h : ∀ b : Fin 18, shift432 (96 * b.val + t.val) := by
    intro b; fin_cases b
    · exact pass432C0 t
    · exact pass432C1 t
    · exact pass432C2 t
    · exact pass432C3 t
    · exact pass432C4 t
    · exact pass432C5 t
    · exact pass432C6 t
    · exact pass432C7 t
    · exact pass432C8 t
    · exact pass432C9 t
    · exact pass432C10 t
    · exact pass432C11 t
    · exact pass432C12 t
    · exact pass432C13 t
    · exact pass432C14 t
    · exact pass432C15 t
    · exact pass432C16 t
    · exact pass432C17 t
  have e : 96 * b.val + t.val = n := by change 96 * (n / 96) + n % 96 = n; omega
  exact e ▸ h b

/-- **Determine the least cyclic divisibility periods of the eighth unitary moment factor**

Take the eighth unitary moment factor $U_N=\prod_{j=1}^{N}(j-1)!(j+7)!/(j+3)!^2$ on the finite
cycle with representatives $0\le N < 1728$. It is an integer: $\prod_{a,b=1}^4(N+a+b-1)$ is
divisible by $870912000$, with quotient $U_N$. The empty product is one.

Divisibility by $16$, $27$ and $432$ has least positive cyclic period $64$, $27$ and $1728$,
respectively, and holds at $702$, $832$ and $338$ of the representatives. Adding a cyclic
period modulo 1728 preserves the test at every representative. For $16$ the classes modulo
$64$ are $4,10,11,12,13,14,20,26,27,28,29,30,36,42,43,44,45,46,52,57,58,59,60,61,62,63$. For
$27$ the classes modulo $27$ are $4,5,6,13,14,15,20,21,22,23,24,25,26$. For $432$ the test
holds exactly when both conditions hold.

Source: Kannan Soundararajan, [*The distribution of values of zeta and L-functions*](https://arxiv.org/pdf/2112.03389#page=24)
§5, (5.5)–(5.7), p. 24, finite gamma product for the unitary characteristic-polynomial moment,
arXiv:2112.03389v1, 6 December 2021. The rectangle form, its integrality, the divisibility
classes, counts and least cyclic periods are derived here. -/
public theorem least_cyclic_divisibility_periods_of_the_eighth_unitary_moment_factor :
    let raw (n : ℕ) : ℕ :=
      (n + 1) ^ 1 * (n + 2) ^ 2 * (n + 3) ^ 3 * (n + 4) ^ 4 * (n + 5) ^ 3 * (n + 6) ^ 2 *
        (n + 7) ^ 1
    let u (n : ℕ) : ℕ := raw n / 870912000
    let factTerm (j : ℕ) : ℚ :=
      ((j.factorial : ℚ) * ((j + 8).factorial : ℚ)) / ((j + 4).factorial : ℚ) ^ 2
    let a16 : List ℕ :=
      [4, 10, 11, 12, 13, 14, 20, 26, 27, 28, 29, 30, 36, 42, 43, 44, 45, 46, 52, 57, 58, 59,
        60, 61, 62, 63]
    let a27 : List ℕ := [4, 5, 6, 13, 14, 15, 20, 21, 22, 23, 24, 25, 26]
    let test (m n : ℕ) : Bool := decide (u n % m = 0)
    let periodC (m p : ℕ) : Prop := ∀ n : Fin 1728, test m ((n.val + p) % 1728) = test m n.val
    (∀ n : Fin 1728,
        (∏ j ∈ Finset.range n, factTerm j) = (u n : ℚ) ∧ raw n % 870912000 = 0 ∧
          (test 16 n = true ↔ n.val % 64 ∈ a16) ∧
            (test 27 n = true ↔ n.val % 27 ∈ a27) ∧
              (test 432 n = true ↔ n.val % 64 ∈ a16 ∧ n.val % 27 ∈ a27)) ∧
      ((List.range 1728).countP (test 16) = 702 ∧
          periodC 16 64 ∧ ∀ t : ℕ, 0 < t → periodC 16 t → 64 ≤ t) ∧
        ((List.range 1728).countP (test 27) = 832 ∧
            periodC 27 27 ∧ ∀ t : ℕ, 0 < t → periodC 27 t → 27 ≤ t) ∧
          ((List.range 1728).countP (test 432) = 338 ∧
            periodC 432 1728 ∧ ∀ t : ℕ, 0 < t → periodC 432 t → 1728 ≤ t) := by
  intro raw u factTerm a16 a27 test periodC
  refine ⟨fun n ↦ ⟨valueC n, condC n (by omega)⟩, ?_, ?_, ?_⟩
  · exact ⟨by decide +kernel, fun n ↦ pass16 n (by omega), min16⟩
  · exact ⟨by decide +kernel, fun n ↦ pass27 n (by omega), min27⟩
  · exact ⟨by decide +kernel, fun n ↦ pass432 n (by omega), min432⟩

end MetaMathlibExt
