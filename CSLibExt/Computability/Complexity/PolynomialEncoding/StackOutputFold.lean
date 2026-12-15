/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackScanFamily
public import Mathlib.Data.Fin.VecNotation

/-!
# Fold over a physical range with one write-only output

Copy the supplied fuel, expose the current canonical and unary indices to
the row program, and collect its output. On success the fuel and scratch
are restored and only the designated output has changed.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function Computability MetaMathlibExt StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- Use the original physical fuel and private slots as in the preserving scan.
def outputFoldScanSlots (k : Fin 6 ↪ K) : Fin 5 ↪ K :=
  (⟨![0, 1, 2, 3, 4], by decide⟩ : Fin 5 ↪ Fin 6).trans k

/-- **Expected store at row `i` of the output fold, including its current output.**

Source: derived here. -/
def outputFoldStore (k : Fin 6 ↪ K) (S : Store K) (i : ℕ) (out : List Bool) : Store K :=
  update (reusedScanStore (outputFoldScanSlots k) S i) (k 5) out

/-- **Apply a row once per physical position, leaving only its aggregate output.**

Source: derived here. -/
noncomputable def foldKeepingFuel (k : Fin 6 ↪ K) (row : Program K Unit) : Program K Unit :=
  bind (copy (k 0) (k 1) (k 4)) fun _ =>
    bind (counterFold (reusedScanCounters (outputFoldScanSlots k)) row) fun _ =>
      bind (clear (k 2)) fun _ => clear (k 3)

/-- **The actual time charged to one fuel-preserving output fold.**

Source: derived here. -/
def outputFoldCost (n perRow : ℕ) : ℕ :=
  2 * n + 2 + ((n + 1) * (perRow + 2 * n + 6) + (n + 1 + (n + 1)))

private theorem output_index_length {i n : ℕ} (h : i ≤ n) : (encodeNat i).length ≤ n := by
  rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
  exact h.trans_lt (Nat.lt_pow_self (by decide : 1 < 2))

open Classical in
/-- **Actual bounded fold of rows that update only the designated output.** No upper bound on
the output is required by the control loop; each row's own time is charged separately.

Source: derived here. -/
theorem foldKeepingFuel_run (k : Fin 6 ↪ K) (row : Program K Unit) (S : Store K)
    (n perRow : ℕ) (words : ℕ → List Bool) (h0 : (S (k 0)).length = n)
    (he : ∀ i : Fin 6, 1 ≤ i.val → i.val ≤ 4 → S (k i) = []) (hw : words 0 = S (k 5))
    (hRows : ∀ i < n, Works row perRow (outputFoldStore k S i (words i))
      (some ((), update (outputFoldStore k S i (words i)) (k 5) (words (i + 1))))) :
    Works (foldKeepingFuel k row) (outputFoldCost n perRow) S
      (some ((), update S (k 5) (words n))) := by
  let G := outputFoldScanSlots k
  let F := reusedScanCounters G
  let T := update S (k 1) (S (k 0))
  let U (i : ℕ) := outputFoldStore k S i (words i)
  let P := copy (k 0) (k 1) (k 4)
  let Q := counterFold F row
  let cleanup : Program K Unit := bind (clear (k 2)) fun _ => clear (k 3)
  have h1 := he 1 (by decide) (by decide)
  have h2 := he 2 (by decide) (by decide)
  have h3 := he 3 (by decide) (by decide)
  have h4 := he 4 (by decide) (by decide)
  have hp := copy_run (k 0) (k 1) (k 4) (k.injective.ne (by decide))
    (k.injective.ne (by decide)) (k.injective.ne (by decide)) S h4
  have hP : Works P (2 * n + 2) S (some ((), T)) := by
    simpa only [h0, h1, List.append_nil] using hp
  have hT {i : Fin 6} (hi : i ≠ 1) : T (k i) = S (k i) := update_of_ne (k.injective.ne hi) _ _
  have hU (i : ℕ) : U i = update (counterStore F T 0 i) (k 5) (words i) := rfl
  have hBase : U 0 = T := by
    rw [hU, counterStore_zero F T 0 (show T (F 1) = [] from (hT (by decide)).trans h2), hw]
    rw [← show T (k 5) = S (k 5) from hT (by decide), update_eq_self]
  have hAt (i : ℕ) (j : Fin 6) (hj : j ≠ 5) : U i (k j) =
      if k j = G 3 then List.replicate i true ++ S (k j) else
      if k j = G 2 then encodeNat i else
      if k j = G 1 then (S (G 0)).drop i else S (k j) := by
    change update (reusedScanStore G S i) (k 5) (words i) (k j) = _
    rw [update_of_ne (k.injective.ne hj), reusedScanStore_apply]
  have hF (i : ℕ) : U i (F 0) = (S (k 0)).drop i := by
    change U i (k 1) = _
    have h := hAt i 1 (by decide)
    change U i (k 1) = (if k 1 = k 3 then _ else if k 1 = k 2 then _ else
      if k 1 = k 1 then (S (k 0)).drop i else _) at h
    simpa only [ite_eq_right (k.injective.ne (by decide : (1 : Fin 6) ≠ 3)),
      ite_eq_right (k.injective.ne (by decide : (1 : Fin 6) ≠ 2)), ite_true] using h
  have hB (i : ℕ) : U i (F 1) = encodeNat i := by
    change U i (k 2) = _
    have h := hAt i 2 (by decide)
    change U i (k 2) = (if k 2 = k 3 then _ else if k 2 = k 2 then _ else _) at h
    simpa only [ite_eq_right (k.injective.ne (by decide : (2 : Fin 6) ≠ 3)), ite_true] using h
  have hTmp (i : ℕ) : U i (F 3) = [] := by
    change U i (k 4) = _
    have h := hAt i 4 (by decide)
    change U i (k 4) = (if k 4 = k 3 then _ else if k 4 = k 2 then _ else
      if k 4 = k 1 then _ else S (k 4)) at h
    simpa only [ite_eq_right (k.injective.ne (by decide : (4 : Fin 6) ≠ 3)),
      ite_eq_right (k.injective.ne (by decide : (4 : Fin 6) ≠ 2)),
      ite_eq_right (k.injective.ne (by decide : (4 : Fin 6) ≠ 1)), h4] using h
  have hStop : U n (F 0) = [] := by rw [hF, ← h0, List.drop_length]
  have hLive (i : ℕ) (hi : i < n) : U i (F 0) ≠ [] := by
    intro H
    have hl := congrArg List.length H
    rw [hF, List.length_drop, h0, List.length_nil] at hl
    omega
  have hj0 : k 5 ≠ F 0 := k.injective.ne (by decide : (5 : Fin 6) ≠ 1)
  have hj1 : k 5 ≠ F 1 := k.injective.ne (by decide : (5 : Fin 6) ≠ 2)
  have hj2 : k 5 ≠ F 2 := k.injective.ne (by decide : (5 : Fin 6) ≠ 3)
  have hj3 : k 5 ≠ F 3 := k.injective.ne (by decide : (5 : Fin 6) ≠ 4)
  have hStep (i : ℕ) (hi : i < n) :
      CounterFoldRow F row (U i) (U (i + 1)) (0 + i) n perRow true := by
    let V := update (U i) (k 5) (words (i + 1))
    change ∃ Z, Works row perRow (U i) (some ((), Z)) ∧
      Z (F 1) = encodeNat (0 + i) ∧ Z (F 3) = [] ∧ (Z (F 1)).length ≤ n ∧
      counterStore F Z (0 + i) 1 = U (i + 1)
    have hV1 : V (F 1) = encodeNat i := (update_of_ne hj1.symm _ _).trans (hB i)
    have hV3 : V (F 3) = [] := (update_of_ne hj3.symm _ _).trans (hTmp i)
    refine ⟨V, hRows i hi, by rwa [Nat.zero_add], hV3, by rw [hV1]; exact output_index_length hi.le,
      ?_⟩
    have hV : V = update (counterStore F T 0 i) (k 5) (words (i + 1)) := by
      unfold V
      rw [hU, update_idem]
    rw [hV, counterStore_update_else F _ _ _ _ _ hj0 hj1 hj2, counterStore_succ, hU]
  have hQraw := counterFold_run F row U n 0 n perRow (fun _ => true) hStop hLive hStep
  rw [hBase] at hQraw
  have hQ : Works Q ((n + 1) * (perRow + 2 * n + 6)) T (some ((), U n)) := by
    simpa only [true_implies, imp_true_iff, forall_const, ite_true] using hQraw
  let Z := update (U n) (k 2) []
  have hZ3 : Z (k 3) = List.replicate n true := by
    have hd : Z (k 3) = U n (k 3) := update_of_ne (k.injective.ne (by decide : (3 : Fin 6) ≠ 2)) _ _
    rw [hd]
    have h := hAt n 3 (by decide)
    change U n (k 3) = (if k 3 = k 3 then _ else _) at h
    simpa only [ite_true, h3, List.append_nil] using h
  have hEnd : update Z (k 3) [] = update S (k 5) (words n) := by
    funext j
    by_cases h₃ : j = k 3
    · subst j
      simp only [update_self, update_of_ne (k.injective.ne (by decide : (3 : Fin 6) ≠ 5)), h3]
    by_cases h₂ : j = k 2
    · subst j
      simp only [Z, update_self, update_of_ne h₃,
        update_of_ne (k.injective.ne (by decide : (2 : Fin 6) ≠ 5)), h2]
    simp only [Z, update_of_ne h₃, update_of_ne h₂, hU]
    by_cases h₅ : j = k 5
    · subst j
      simp only [update_self]
    simp only [update_of_ne h₅]
    change update (setTwo T (k 1) (k 2) ((T (k 1)).drop n) (encodeNat (0 + n)))
      (k 3) (List.replicate n true ++ T (k 3)) j = S j
    by_cases h₁ : j = k 1
    · subst j
      have hd : (T (k 1)).drop n = [] := by
        have hT1 : T (k 1) = S (k 0) := update_self _ _ _
        rw [hT1, ← h0, List.drop_length]
      simp only [setTwo, update_of_ne h₂, update_of_ne h₃, update_self, hd, h1]
    simp only [T, setTwo, update_of_ne h₁, update_of_ne h₂, update_of_ne h₃]
  have hClearB := clear_run (k 2) (U n)
  rw [show U n (k 2) = encodeNat n from hB n] at hClearB
  have hClearU := clear_run (k 3) Z
  rw [hZ3, List.length_replicate, hEnd] at hClearU
  have hCleanup : Works cleanup (n + 1 + (n + 1)) (U n)
      (some ((), update S (k 5) (words n))) :=
    bind_some (q := fun _ : Unit => clear (k 3))
      (hClearB.mono (Nat.add_le_add_right (output_index_length (Nat.le_refl n)) 1)) hClearU
  exact bind_some (q := fun _ : Unit => bind Q fun _ => cleanup) hP
    (bind_some (q := fun _ : Unit => cleanup) hQ hCleanup)

/-- **Describe the exact contents of one stack during the output fold.**

Source: derived here. -/
theorem outputFoldStore_apply (k : Fin 6 ↪ K) (S : Store K) (i : ℕ) (out : List Bool) (j : K) :
    outputFoldStore k S i out j = if j = k 5 then out else
      if j = k 3 then List.replicate i true ++ S j else
      if j = k 2 then encodeNat i else
      if j = k 1 then (S (k 0)).drop i else S j := by
  by_cases h : j = k 5
  · subst j
    simp only [outputFoldStore, update_self, ite_true]
  · simp only [outputFoldStore, update_of_ne h, ite_eq_right h, reusedScanStore_apply]
    rfl

/-- **The output fold leaves all slots outside its changed workspace untouched.**

Source: derived here. -/
theorem outputFoldStore_same (k : Fin 6 ↪ K) (S : Store K) (i : ℕ) (out : List Bool) (j : K)
    (h₁ : j ≠ k 1) (h₂ : j ≠ k 2) (h₃ : j ≠ k 3) (h₅ : j ≠ k 5) :
    outputFoldStore k S i out j = S j := by
  simp only [outputFoldStore_apply, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃,
    ite_eq_right h₅]

/-- **The current row has its canonical binary index in slot 2.**

Source: derived here. -/
theorem outputFoldStore_binary (k : Fin 6 ↪ K) (S : Store K) (i : ℕ) (out : List Bool) :
    outputFoldStore k S i out (k 2) = encodeNat i := by
  simp only [outputFoldStore_apply, ite_eq_right (k.injective.ne (by decide : (2 : Fin 6) ≠ 5)),
    ite_eq_right (k.injective.ne (by decide : (2 : Fin 6) ≠ 3)), ite_true]

/-- **With initially empty unary scratch, slot 3 has one bit per preceding row.**

Source: derived here. -/
theorem outputFoldStore_unary (k : Fin 6 ↪ K) (S : Store K) (i : ℕ) (out : List Bool)
    (h : S (k 3) = []) : (outputFoldStore k S i out (k 3)).length = i := by
  simp only [outputFoldStore_apply, ite_eq_right (k.injective.ne (by decide : (3 : Fin 6) ≠ 5)),
    ite_true, h, List.append_nil, List.length_replicate]

end Cslib.Complexity.PolynomialEncoding.StackWords
