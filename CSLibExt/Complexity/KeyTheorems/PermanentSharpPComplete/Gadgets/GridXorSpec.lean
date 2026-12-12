/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.GridXor

/-!
# The exclusive-or specification of the grid gadgets

After the ladders are eliminated, the offsets `3, …, 6` of every literal cell carry
`xorGadget`, with ports `xorU → g 0`, `g 3 → xorU'`, `xorV → g 3` and `g 0 → xorV'`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets

open Grid Cslib.Complexity.DenseSAT

variable {R : Type*} [CommRing R]

theorem gridLv_inl (φ : CNF) {m V k : ℕ} (o : (Fin (m + 1) × Fin (V + 1)) × Fin 2)
    (r : Fin (m + 1)) (s : Fin (V + 1)) (i : Fin 9) :
    gridLv φ o ((r, s, .inl i) : Vtx m V k) = none := by
  unfold gridLv; split_ifs <;> rfl

/-- Entries of `gridInt` between fixed vertices: the entry from `(r, s, inl i)` to
`(r', s', inl i')` is that of `gridMat`, plus $2^k - 1$ when cell $(r, s)$ holds a literal,
$(r', s') = (r, s)$ and $(i, i')$ is $(4, 6)$ or $(5, 4)$. -/
theorem gridInt_inl (φ : CNF) {m V k : ℕ} (r r' : Fin (m + 1)) (s s' : Fin (V + 1))
    (i i' : Fin 9) :
    (gridInt φ m V k : Matrix _ _ R) (r, s, .inl i) (r', s', .inl i') =
      (gridMat φ m V k : Matrix _ _ R) (r, s, .inl i) (r', s', .inl i') +
        (if (cellSlot φ r s).isSome ∧ r' = r ∧ s' = s ∧
          ((i = 4 ∧ i' = 6) ∨ (i = 5 ∧ i' = 4)) then (2 : R) ^ k - 1 else 0) := by
  simp only [gridInt, ladderFamilyResult, Matrix.of_apply, gridLv_inl, Option.isSome_none,
    Bool.false_eq_true, or_self, and_false, exists_const, ite_false]
  congr 1
  rw [gridLadders, Finset.sum_filter, Fintype.sum_prod_type,
    Finset.sum_eq_single (r, s)]
  · rw [Fin.sum_univ_two]
    simp only [gridLp, gridLq, Prod.mk.injEq, Sum.inl.injEq, true_and]
    by_cases hl : (cellSlot φ ↑r ↑s).isSome = true
    · simp only [hl, true_and, ↓reduceIte]
      fin_cases i <;> fin_cases i' <;> simp
    · simp [hl]
  · intro c _ hc
    refine Finset.sum_eq_zero fun e _ => ?_
    split_ifs with h1 h2
    · simp only [gridLp, Prod.mk.injEq] at h2
      exact absurd (Prod.ext h2.1.1.symm h2.1.2.1.symm) hc
    · rfl
    · rfl
  · simp

theorem gridLadders_isolated_iff (φ : CNF) {m V k : ℕ} (r : Fin (m + 1)) (s : Fin (V + 1))
    (ℓ : Fin 4) (j : Fin k) :
    (∃ o ∈ gridLadders φ m V, (gridLv φ o ((r, s, .inr (ℓ, j)) : Vtx m V k)).isSome) ↔
      (cellSlot φ r s).isSome := by
  constructor
  · rintro ⟨o, -, h⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨h1, h2, h3, -⟩ := gridLv_eq_some φ hp
    simp only at h1 h2
    rwa [h1, h2]
  · intro h
    refine ⟨((r, s), ⟨ℓ / 2, by omega⟩), by simpa [gridLadders] using h, ?_⟩
    simp only [gridLv, h, and_self, ↓reduceIte]
    split_ifs with h1 h2
    · rfl
    · rfl
    · omega

/-- Entries of `gridInt` into a ladder offset: the entry from `(r, s, inl i)` to
`(r', s', inr (ℓ, j))` is $0$ when cell $(r', s')$ holds a literal, and that of `gridMat`
otherwise. -/
theorem gridInt_inl_inr (φ : CNF) {m V k : ℕ} (r r' : Fin (m + 1)) (s s' : Fin (V + 1))
    (i : Fin 9) (ℓ : Fin 4) (j : Fin k) :
    (gridInt φ m V k : Matrix _ _ R) (r, s, .inl i) (r', s', .inr (ℓ, j)) =
      if (cellSlot φ r' s').isSome then 0
      else (gridMat φ m V k : Matrix _ _ R) (r, s, .inl i) (r', s', .inr (ℓ, j)) := by
  simp only [gridInt, ladderFamilyResult, Matrix.of_apply, gridLv_inl, Option.isSome_none,
    Bool.false_eq_true, false_or]
  have key := gridLadders_isolated_iff φ r' s' ℓ j
  by_cases h : (cellSlot φ r' s').isSome = true
  · rw [ite_eq_left (by simpa using key.2 h), ite_eq_left h]
    simp
  · rw [ite_eq_right (fun h' => h (key.1 (by simpa using h'))), ite_eq_right h,
      Finset.sum_eq_zero, add_zero]
    intro o _
    simp [gridLq]

/-- Entries of `gridInt` out of a ladder offset: the entry from `(r', s', inr (ℓ, j))` to
`(r, s, inl i)` is $0$ when cell $(r', s')$ holds a literal, and that of `gridMat` otherwise. -/
theorem gridInt_inr_inl (φ : CNF) {m V k : ℕ} (r r' : Fin (m + 1)) (s s' : Fin (V + 1))
    (i : Fin 9) (ℓ : Fin 4) (j : Fin k) :
    (gridInt φ m V k : Matrix _ _ R) (r', s', .inr (ℓ, j)) (r, s, .inl i) =
      if (cellSlot φ r' s').isSome then 0
      else (gridMat φ m V k : Matrix _ _ R) (r', s', .inr (ℓ, j)) (r, s, .inl i) := by
  simp only [gridInt, ladderFamilyResult, Matrix.of_apply, gridLv_inl, Option.isSome_none,
    Bool.false_eq_true, or_false]
  have key := gridLadders_isolated_iff φ r' s' ℓ j
  by_cases h : (cellSlot φ r' s').isSome = true
  · rw [ite_eq_left (by simpa using key.2 h), ite_eq_left h]
    simp
  · rw [ite_eq_right (fun h' => h (key.1 (by simpa using h'))), ite_eq_right h,
      Finset.sum_eq_zero, add_zero]
    intro o _
    simp [gridLp]

section CellSpec

variable (φ : CNF) {m V k : ℕ} (r : Fin (m + 1)) (s : Fin (V + 1)) (b : Bool)

/-- Vertex $a$ of the exclusive-or gadget of cell $(r, s)$: fixed vertex $3 + a$. -/
abbrev cellG (a : Fin 4) : Vtx m V k := (r, s, .inl ⟨3 + a, by omega⟩)

set_option linter.flexible false in
set_option maxHeartbeats 4000000 in
-- The case analysis runs over the offsets of the target and the gadget vertices.
theorem cell_out (hr : (r : ℕ) ≠ 0) (hs : (s : ℕ) ≠ 0) (hb : cellSlot φ r s = some b)
    (a : Fin 4) (j : Vtx m V k) (hj : ∀ a', cellG r s a' ≠ j) :
    (gridInt φ m V k : Matrix _ _ R) (cellG r s a) j =
      (if a = 0 ∧ j = (r, s, .inl (if b then 1 else 2)) then 1 else 0) +
        (if a = 3 ∧ j = (r, s, .inl 0) then 1 else 0) := by
  obtain ⟨r', s', o'⟩ := j
  rcases o' with i' | ⟨ℓ, j'⟩
  · rw [gridInt_inl]
    fin_cases a <;> fin_cases i' <;> cases b <;>
      simp [gridMat, vadj, valRule, edgeRule, selfLoop, activeKind, offKind, offIdx, hb,
        Fin.val_inj] <;>
      (intro h1 h2; subst h1 h2
       first | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim | exact (hj 2 rfl).elim |
         exact (hj 3 rfl).elim)
  · have hne1 : ((r', s', .inr (ℓ, j')) : Vtx m V k) ≠ (r, s, .inl (if b then 1 else 2)) := by
      simp
    have hne2 : ((r', s', .inr (ℓ, j')) : Vtx m V k) ≠ (r, s, .inl 0) := by simp
    simp only [gridInt_inl_inr, hne1, hne2, and_false, ↓reduceIte, add_zero]
    by_cases h : (cellSlot φ r' s').isSome = true
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      fin_cases a <;> fin_cases ℓ <;>
        simp [gridMat, vadj, valRule, edgeRule, selfLoop, activeKind, offKind, offIdx, hb,
          Fin.val_inj] <;>
        (intro h1 h2; subst h1 h2; simp [hb] at h)

end CellSpec

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets
