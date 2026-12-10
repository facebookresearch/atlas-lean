/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.GridXor
public import Mathlib.Data.ZMod.Basic

/-!
# From the permanent over `ZMod (2 ^ k)` to the entry sum of the grid rule
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets

open Grid Cslib.Complexity.DenseSAT

/-- The number of slots of a clause holding a literal, as a sum over the slot positions. -/
theorem countP_isSome_eq_sum (c : List (Option Bool)) :
    c.countP Option.isSome =
      ∑ s ∈ Finset.range c.length, if (c.getD s none).isSome then 1 else 0 := by
  induction c with
  | nil => simp
  | cons a c ih =>
    rw [List.countP_cons, List.length_cons, Finset.sum_range_succ', ih]
    simp only [List.getD_cons_succ, List.getD_cons_zero]

/-- The number of literal slots of `φ`, as a sum over the clause positions. -/
theorem numLits_eq_sum (φ : CNF) :
    numLits φ = ∑ r ∈ Finset.range φ.length, (φ.getD r []).countP Option.isSome := by
  induction φ with
  | nil => simp [numLits]
  | cons c φ ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← ih]
    simp only [numLits, List.map_cons, List.sum_cons]
    omega

/-- The literal cells are as many as the literal slots. -/
theorem card_litCells (φ : CNF) (V : ℕ) (hV : ∀ c ∈ φ, c.length = V) :
    (litCells φ V).card = numLits φ := by
  rw [numLits_eq_sum, litCells, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := Finset.mem_range.mp hr
  have hlen : (φ.getD r []).length = V := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr', Option.getD_some]
    exact hV _ (List.getElem_mem hr')
  rw [countP_isSome_eq_sum, hlen]
  rfl

/-- **The entry sum of the grid rule modulo `2 ^ k`** is determined by the permanent of the
structured grid matrix over `ZMod (2 ^ k)`. -/
theorem entrySum_mod_eq (φ : CNF) (m V k n : ℕ)
    (h : pm (gridMat φ m V k : Matrix _ _ (ZMod (2 ^ k))) = (n : ZMod (2 ^ k))) :
    (∑ σ : Equiv.Perm (Fin (valiantRule.size m V k)),
      ∏ i : Fin (valiantRule.size m V k),
        (if valiantRule.entry φ m V k i (σ i) then 1 else 0)) % 2 ^ k = n % 2 ^ k := by
  let M : Matrix (Fin (valiantRule.size m V k)) (Fin (valiantRule.size m V k)) (ZMod (2 ^ k)) :=
    Matrix.of fun i j => if valiantRule.entry φ m V k i j then 1 else 0
  have hM : (gridMat φ m V k : Matrix _ _ (ZMod (2 ^ k))) =
      M.submatrix (vtxEquiv m V k) (vtxEquiv m V k) := by
    ext x y
    simp only [gridMat, M, Matrix.of_apply, Matrix.submatrix_apply, entry_vtxEquiv]
  rw [hM, pm_reindex] at h
  rw [← ZMod.natCast_eq_natCast_iff', ← h]
  simp only [pm, M, Matrix.of_apply, Nat.cast_sum, Nat.cast_prod, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets
