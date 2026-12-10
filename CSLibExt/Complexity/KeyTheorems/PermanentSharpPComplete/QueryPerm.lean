/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.GridGlue
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The permanent of an encoded grid matrix

`permBody` is the value of the permanent function on a bitstring (a verbatim copy of the body of
the function of the statement). On the query of a grid matrix it is the permanent of the 0-1
matrix of the grid rule (`permBody_query`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete

open Grid

/-- **Permanent of an encoded 0-1 matrix** (the body of the permanent function). -/
noncomputable def permBody (x : List Bool) : ℕ :=
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := ℕ × List ℕ) x with
  | some (n, entries) =>
    if entries.length = n * n ∧ ∀ e ∈ entries, e ≤ 1 then
      (Finset.univ : Finset (Equiv.Perm (Fin n))).sum (fun σ =>
        (Finset.univ : Finset (Fin n)).prod
          (fun i => entries.getD (i.val * n + (σ i).val) 0))
    else 0
  | none => 0

theorem permBody_query (g : GridRule) (φ : Cslib.Complexity.DenseSAT.CNF) (m V k : ℕ) :
    permBody (g.query φ m V k) =
      ∑ σ : Equiv.Perm (Fin (g.size m V k)), ∏ i : Fin (g.size m V k),
        (if g.entry φ m V k i (σ i) then 1 else 0) := by
  set N := g.size m V k
  have hlen : (g.entries φ m V k).length = N * N := by simp [GridRule.entries, N]
  have hle : ∀ e ∈ g.entries φ m V k, e ≤ 1 := by
    intro e he
    simp only [GridRule.entries, List.mem_map] at he
    obtain ⟨t, -, rfl⟩ := he
    split_ifs <;> omega
  simp only [permBody, GridRule.query, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  split_ifs with hc
  swap
  · exact absurd ⟨hlen, hle⟩ hc
  refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ => ?_
  have hi := i.isLt
  have hj := (σ i).isLt
  have hlt : i.val * N + (σ i).val < N * N := by
    calc i.val * N + (σ i).val < i.val * N + N := by omega
      _ = (i.val + 1) * N := by rw [Nat.succ_mul]
      _ ≤ N * N := Nat.mul_le_mul_right _ hi
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hlt)]
  simp only [GridRule.entries, List.getElem_map, List.getElem_range]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete
