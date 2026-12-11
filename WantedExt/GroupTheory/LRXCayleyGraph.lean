/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Fin
public import WantedExt.GraphTheory.AMR11Problem33Wanted

/-!
# The LRX Cayley graph of the symmetric group

For `n ≥ 2`, the transposition `(1 2)`, the `n`-cycle `(1 2 … n)` and its inverse form a
generating set of the symmetric group `S_n` that is closed under inverses and avoids the
identity, so they are the generating set of a regular Cayley graph on `S_n`. With the points
`1, …, n` written as `0, …, n - 1` in `Fin n`, the three permutations are `swap 0 1`,
`finRotate n` and its inverse.

This construction lives in `WantedExt` because the structure it instantiates,
`RegularCayleyGraph`, is a `WantedExt` declaration.
-/

@[expose] public section

namespace WantedExt.GroupTheory.LRXCayleyGraph

open Equiv MathlibExt.GraphTheory.AMR11Problem33Wanted.AMR11Q33

/-- **LRX cycle-plus-transposition Cayley graph of the symmetric group.** Let `n ≥ 2` and write
the points `1, …, n` of `S_n` as `0, …, n - 1` in `Fin n`. The transposition `X = (1 2)` is
`swap 0 1`, the `n`-cycle `L = (1 2 … n)` is `finRotate n`, which sends `i` to `i + 1` modulo
`n`, and `R = L⁻¹ = (1 n n-1 … 2)` is its inverse. The set `S_LRX = {X, L, R}` is closed under
inverses, does not contain the identity, and generates `S_n`: every permutation is the product
of a finite list of elements of `S_LRX`. It has `1` element when `n = 2`, where `L = R = X`, and
`3` elements when `n ≥ 3`. The LRX Cayley graph is the regular Cayley graph on `S_n` with
generating set `S_LRX`.

Source: P. Diaconis and L. Saloff-Coste, *Comparison techniques for random walk on finite
groups*, Ann. Probab. 21(4) (1993), 2131–2156, §1, (1.1), p. 2131, and §3, Example 1, p. 2139,
for the symmetric generating set of the transposition `(1, 2)`, the `n`-cycle `(1, 2, …, n)`
and its inverse; their set `E` also contains the identity. That `S_LRX` avoids the identity, and
its number of elements, are derived here. -/
def lrxCayleyGraph (n : ℕ) (hn : 2 ≤ n) :
    RegularCayleyGraph (Perm (Fin n)) (if n = 2 then 1 else 3) where
  gen := {swap ⟨0, by omega⟩ ⟨1, by omega⟩, finRotate n, (finRotate n)⁻¹}
  symm_mem := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl | rfl
    · exact Or.inl (swap_inv _ _)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (inv_inv _))
  one_not_mem := by
    have hL : finRotate n ≠ 1 := (isCycle_finRotate_of_le hn).ne_one
    have hX : swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ≠ 1 := by
      rw [Ne, Perm.one_def, swap_eq_refl_iff, Fin.mk.injEq]
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hX.symm, hL.symm, (inv_ne_one.mpr hL).symm⟩
  connected := by
    intro g
    have hcl := Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le hn)
      (support_finRotate_of_le hn) ⟨0, by omega⟩
    have h01 : finRotate n ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact Fin.ext (by rw [coe_finRotate_of_ne_last (by simp [Fin.ext_iff]; omega)])
    rw [h01] at hcl
    have hg : g ∈ (Subgroup.closure ({finRotate n, swap ⟨0, by omega⟩ ⟨1, by omega⟩} :
        Set (Perm (Fin n)))).toSubmonoid := by
      rw [Subgroup.mem_toSubmonoid, hcl]
      exact Subgroup.mem_top g
    rw [Subgroup.closure_toSubmonoid] at hg
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hg
    refine ⟨l, fun s hs => ?_, rfl⟩
    have := hl s hs
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_inv] at this
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases this with (rfl | rfl) | (h | h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (inv_eq_iff_eq_inv.mp h))
    · exact Or.inl ((inv_eq_iff_eq_inv.mp h).trans (swap_inv _ _))
  regular := by
    split_ifs with h2
    · subst h2
      decide +revert
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have hL0 : finRotate (m + 3) ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
        Fin.ext (by rw [coe_finRotate_of_ne_last (by simp [Fin.ext_iff])])
      have hL1 : finRotate (m + 3) ⟨1, by omega⟩ = ⟨2, by omega⟩ :=
        Fin.ext (by rw [coe_finRotate_of_ne_last (by simp [Fin.ext_iff])])
      have hLR : finRotate (m + 3) ∉ ({(finRotate (m + 3))⁻¹} : Finset (Perm (Fin (m + 3)))) := by
        rw [Finset.mem_singleton]
        intro h
        have h' := congrArg (fun σ : Perm (Fin (m + 3)) => σ (finRotate (m + 3) ⟨0, by omega⟩)) h
        simp only [Perm.coe_inv, hL0, hL1] at h'
        simp [Fin.ext_iff] at h'
      have hX : swap (⟨0, by omega⟩ : Fin (m + 3)) ⟨1, by omega⟩ ∉
          ({finRotate (m + 3), (finRotate (m + 3))⁻¹} : Finset (Perm (Fin (m + 3)))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · intro h
          have h' := congrArg (fun σ : Perm (Fin (m + 3)) => σ ⟨1, by omega⟩) h
          simp only [swap_apply_right, hL1] at h'
          simp [Fin.ext_iff] at h'
        · intro h
          have h' := congrArg
            (fun σ : Perm (Fin (m + 3)) => finRotate (m + 3) (σ ⟨0, by omega⟩)) h
          simp only [swap_apply_left, hL1, Perm.coe_inv, Equiv.apply_symm_apply] at h'
          simp [Fin.ext_iff] at h'
      rw [Finset.card_insert_of_notMem hX, Finset.card_insert_of_notMem hLR,
        Finset.card_singleton]

end WantedExt.GroupTheory.LRXCayleyGraph
