/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestBlockMetricTransport

@[expose] public section

/-! # Two splits of the position breakpoint permutation

For an arrangement `A` of `Fin (n+1)` fixing the anchor `0` (values at positions), the
breakpoint permutation `R⁻¹ * (A⁻¹ * R * A)` sends a position to the position just before the
successor of its value, where `R` is the reference rotation. When `A` is not the identity, two
crossing transpositions at positions `i < j ≤ k < l` each split one of its cycles.
-/

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm MetaMathlibExt

section Counting

variable {α : Type*} [Fintype α] [DecidableEq α]

/- Two transpositions lower the number of moves by at most two. -/
lemma moveCount_le_swap_mul_swap_mul (Y : Perm α) {i k j l : α} (hik : i ≠ k) (hjl : j ≠ l) :
    moveCount Y ≤ moveCount (swap j l * (swap i k * Y)) + 2 := by
  have h₁ := cycleQuotientCount_le_swap_mul_add_one ⟨j, l, hjl, rfl⟩ (swap j l * (swap i k * Y))
  rw [swap_mul_self_mul] at h₁
  have h₂ := cycleQuotientCount_le_swap_mul_add_one ⟨i, k, hik, rfl⟩ (swap i k * Y)
  rw [swap_mul_self_mul] at h₂
  have h₃ := cycleQuotientCount_le_card (swap j l * (swap i k * Y))
  unfold moveCount
  omega

/- Two successive splits lower the number of moves by exactly two. -/
lemma moveCount_swap_mul_swap_mul_add_two (Y : Perm α) {i k j l : α} (hik : i ≠ k)
    (hjl : j ≠ l) (h₁ : Y.SameCycle i k) (h₂ : (swap i k * Y).SameCycle j l) :
    moveCount (swap j l * (swap i k * Y)) + 2 = moveCount Y := by
  have e₁ := cycleQuotientCount_swap_mul_of_sameCycle hik h₁
  have e₂ := cycleQuotientCount_swap_mul_of_sameCycle hjl h₂
  have h₃ := cycleQuotientCount_le_card (swap j l * (swap i k * Y))
  unfold moveCount
  omega

end Counting

section Split

variable {n : ℕ}

/- At position `t`, the position just before the one holding the successor of the value at
`t`. It is the identity exactly for the sorted arrangement. -/
abbrev breakpointPerm (A : Perm (Fin (n + 1))) : Perm (Fin (n + 1)) :=
  (finRotate (n + 1))⁻¹ * (A⁻¹ * finRotate (n + 1) * A)

@[deprecated "Use `coe_finRotate_of_ne_last`." (since := "2026-12-15")]
lemma finRotate_val_of_lt (x : Fin (n + 1)) (hx : x.val < n) :
    (finRotate (n + 1) x).val = x.val + 1 :=
  coe_finRotate_of_ne_last (Fin.ne_of_lt hx)

@[deprecated "Use `finRotate_of_lt`." (since := "2026-12-15")]
lemma finRotate_mk {t : ℕ} (ht : t < n) :
    finRotate (n + 1) ⟨t, by omega⟩ = ⟨t + 1, by omega⟩ :=
  finRotate_of_lt ht

lemma finRotate_inv_mk {t : ℕ} (ht : t < n) :
    (finRotate (n + 1))⁻¹ ⟨t + 1, by omega⟩ = ⟨t, by omega⟩ :=
  Perm.inv_eq_iff_eq.mpr (finRotate_of_lt ht).symm

/- A non-identity arrangement fixing the anchor has crossing positions `i < j ≤ k < l` whose
two transpositions split a cycle of the breakpoint permutation one after the other. The first
pair joins the last sorted position to the position before the first misplaced value. -/
lemma exists_breakpointPerm_split (A : Perm (Fin (n + 1))) (hA0 : A 0 = 0) (hA : A ≠ 1) :
    ∃ i j k l : Fin (n + 1), i < j ∧ j ≤ k ∧ k < l ∧
      (breakpointPerm A).SameCycle i k ∧ (swap i k * breakpointPerm A).SameCycle j l := by
  classical
  have hex : ∃ t : ℕ, ∃ h : t < n + 1, A ⟨t, h⟩ ≠ ⟨t, h⟩ := by
    by_contra hno
    push Not at hno
    exact hA (Equiv.ext fun x => hno x.val x.isLt)
  obtain ⟨m, hmeq⟩ : ∃ m, Nat.find hex = m := ⟨_, rfl⟩
  have hspec := Nat.find_spec hex
  rw [hmeq] at hspec
  obtain ⟨hm, hAm⟩ := hspec
  have hbelow (t : ℕ) (ht : t < m) : A ⟨t, by omega⟩ = ⟨t, by omega⟩ := by
    have h := Nat.find_min hex (show t < Nat.find hex by omega)
    push Not at h
    exact h _
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hAm (by rw [show (⟨0, hm⟩ : Fin (n + 1)) = 0 from Fin.ext (by simp)]; exact hA0)
  -- `i` is the last sorted position and `P` holds the first misplaced value `m`.
  let i : Fin (n + 1) := ⟨m - 1, by omega⟩
  let M : Fin (n + 1) := ⟨m, hm⟩
  have hAi : A i = i := hbelow (m - 1) (by omega)
  have hRi : finRotate (n + 1) i = M := Fin.ext (by
    rw [coe_finRotate_of_ne_last (Fin.ne_of_lt (by change m - 1 < n; omega))]
    change m - 1 + 1 = m
    omega)
  obtain ⟨P, hP⟩ : ∃ P, A⁻¹ M = P := ⟨_, rfl⟩
  have hAP : A P = M := by rw [← hP]; simp
  have hPm : m < P.val := by
    by_contra hle
    rcases Nat.lt_or_eq_of_le (show P.val ≤ m by omega) with hlt | heq
    · have h : A P = P := hbelow P.val hlt
      have hv := congrArg Fin.val (h.symm.trans hAP)
      change P.val = m at hv
      omega
    · have hPM : P = M := Fin.ext heq
      exact hAm (by have h := hAP; rw [hPM] at h; exact h)
  let k : Fin (n + 1) := ⟨P.val - 1, by omega⟩
  have hkv : k.val = P.val - 1 := rfl
  have hRk : finRotate (n + 1) k = P := Fin.ext (by
    rw [coe_finRotate_of_ne_last (Fin.ne_of_val_ne (by rw [Fin.val_last]; have := P.isLt; omega))]
    omega)
  have hYi : breakpointPerm A i = k := by
    simp only [breakpointPerm, Perm.mul_apply, hAi, hRi, hP]
    exact Perm.inv_eq_iff_eq.mpr hRk.symm
  have hYfix (t : ℕ) (ht : t + 1 < m) :
      breakpointPerm A ⟨t, by omega⟩ = ⟨t, by omega⟩ := by
    have h₁ : A ⟨t, by omega⟩ = ⟨t, by omega⟩ := hbelow t (by omega)
    have h₂ : A⁻¹ ⟨t + 1, by omega⟩ = ⟨t + 1, by omega⟩ :=
      Perm.inv_eq_iff_eq.mpr (hbelow (t + 1) ht).symm
    simp only [breakpointPerm, Perm.mul_apply, h₁, finRotate_of_lt (n := n) (k := t) (by omega), h₂,
      finRotate_inv_mk (n := n) (t := t) (by omega)]
  -- After the first split, every position up to `i` is fixed.
  have hY1fix (x : Fin (n + 1)) (hx : x.val ≤ m - 1) : (swap i k * breakpointPerm A) x = x := by
    rw [Perm.mul_apply]
    by_cases hxi : x = i
    · rw [hxi, hYi, swap_apply_right]
    · have hxv : x.val + 1 < m := by
        have : x.val ≠ m - 1 := fun e => hxi (Fin.ext e)
        omega
      have hx' : breakpointPerm A x = x := hYfix x.val hxv
      rw [hx', swap_apply_of_ne_of_ne hxi (fun e => by
        have := congrArg Fin.val e
        rw [hkv] at this
        omega)]
  -- Some position of the window `[m, k]` leaves it after the first split.
  have hjump : ∃ j : Fin (n + 1), (m ≤ j.val ∧ j.val ≤ k.val) ∧
      ¬ (m ≤ ((swap i k * breakpointPerm A) j).val ∧
        ((swap i k * breakpointPerm A) j).val ≤ k.val) := by
    by_contra hno
    push Not at hno
    let G := A⁻¹ * finRotate (n + 1) * A
    have hG (x : Fin (n + 1)) :
        G x = finRotate (n + 1) (swap i k ((swap i k * breakpointPerm A) x)) := by
      simp [G, breakpointPerm, Perm.mul_apply, swap_apply_self]
    have hGS (x : Fin (n + 1)) (hx : m ≤ x.val ∧ x.val ≤ k.val) :
        m ≤ (G x).val ∧ (G x).val ≤ k.val := by
      obtain ⟨hu₁, hu₂⟩ := hno x hx
      rw [hG]
      set u := (swap i k * breakpointPerm A) x
      by_cases huk : u = k
      · rw [huk, swap_apply_right, hRi]
        change m ≤ m ∧ m ≤ P.val - 1
        omega
      · have hui : u ≠ i := fun e => by
          have := congrArg Fin.val e
          change u.val = m - 1 at this
          omega
        have huk' : u.val < k.val := by
          have : u.val ≠ k.val := fun e => huk (Fin.ext e)
          omega
        rw [swap_apply_of_ne_of_ne hui huk, coe_finRotate_of_ne_last (Fin.ne_of_val_ne (by
          rw [Fin.val_last]
          have := P.isLt
          omega))]
        omega
    have hpow (t : ℕ) : m ≤ ((G ^ t) k).val ∧ ((G ^ t) k).val ≤ k.val := by
      induction t with
      | zero =>
        rw [pow_zero, Perm.one_apply, hkv]
        omega
      | succ t ih =>
        rw [pow_succ', Perm.mul_apply]
        exact hGS _ ih
    have hfull : G.IsCycleOn Set.univ := by
      have h := (finRotate_isCycleOn_univ (n + 1)).conj (g := A⁻¹)
      rwa [inv_inv, Set.image_univ_of_surjective (A⁻¹).surjective] at h
    obtain ⟨t, ht⟩ := (hfull.2 (Set.mem_univ k) (Set.mem_univ 0)).exists_nat_pow_eq
    have h := (hpow t).1
    rw [ht, Fin.val_zero] at h
    omega
  obtain ⟨j, hj, hl⟩ := hjump
  obtain ⟨l, hlj⟩ : ∃ l, (swap i k * breakpointPerm A) j = l := ⟨_, rfl⟩
  rw [hlj] at hl
  have hkl : k.val < l.val := by
    by_contra hle
    have hfix := hY1fix l (by omega)
    have hjl : j = l := (swap i k * breakpointPerm A).injective (hlj.trans hfix.symm)
    rw [hjl] at hj
    exact hl hj
  refine ⟨i, j, k, l, ?_, ?_, ?_, ⟨1, ?_⟩, ⟨1, ?_⟩⟩
  · rw [Fin.lt_def]
    change m - 1 < j.val
    omega
  · rw [Fin.le_def]
    exact hj.2
  · rw [Fin.lt_def]
    exact hkl
  · rw [zpow_one]
    exact hYi
  · rw [zpow_one]
    exact hlj

end Split

end Cslib.Complexity.PermutationConsensus.ClosestSearch
