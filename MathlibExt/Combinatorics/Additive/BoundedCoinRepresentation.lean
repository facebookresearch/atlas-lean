/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.PiLex
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Representations by coins with few large multiplicities

Let `a 0, …, a n` be positive integers. If `t = ∑ a i * x i` for some natural `x`, then `t` also has
such a representation `y` with `∏_{i ≥ 1} (y i + 1) ≤ a 0`. Among the representations, the vectors
`(y 1, …, y n)` in a box of size `> a 0` contain two with equal sum modulo `a 0`, and the difference
can be moved to the `a 0` coin.

## Main results

* `Nat.exists_sum_mul_eq_prod_succ_le`
-/

@[expose] public section

open Finset

namespace Nat

/-- If `0 < a i` for all `i` and `∑ i, a i * x i = t`, there is `y` with `∑ i, a i * y i = t` and
`∏ i : Fin n, (y i.succ + 1) ≤ a 0`. -/
theorem exists_sum_mul_eq_prod_succ_le {n : ℕ} (a : Fin (n + 1) → ℕ) (t : ℕ)
    (ha0 : 0 < a 0)
    (hpos : ∀ i, 0 < a i)
    (x : Fin (n + 1) → ℕ)
    (hx : ∑ i, a i * x i = t) :
    ∃ y : Fin (n + 1) → ℕ,
      (∑ i, a i * y i = t) ∧
      (∏ i : Fin n, (y (Fin.succ i) + 1) ≤ a 0) := by
  classical
  have bound_of_sol : ∀ y : Fin (n+1) → ℕ, (∑ i, a i * y i = t) → ∀ i, y i ≤ t := by
    intro y hy i
    have h2 : a i * y i ≤ ∑ j, a j * y j :=
      single_le_sum (f := fun j => a j * y j) (fun j _ => Nat.zero_le _) (mem_univ i)
    have h3 : y i ≤ a i * y i := Nat.le_mul_of_pos_left _ (hpos i)
    omega
  let sols := (Fintype.piFinset (fun _ : Fin (n+1) => range (t + 1))).filter
    (fun y => ∑ i, a i * y i = t)
  have mem_sols_iff : ∀ y, y ∈ sols ↔ (∑ i, a i * y i = t) := by
    intro y; simp only [sols, mem_filter, Fintype.mem_piFinset, mem_range]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun i => Nat.lt_succ_of_le (bound_of_sol y h i), h⟩⟩
  have hx_in : x ∈ sols := (mem_sols_iff x).mpr hx
  obtain ⟨y, hy_in, hy_max⟩ := exists_max_image sols
    (fun g => (toLex g : Lex (Fin (n+1) → ℕ))) ⟨x, hx_in⟩
  have hy_eq : ∑ i, a i * y i = t := (mem_sols_iff y).mp hy_in
  refine ⟨y, hy_eq, ?_⟩
  by_contra hprod
  push Not at hprod
  have hcard : (range (a 0)).card <
      (Fintype.piFinset (fun i : Fin n => range (y (Fin.succ i) + 1))).card := by
    simp only [card_range, Fintype.card_piFinset]; exact hprod
  obtain ⟨z₁, hz₁, z₂, hz₂, hne, hfeq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (fun z _ => mem_range.mpr (Nat.mod_lt (∑ i : Fin n, a (Fin.succ i) * z i) ha0))
  have hz₁b : ∀ i : Fin n, z₁ i ≤ y (Fin.succ i) := by
    intro i; have := Fintype.mem_piFinset.mp hz₁ i; simp at this; omega
  have hz₂b : ∀ i : Fin n, z₂ i ≤ y (Fin.succ i) := by
    intro i; have := Fintype.mem_piFinset.mp hz₂ i; simp at this; omega
  change (∑ i : Fin n, a (Fin.succ i) * z₁ i) % a 0 =
         (∑ i : Fin n, a (Fin.succ i) * z₂ i) % a 0 at hfeq
  suffices key : ∀ (p q : Fin n → ℕ),
      (∀ i, p i ≤ y (Fin.succ i)) → (∀ i, q i ≤ y (Fin.succ i)) →
      p ≠ q →
      (∑ i : Fin n, a (Fin.succ i) * p i) % a 0 = (∑ i : Fin n, a (Fin.succ i) * q i) % a 0 →
      ∑ i : Fin n, a (Fin.succ i) * p i ≥ ∑ i : Fin n, a (Fin.succ i) * q i →
      False by
    rcases le_total (∑ i : Fin n, a (Fin.succ i) * z₁ i) (∑ i : Fin n, a (Fin.succ i) * z₂
        i) with h | h
    · exact key z₂ z₁ hz₂b hz₁b (Ne.symm hne) hfeq.symm h
    · exact key z₁ z₂ hz₁b hz₂b hne hfeq h
  intro p q hpb hqb hpq hmod hge
  set Sp := ∑ i : Fin n, a (Fin.succ i) * p i
  set Sq := ∑ i : Fin n, a (Fin.succ i) * q i
  have hdvd : a 0 ∣ (Sp - Sq) :=
    (Nat.modEq_iff_dvd' hge).mp (show Sq % a 0 = Sp % a 0 from hmod.symm)
  obtain ⟨k, hk⟩ := hdvd
  have hSp_eq : Sp = a 0 * k + Sq := Nat.eq_add_of_sub_eq hge hk
  have mk_sol_eq : ∀ (r s : Fin n → ℕ) (m : ℕ),
      (∀ i, r i ≤ y (Fin.succ i)) → (∀ i, s i ≤ y (Fin.succ i)) →
      (∑ i : Fin n, a (Fin.succ i) * r i) = a 0 * m + (∑ i : Fin n, a (Fin.succ i) * s i) →
      ∑ i : Fin (n+1), a i *
        (Fin.cons (y 0 + m) (fun (i : Fin n) => y (Fin.succ i) - r i + s i) : Fin (n+1) →
            ℕ) i = t := by
    intro r s m hrb hsb hm_eq
    have pw : ∀ i : Fin n,
        a (Fin.succ i) * (y (Fin.succ i) - r i + s i) + a (Fin.succ i) * r i =
        a (Fin.succ i) * y (Fin.succ i) + a (Fin.succ i) * s i := by
      intro i; nlinarith [hrb i, Nat.sub_add_cancel (hrb i)]
    have sum_id :
        (∑ i : Fin n, a (Fin.succ i) * (y (Fin.succ i) - r i + s i)) +
        (∑ i : Fin n, a (Fin.succ i) * r i) =
        (∑ i : Fin n, a (Fin.succ i) * y (Fin.succ i)) +
        (∑ i : Fin n, a (Fin.succ i) * s i) := by
      have h1 : ∑ i ∈ Finset.univ, (a (Fin.succ i) * (y (Fin.succ i) - r i + s i) + a (Fin.succ i)
          * r i) =
          ∑ i ∈ Finset.univ, (a (Fin.succ i) * y (Fin.succ i) + a (Fin.succ i) * s i) :=
        Finset.sum_congr rfl (fun i _ => pw i)
      have h2 := Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin n)))
        (f := fun i => a (Fin.succ i) * (y (Fin.succ i) - r i + s i))
        (g := fun i => a (Fin.succ i) * r i)
      have h3 := Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin n)))
        (f := fun i => a (Fin.succ i) * y (Fin.succ i))
        (g := fun i => a (Fin.succ i) * s i)
      linarith
    have hw_d : ∑ i : Fin (n+1), a i *
        (Fin.cons (y 0 + m) (fun (i : Fin n) => y (Fin.succ i) - r i + s i) : Fin (n+1) → ℕ) i =
        a 0 * (y 0 + m) + ∑ i : Fin n, a (Fin.succ i) * (y (Fin.succ i) - r i + s i) := by
      rw [Fin.sum_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ]
    have hy_d : t = a 0 * y 0 + ∑ i : Fin n, a (Fin.succ i) * y (Fin.succ i) := by
      have := Fin.sum_univ_succ (fun i => a i * y i)
      linarith
    rw [hw_d]; nlinarith [sum_id, hm_eq, hy_d]
  have mk_lex_lt : ∀ (r s : Fin n → ℕ) (m : ℕ),
      (∀ i, r i ≤ y (Fin.succ i)) → (∀ i, s i ≤ y (Fin.succ i)) →
      (m > 0 ∨ (m = 0 ∧ ∃ j₀ : Fin n, s j₀ > r j₀ ∧ ∀ i : Fin n, i < j₀ → r i = s i)) →
      toLex y < toLex (Fin.cons (y 0 + m) (fun (i : Fin n) => y (Fin.succ i) - r i + s i) : Fin
          (n+1) → ℕ) := by
    intro r s m hrb hsb hor
    change Pi.Lex (· < ·) (· < ·) y
      (Fin.cons (y 0 + m) (fun (i : Fin n) => y (Fin.succ i) - r i + s i) : Fin (n+1) → ℕ)
    rcases hor with hm_pos | ⟨hm_zero, j₀, hj₀_gt, hj₀_first⟩
    · refine ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), ?_⟩
      change y 0 < (Fin.cons (y 0 + m) (fun (i : Fin n) => y (Fin.succ i) - r i + s i) : Fin (n+1)
          → ℕ) 0
      simp [Fin.cons_zero]; omega
    · subst hm_zero
      refine ⟨Fin.succ j₀, fun i hi => ?_, ?_⟩
      · have hi_val : i.val < j₀.val + 1 := hi
        rcases i with ⟨iv, hiv⟩
        rcases iv with _ | iv'
        · change y ⟨0, hiv⟩ = (Fin.cons (y 0 + 0) (fun (i : Fin n) => y (Fin.succ i) - r i + s i) :
            Fin (n+1) → ℕ) ⟨0, hiv⟩
          simp [Fin.cons_zero]
        · change y ⟨iv' + 1, hiv⟩ = (Fin.cons (y 0 + 0) (fun (i : Fin n) => y (Fin.succ i) - r i +
            s i) : Fin (n+1) → ℕ) ⟨iv' + 1, hiv⟩
          have hfin_eq : (⟨iv' + 1, hiv⟩ : Fin (n+1)) = Fin.succ ⟨iv', Nat.lt_of_succ_lt_succ
              hiv⟩ := by
            ext; simp [Fin.succ]
          have hcons : (Fin.cons (y 0 + 0) (fun (i : Fin n) => y (Fin.succ i) - r i + s i) : Fin
              (n+1) → ℕ) ⟨iv' + 1, hiv⟩ =
              y (Fin.succ ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩) - r ⟨iv', Nat.lt_of_succ_lt_succ
                  hiv⟩ + s ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ := by
            simp [Fin.cons]
          rw [hcons, show y ⟨iv' + 1, hiv⟩ = y (Fin.succ ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩) from by
              rw [← hfin_eq]]
          have hlt : (⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ : Fin n) < j₀ := by
            change iv' < j₀.val
            change iv' + 1 < j₀.val + 1 at hi_val
            omega
          have heq := hj₀_first _ hlt
          have hr := hrb ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩
          omega
      · change y (Fin.succ j₀) < (Fin.cons (y 0 + 0) (fun (i : Fin n) => y (Fin.succ i) - r i + s
          i) : Fin (n+1) → ℕ) (Fin.succ j₀)
        simp [Fin.cons_succ]
        have := hrb j₀; omega
  exfalso
  rcases k.eq_zero_or_pos with hk0 | hk_pos
  · subst hk0; simp at hSp_eq
    have hne_fun : ∃ j : Fin n, p j ≠ q j := Function.ne_iff.mp hpq
    have hexists_lt : ∃ j : Fin n, p j < q j := by
      by_contra hall; push Not at hall
      have heq : p = q := by
        ext i; by_contra hne
        have hlt : q i < p i := lt_of_le_of_ne (hall i) (Ne.symm hne)
        have : Sq < Sp := sum_lt_sum (fun j _ => Nat.mul_le_mul_left _ (hall j))
          ⟨i, mem_univ _, Nat.mul_lt_mul_of_pos_left hlt (hpos _)⟩
        omega
      exact hpq heq
    set diffset := (univ : Finset (Fin n)).filter (fun i => p i ≠ q i)
    have hdiff_ne : diffset.Nonempty := by
      simp only [diffset, filter_nonempty_iff]; exact ⟨_, mem_univ _, hne_fun.choose_spec⟩
    set j₀ := diffset.min' hdiff_ne
    have hj₀_diff : p j₀ ≠ q j₀ := by
      have := min'_mem diffset hdiff_ne; simp only [diffset, ne_eq, Finset.mem_filter,
          Finset.mem_univ, true_and] at this; exact this
    have hj₀_first : ∀ i : Fin n, i < j₀ → p i = q i := by
      intro i hi; by_contra h_ne
      exact absurd (min'_le diffset i (by simp [diffset, h_ne])) (not_le.mpr hi)
    rcases lt_or_gt_of_ne hj₀_diff with hlt_j | hgt_j
    · have hw_in : (Fin.cons (y 0 + 0) (fun (i : Fin n) => y (Fin.succ i) - p i + q i) : Fin (n+1)
        → ℕ) ∈ sols :=
        (mem_sols_iff _).mpr (mk_sol_eq p q 0 hpb hqb (by omega))
      have hlex := mk_lex_lt p q 0 hpb hqb (Or.inr ⟨rfl, j₀, hlt_j, hj₀_first⟩)
      exact absurd (hy_max _ hw_in) (not_le.mpr hlex)
    · have hw_in : (Fin.cons (y 0 + 0) (fun (i : Fin n) => y (Fin.succ i) - q i + p i) : Fin (n+1)
        → ℕ) ∈ sols :=
        (mem_sols_iff _).mpr (mk_sol_eq q p 0 hqb hpb (by omega))
      have hlex := mk_lex_lt q p 0 hqb hpb (Or.inr ⟨rfl, j₀, hgt_j, fun i hi => (hj₀_first i
          hi).symm⟩)
      exact absurd (hy_max _ hw_in) (not_le.mpr hlex)
  · have hw_in : (Fin.cons (y 0 + k) (fun (i : Fin n) => y (Fin.succ i) - p i + q i) : Fin (n+1) →
      ℕ) ∈ sols :=
      (mem_sols_iff _).mpr (mk_sol_eq p q k hpb hqb hSp_eq)
    have hlex := mk_lex_lt p q k hpb hqb (Or.inl hk_pos)
    exact absurd (hy_max _ hw_in) (not_le.mpr hlex)

end Nat
