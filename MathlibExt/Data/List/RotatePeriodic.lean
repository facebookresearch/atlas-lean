/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Rotate
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Tactic.Linarith

/-!
# Lists fixed by a nontrivial rotation

A nonempty list is fixed by a rotation by `d` with `0 < d < l.length` if and only if it is a
concatenation of `k ≥ 2` copies of a nonempty block. For the forward direction, `l` is fixed by
rotation by `g = gcd d l.length`, so `l` is `g`-periodic and equals `l.length / g` copies of
`l.take g`.

## Main results

* `List.exists_rotate_eq_self_iff_eq_flatten_replicate`: the characterisation.
-/

@[expose] public section

namespace List

private lemma rotate_mul_eq {α : Type*} (l : List α) (d : Nat) (h : l.rotate d = l) (m : Nat) :
    l.rotate (d * m) = l := by
  induction m with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, ← List.rotate_rotate, ih, h]

private lemma rotate_mod_of_rotate {α : Type*} (l : List α) (a b : Nat)
    (hra : l.rotate a = l) (hrb : l.rotate b = l) : l.rotate (a % b) = l := by
  by_cases hb : b = 0
  · simp [hb, hra]
  · have key := rotate_mul_eq l b hrb (a / b)
    have : l.rotate (b * (a / b) + a % b) = l := by
      rw [show b * (a / b) + a % b = a from Nat.div_add_mod a b]
      exact hra
    rw [← List.rotate_rotate, key] at this
    exact this

private lemma rotate_gcd_eq {α : Type*} (l : List α) (a b : Nat)
    (hra : l.rotate a = l) (hrb : l.rotate b = l) : l.rotate (Nat.gcd a b) = l := by
  induction a, b using Nat.gcd.induction with
  | H0 b => simpa using hrb
  | H1 a b ha ih =>
    rw [Nat.gcd_rec]
    exact ih (rotate_mod_of_rotate l b a hrb hra) hra

private lemma getElem_sub_of_rotate {α : Type*} (l : List α) (g : Nat)
    (hrot : l.rotate g = l)
    (i : Nat) (hi : i < l.length) (hig : g ≤ i) :
    l[i] = l[i - g]'(by omega) := by
  have h1 := List.getElem_rotate l g (i - g) (by simp; omega)
  simp [hrot] at h1
  convert h1.symm using 1
  congr 1
  rw [Nat.sub_add_cancel hig, Nat.mod_eq_of_lt hi]

private lemma periodic_getElem {α : Type*} (l : List α) (g : Nat)
    (hg : 0 < g) (hgle : g ≤ l.length) (hrot : l.rotate g = l)
    (i : Nat) (hi : i < l.length) :
    l[i] = l[i % g]'((Nat.mod_lt i hg).trans_le hgle) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hig : i < g
    · congr 1; exact (Nat.mod_eq_of_lt hig).symm
    · have hig' : g ≤ i := by omega
      have hsub : i - g < i := by omega
      have hsub2 : i - g < l.length := by omega
      have h1 : l[i] = l[i - g]'(by omega) := getElem_sub_of_rotate l g hrot i hi hig'
      have h2 : l[i - g]'(by omega) = l[(i - g) % g]'((Nat.mod_lt _ hg).trans_le hgle) :=
        ih (i - g) hsub hsub2
      have h3 : (i - g) % g = i % g := by
        have := Nat.mod_eq_sub_mod hig'; omega
      rw [h1, h2]; congr 1

private lemma getElem_flatten_replicate {α : Type*} (x : List α) (k : Nat)
    (hx : 0 < x.length) (i : Nat) (hi : i < (List.replicate k x).flatten.length) :
    (List.replicate k x).flatten[i] = x[i % x.length]'(Nat.mod_lt i hx) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ n ih =>
    simp only [replicate_succ, flatten_cons, length_append, length_flatten, map_replicate,
      sum_replicate, smul_eq_mul] at hi ⊢
    by_cases hix : i < x.length
    · rw [List.getElem_append_left hix]
      congr 1; exact (Nat.mod_eq_of_lt hix).symm
    · have hix' : x.length ≤ i := by omega
      rw [List.getElem_append_right (by omega)]
      have hlen : (List.replicate n x).flatten.length = n * x.length := by
        simp [List.length_flatten, List.map_replicate]
      have hi' : i - x.length < (List.replicate n x).flatten.length := by
        rw [hlen]; omega
      rw [ih (i - x.length) hi']
      congr 1
      have := Nat.mod_eq_sub_mod hix'
      omega

/-- A nonempty list is fixed by a rotation by some `d` with `0 < d < l.length` if and only if it is
the concatenation of `k ≥ 2` copies of a nonempty list `x`. -/
theorem exists_rotate_eq_self_iff_eq_flatten_replicate {α : Type*} (l : List α)
    (hl : 0 < l.length) :
    (∃ d : ℕ, 0 < d ∧ d < l.length ∧ l.rotate d = l) ↔
      ∃ (x : List α) (k : ℕ), 0 < x.length ∧ 2 ≤ k ∧ l = (List.replicate k x).flatten := by
  constructor
  · rintro ⟨d, hd_pos, hd_lt, hrot⟩
    set g := Nat.gcd d l.length with hg_def
    have hrot_g : l.rotate g = l :=
      rotate_gcd_eq l d l.length hrot (List.rotate_length l)
    have hg_pos : 0 < g :=
      Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (by omega))
    have hg_dvd : g ∣ l.length := Nat.gcd_dvd_right d l.length
    have hg_le : g ≤ l.length := Nat.le_of_dvd hl hg_dvd
    have hg_lt : g < l.length := by
      calc g ≤ d := Nat.gcd_le_left l.length (by omega)
        _ < l.length := hd_lt
    set k := l.length / g
    set x := l.take g
    have hx_len : x.length = g := by
      simp [x, List.length_take, Nat.min_eq_left hg_le]
    have hk_ge : 2 ≤ k := by
      have hkg : k * g = l.length := Nat.div_mul_cancel hg_dvd
      nlinarith
    refine ⟨x, k, by rw [hx_len]; exact hg_pos, hk_ge, ?_⟩
    apply List.ext_getElem
    · simp only [k, x, List.length_flatten, List.map_replicate, List.length_take,
        Nat.min_eq_left hg_le, List.sum_replicate]
      rw [smul_eq_mul, Nat.div_mul_cancel hg_dvd]
    · intro i hi1 hi2
      have hflen : (List.replicate k x).flatten.length = l.length := by
        simp only [k, x, List.length_flatten, List.map_replicate, List.length_take,
          Nat.min_eq_left hg_le, List.sum_replicate]
        rw [smul_eq_mul, Nat.div_mul_cancel hg_dvd]
      have hi2' : i < (List.replicate k x).flatten.length := by omega
      rw [getElem_flatten_replicate x k (by rw [hx_len]; exact hg_pos) i hi2']
      rw [periodic_getElem l g hg_pos hg_le hrot_g i hi1]
      simp only [x, hx_len, List.getElem_take]
  · rintro ⟨x, k, hx, hk, heq⟩
    refine ⟨x.length, hx, ?_, ?_⟩
    · subst heq
      simp only [length_flatten, map_replicate, sum_replicate, smul_eq_mul]
      nlinarith
    · subst heq
      have hk1 : k = 1 + (k - 1) := by omega
      conv_lhs => rw [hk1, List.replicate_add, List.flatten_append, List.replicate_one,
          List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [List.rotate_eq_drop_append_take (by simp)]
      simp only [drop_left', take_left']
      conv_rhs => rw [show k = (k - 1) + 1 from by omega, List.replicate_add, List.flatten_append,
          List.replicate_one, List.flatten_cons, List.flatten_nil, List.append_nil]

end List
