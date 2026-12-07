/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Three translates in a prime cyclic group

This file proves Theorem 1.3 of Jacob Fox, Sammy Luo, Huy Tuan Pham, and Yunkun Zhou,
*Small subsets with large sumset: Beyond the Cauchy-Davenport bound*, arXiv:2210.07196v1.
The proof is copied from the FormalizedPapers formalization of that theorem. It uses Fourier
rectification and counts overlaps of separated blocks.

## Main result

* `ZMod.exists_subset_card_le_three_with_large_sumset`
-/

open Finset
open scoped Pointwise BigOperators ComplexConjugate

namespace ZMod

private lemma card_nsmul_polynomial {G : Type*} [AddCommGroup G] [DecidableEq G]
    (F : Finset G) (m : ℕ) : (m • F).card ≤ (m + 1) ^ F.card := by
  let u : (F → Fin (m + 1)) → G := fun f => ∑ a : F, (f a).val • (a : G)
  have hsub : m • F ⊆ Finset.univ.image u := by
    intro x hx
    obtain ⟨f, rfl⟩ := Finset.mem_nsmul.mp hx
    let c : F → Fin (m + 1) := fun a =>
      ⟨(Finset.univ.filter fun i : Fin m => f i = a).card,
        Nat.lt_succ_of_le (by simpa using
          (Finset.card_filter_le (Finset.univ : Finset (Fin m))
            (fun i => f i = a)))⟩
    refine Finset.mem_image.mpr ⟨c, Finset.mem_univ _, ?_⟩
    dsimp [u, c]
    rw [List.sum_ofFn]
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := f) (fun _ _ => Finset.mem_univ _) (fun i => (f i : G))]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_congr rfl (fun i hi => congrArg Subtype.val (Finset.mem_filter.mp hi).2)]
    simp
  calc
    (m • F).card ≤ (Finset.univ.image u).card := Finset.card_le_card hsub
    _ ≤ Fintype.card (F → Fin (m + 1)) := Finset.card_image_le
    _ = (m + 1) ^ F.card := by simp

private lemma iterated_cover {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S F : Finset G) (h : S + S ⊆ F + S) (m : ℕ) :
    (m + 1) • S ⊆ m • F + S := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      (m + 1 + 1) • S = (m + 1) • S + S := by rw [add_nsmul, one_nsmul]
      _ ⊆ (m • F + S) + S := Finset.add_subset_add_right ih
      _ = m • F + (S + S) := add_assoc _ _ _
      _ ⊆ m • F + (F + S) := Finset.add_subset_add_left h
      _ = (m + 1) • F + S := by rw [add_nsmul, one_nsmul, add_assoc]

private lemma cardinal_growth {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S F : Finset G) (h : S + S ⊆ F + S) (m : ℕ) :
    ((m + 1) • S).card ≤ (m + 1) ^ F.card * S.card := by
  calc
    ((m + 1) • S).card ≤ (m • F + S).card := Finset.card_le_card (iterated_cover S F h m)
    _ ≤ (m • F).card * S.card := Finset.card_add_le
    _ ≤ (m + 1) ^ F.card * S.card := Nat.mul_le_mul_right _ (card_nsmul_polynomial F m)

private noncomputable def fourierSum {p : ℕ} [NeZero p] {X : Type*} [Fintype X]
    (f : X → ZMod p) (r : ZMod p) : ℂ :=
  ∑ x, ZMod.stdAddChar (r * f x)

private lemma character_orthogonality {p : ℕ} [NeZero p] (a : ZMod p) :
    (∑ r : ZMod p, ZMod.stdAddChar (r * a)) = if a = 0 then (p : ℂ) else 0 := by
  by_cases ha : a = 0
  · simp [ha, ZMod.card]
  · rw [ite_eq_right_iff.mpr (fun h => (ha h).elim)]
    simpa [mul_comm] using AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p ha)

private lemma fourierSum_zero {p : ℕ} [NeZero p] {X : Type*} [Fintype X]
    (f : X → ZMod p) : fourierSum f 0 = Fintype.card X := by
  simp [fourierSum]

private lemma fourierSum_sq {p : ℕ} [NeZero p] {X : Type*} [Fintype X]
    (f : X → ZMod p) (r : ZMod p) :
    (‖fourierSum f r‖ ^ 2 : ℂ) =
      ∑ x, ∑ y, ZMod.stdAddChar (r * (f x - f y)) := by
  rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  simp only [fourierSum, map_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  rw [← AddChar.map_neg_eq_conj, mul_comm, ← AddChar.map_add_eq_mul]
  congr 1
  ring

private lemma fourierSum_parseval {p : ℕ} [NeZero p] {X : Type*} [Fintype X]
    (f : X → ZMod p) :
    ∑ r : ZMod p, ‖fourierSum f r‖ ^ 2 =
      (p : ℝ) * ∑ z : ZMod p, ((Finset.univ.filter fun x => f x = z).card : ℝ) ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp_rw [fourierSum_sq]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  simp_rw [character_orthogonality, sub_eq_zero]
  have hcount : ∑ x : X, ∑ y : X, (if f x = f y then (1 : ℂ) else 0) =
      ∑ z : ZMod p, ((Finset.univ.filter fun x => f x = z).card : ℂ) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _) (fun x => ∑ y : X, if f x = f y then (1 : ℂ) else 0)]
    apply Finset.sum_congr rfl
    intro z hz
    calc
      (∑ x ∈ Finset.univ.filter (fun x => f x = z),
          ∑ y : X, if f x = f y then (1 : ℂ) else 0) =
          ∑ x ∈ Finset.univ.filter (fun x => f x = z),
            ((Finset.univ.filter fun y => f y = z).card : ℂ) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
        simp only [eq_comm, Finset.sum_boole]
      _ = _ := by simp [sq]
  calc
    (∑ x : X, ∑ y : X, if f x = f y then (p : ℂ) else 0) =
        (p : ℂ) * ∑ x : X, ∑ y : X, if f x = f y then (1 : ℂ) else 0 := by
      simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
    _ = _ := by rw [hcount]

private lemma fourierSum_parseval_injective {p : ℕ} [NeZero p] {X : Type*} [Fintype X]
    (f : X → ZMod p) (hf : Function.Injective f) :
    ∑ r : ZMod p, ‖fourierSum f r‖ ^ 2 = (p : ℝ) * Fintype.card X := by
  classical
  rw [fourierSum_parseval]
  congr 1
  have hcard (z : ZMod p) : (Finset.univ.filter fun x => f x = z).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact hf ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hs (z : ZMod p) : ((Finset.univ.filter fun x => f x = z).card : ℝ) ^ 2 =
      (Finset.univ.filter fun x => f x = z).card := by
    have := hcard z
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h | h <;> simp [h]
  simp_rw [hs]
  exact_mod_cast (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := f) (fun _ _ => Finset.mem_univ _)).symm

private lemma fourierSum_tuples {p : ℕ} [NeZero p] {X : Type*} [Fintype X]
    (f : X → ZMod p) (m : ℕ) (r : ZMod p) :
    fourierSum (fun g : Fin m → X => ∑ i, f (g i)) r = (fourierSum f r) ^ m := by
  classical
  rw [fourierSum, fourierSum, Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro g hg
  rw [Finset.mul_sum]
  have h (t : Finset (Fin m)) : ZMod.stdAddChar (∑ i ∈ t, r * f (g i)) =
      ∏ i ∈ t, ZMod.stdAddChar (r * f (g i)) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih => simp [hi, AddChar.map_add_eq_mul, ih]
  exact h _

private lemma fourier_moment_lower {p : ℕ} [NeZero p] (S : Finset (ZMod p)) (m : ℕ) :
    (p : ℝ) * (S.card : ℝ) ^ (2 * m) ≤
      (m • S).card * ∑ r : ZMod p, ‖fourierSum (fun x : S => (x : ZMod p)) r‖ ^ (2 * m) := by
  classical
  let f : (Fin m → S) → ZMod p := fun g => ∑ i, (g i : ZMod p)
  let c : ZMod p → ℝ := fun z => (Finset.univ.filter fun g => f g = z).card
  have hmaps : ∀ g ∈ (Finset.univ : Finset (Fin m → S)), f g ∈ m • S := by
    intro g hg
    apply Finset.mem_nsmul.mpr
    exact ⟨g, by simp [f, List.sum_ofFn]⟩
  have hsum : ∑ z ∈ m • S, c z = (S.card : ℝ) ^ m := by
    dsimp [c]
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmaps).symm.trans (by simp)
  have hzero (z : ZMod p) (hz : z ∉ m • S) : c z = 0 := by
    dsimp [c]
    rw [Finset.filter_eq_empty_iff.mpr]
    · simp
    · intro g hg hgz
      exact hz (hgz ▸ hmaps g hg)
  have henergy : ∑ r : ZMod p, ‖fourierSum (fun x : S => (x : ZMod p)) r‖ ^ (2 * m) =
      (p : ℝ) * ∑ z ∈ m • S, c z ^ 2 := by
    have he := fourierSum_parseval f
    simp only [f, fourierSum_tuples, norm_pow, ← pow_mul, mul_comm m 2] at he
    rw [he]
    congr 1
    change (∑ z, c z ^ 2) = ∑ z ∈ m • S, c z ^ 2
    exact (Finset.sum_subset (Finset.subset_univ _)
      (fun z hz hzn => by rw [hzero z hzn, zero_pow (by omega)])).symm
  rw [henergy]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (m • S) c (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsum, ← pow_mul] at hc
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hc hp
  simpa [mul_assoc, mul_left_comm, mul_comm, Nat.mul_comm] using this

private lemma exists_moment_order (d : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ m : ℕ, 2 ≤ m ∧ 4 * (m : ℝ) ^ d * r ^ (2 * m - 2) < 1 := by
  have hlim := tendsto_pow_const_mul_const_pow_of_lt_one d hr.le hr1
  have hev : ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ d * r ^ m < 1 / 4 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨m, hm2, hm⟩ := (Filter.eventually_ge_atTop 2 |>.and hev).exists
  refine ⟨m, hm2, ?_⟩
  have hp : r ^ (2 * m - 2) ≤ r ^ m :=
    pow_le_pow_of_le_one hr.le hr1.le (by omega)
  have := mul_le_mul_of_nonneg_left hp (pow_nonneg (Nat.cast_nonneg m) d)
  nlinarith

private lemma moment_upper {p : ℕ} [NeZero p] (S : Finset (ZMod p))
    (m : ℕ) (hm : 1 ≤ m) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ t : ZMod p, t ≠ 0 →
      ‖fourierSum (fun x : S => (x : ZMod p)) t‖ ≤ r * S.card) :
    ∑ t : ZMod p, ‖fourierSum (fun x : S => (x : ZMod p)) t‖ ^ (2 * m) ≤
      (S.card : ℝ) ^ (2 * m) +
        r ^ (2 * m - 2) * (S.card : ℝ) ^ (2 * m - 2) * ((p : ℝ) * S.card) := by
  classical
  let f := fun x : S => (x : ZMod p)
  have hexp : 2 * m = (2 * m - 2) + 2 := by omega
  have ht (t : ZMod p) (ht : t ∈ Finset.univ.erase 0) :
      ‖fourierSum f t‖ ^ (2 * m) ≤
        (r * S.card) ^ (2 * m - 2) * ‖fourierSum f t‖ ^ 2 := by
    rw [hexp, pow_add]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (h t (Finset.mem_erase.mp ht).1) _)
      (sq_nonneg _)
  have hsum : ∑ t ∈ Finset.univ.erase 0, ‖fourierSum f t‖ ^ 2 ≤ (p : ℝ) * S.card := by
    calc
      _ ≤ ∑ t : ZMod p, ‖fourierSum f t‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => sq_nonneg _)
      _ = _ := by simpa [f] using fourierSum_parseval_injective f Subtype.val_injective
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
  have hz : ‖fourierSum f 0‖ ^ (2 * m) = (S.card : ℝ) ^ (2 * m) := by
    rw [fourierSum_zero]
    simp
  change (∑ t ∈ Finset.univ.erase 0, ‖fourierSum f t‖ ^ (2 * m)) +
    ‖fourierSum f 0‖ ^ (2 * m) ≤ _
  rw [hz, add_comm]
  apply add_le_add_right
  calc
    _ ≤ ∑ t ∈ Finset.univ.erase 0, (r * S.card) ^ (2 * m - 2) * ‖fourierSum f t‖ ^ 2 :=
      Finset.sum_le_sum ht
    _ = (r * S.card) ^ (2 * m - 2) * ∑ t ∈ Finset.univ.erase 0, ‖fourierSum f t‖ ^ 2 :=
      (Finset.mul_sum ..).symm
    _ ≤ (r * S.card) ^ (2 * m - 2) * ((p : ℝ) * S.card) :=
      mul_le_mul_of_nonneg_left hsum (pow_nonneg (mul_nonneg hr (Nat.cast_nonneg _)) _)
    _ = _ := by rw [mul_pow]

private lemma large_fourier_of_cover (d : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) [NeZero p] (S F : Finset (ZMod p)),
      S.Nonempty → F.card ≤ d → S + S ⊆ F + S → (S.card : ℝ) ≤ c * p →
      ∃ t : ZMod p, t ≠ 0 ∧ r * S.card < ‖fourierSum (fun x : S => (x : ZMod p)) t‖ := by
  obtain ⟨m, hm, hmr⟩ := exists_moment_order d hr hr1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let L : ℝ := (m : ℝ) ^ d
  have hL : 0 < L := pow_pos hm0 _
  refine ⟨1 / (4 * L), by positivity, ?_⟩
  intro p hp S F hS hF hcov hdens
  by_contra! hbad
  let N : ℝ := S.card
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hS.card_pos
  have hp0 : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hg : ((m • S).card : ℝ) ≤ L * N := by
    have hh := cardinal_growth S F hcov (m - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hh
    have hh' : (m • S).card ≤ m ^ d * S.card :=
      hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hF))
    dsimp [L, N]
    exact_mod_cast hh'
  have hu := moment_upper S m (by omega) hr.le hbad
  have hl := fourier_moment_lower S m
  have hM : 0 ≤ ∑ t : ZMod p, ‖fourierSum (fun x : S => (x : ZMod p)) t‖ ^ (2 * m) :=
    Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
  have hle : (p : ℝ) * N ^ (2 * m) ≤
      (L * N) * (N ^ (2 * m) + r ^ (2 * m - 2) * N ^ (2 * m - 2) * (p * N)) :=
    hl.trans ((mul_le_mul_of_nonneg_right hg hM).trans
      (mul_le_mul_of_nonneg_left hu (mul_pos hL hN).le))
  have hexp : N ^ (2 * m) = N ^ (2 * m - 2) * N ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  have heq : (L * N) * (N ^ (2 * m) + r ^ (2 * m - 2) * N ^ (2 * m - 2) * (p * N)) =
      (L * N + L * r ^ (2 * m - 2) * p) * N ^ (2 * m) := by
    rw [hexp]
    ring
  rw [heq] at hle
  have hc : (p : ℝ) ≤ L * N + L * r ^ (2 * m - 2) * p :=
    (mul_le_mul_iff_left₀ (pow_pos hN _)).mp hle
  have hd : L * N ≤ (p : ℝ) / 4 := by
    have hh := mul_le_mul_of_nonneg_left hdens hL.le
    change L * N ≤ L * (1 / (4 * L) * p) at hh
    convert hh using 1
    field_simp
  have hmrr : L * r ^ (2 * m - 2) < 1 / 4 := by
    dsimp [L]
    nlinarith [hmr]
  have ht := mul_lt_mul_of_pos_right hmrr hp0
  linarith

private lemma bounded_difference_cover {G : Type*} [AddCommGroup G] [DecidableEq G]
    (K : ℕ) (B : Finset G) (hB : B.Nonempty) (hK : (B - B).card ≤ K * B.card) :
    ∃ F : Finset G, F.card ≤ K ^ 5 ∧
      (B - B) + (B - B) ⊆ F + (B - B) := by
  have hn : (0 : ℚ≥0) < B.card := by exact_mod_cast hB.card_pos
  have hratio : ((B - B).card : ℚ≥0) / B.card ≤ K := by
    rw [div_le_iff₀ hn]
    exact_mod_cast hK
  have hSSB : (((B - B) + (B - B)) + B).card ≤ (K : ℝ) ^ 5 * B.card := by
    have hh := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hB B 3 2
    have hh' : ((3 • B - 2 • B).card : ℚ≥0) ≤ (K : ℚ≥0) ^ 5 * B.card :=
      hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio _)
        (by positivity))
    have he : (B - B) + (B - B) + B = 3 • B - 2 • B := by
      simp only [sub_eq_add_neg, show 3 = 2 + 1 by omega, add_nsmul, one_nsmul, two_nsmul,
        neg_add_rev]
      ac_rfl
    rw [he]
    exact_mod_cast hh'
  obtain ⟨F, _, hF, hcov⟩ := Finset.ruzsa_covering_add hB hSSB
  exact ⟨F, by exact_mod_cast hF, hcov⟩

private lemma unit_distance_sq (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z - w‖ ^ 2 = 2 - 2 * (z * conj w).re := by
  have hz' : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hh := congrArg (fun t : ℝ => t ^ 2) hz
    rw [Complex.sq_norm, Complex.normSq_apply] at hh
    nlinarith
  have hw' : w.re ^ 2 + w.im ^ 2 = 1 := by
    have hh := congrArg (fun t : ℝ => t ^ 2) hw
    rw [Complex.sq_norm, Complex.normSq_apply] at hh
    nlinarith
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith

private lemma norm_sub_sq_le (x y z : ℂ) : ‖x - y‖ ^ 2 ≤ 2 * ‖x - z‖ ^ 2 + 2 * ‖y - z‖ ^ 2 := by
  have h : ‖x - y‖ ≤ ‖x - z‖ + ‖y - z‖ := by
    simpa [norm_sub_rev] using norm_sub_le (x - z) (y - z)
  nlinarith [sq_nonneg (‖x - z‖ - ‖y - z‖), norm_nonneg (x - y), norm_nonneg (x - z),
    norm_nonneg (y - z)]

private lemma character_distance {p : ℕ} [NeZero p] (x y : ZMod p) :
    ‖ZMod.stdAddChar x - ZMod.stdAddChar y‖ = ‖ZMod.stdAddChar (x - y) - 1‖ := by
  have he : ZMod.stdAddChar x - ZMod.stdAddChar y =
      (ZMod.stdAddChar (x - y) - 1) * ZMod.stdAddChar y := by
    rw [sub_mul, ← AddChar.map_add_eq_mul, sub_add_cancel, one_mul]
  rw [he, norm_mul, AddChar.norm_apply, mul_one]

private lemma fourier_concentration {p : ℕ} [NeZero p] (S : Finset (ZMod p)) (t : ZMod p)
    (hs : fourierSum (fun x : S => (x : ZMod p)) t ≠ 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ∑ x ∈ S, ‖ZMod.stdAddChar (t * x) - z‖ ^ 2 =
        2 * S.card - 2 * ‖fourierSum (fun x : S => (x : ZMod p)) t‖ := by
  let w := fourierSum (fun x : S => (x : ZMod p)) t
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr hs
  let z := w / (‖w‖ : ℂ)
  have hz : ‖z‖ = 1 := by simp [z, hw.ne']
  refine ⟨z, hz, ?_⟩
  simp_rw [unit_distance_sq _ _ (AddChar.norm_apply _ _) hz]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have he : ∑ x ∈ S, (ZMod.stdAddChar (t * x) * conj z).re = ‖w‖ := by
    rw [← Complex.re_sum, ← Finset.sum_mul]
    have hw' : (∑ x ∈ S, ZMod.stdAddChar (t * x)) = w := by
      exact (Finset.sum_coe_sort S (fun x => ZMod.stdAddChar (t * x))).symm
    rw [hw']
    have hm : w * conj z = (‖w‖ : ℂ) := by
      dsimp [z]
      rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀]
      exact_mod_cast hw.ne'
    rw [hm, Complex.ofReal_re]
  rw [he]
  ring

private lemma translate_difference_sum_le {p : ℕ} (B : Finset (ZMod p))
    (b : ZMod p) (hb : b ∈ B) (f : ZMod p → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ a ∈ B, f (a - b) ≤ ∑ x ∈ B - B, f x := by
  have hinj : Function.Injective (fun a : ZMod p => a - b) := sub_left_injective
  rw [← Finset.sum_image (fun a ha a' ha' h => hinj h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.image_subset_iff.mpr fun a ha => Finset.sub_mem_sub ha hb)
    (fun x _ _ => hf x)

private lemma pointwise_character_bound {p : ℕ} [NeZero p] (B : Finset (ZMod p))
    (hB : B.Nonempty) (K : ℕ) (hK : (B - B).card ≤ K * B.card)
    (t : ZMod p) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (ht : r * (B - B).card < ‖fourierSum (fun x : B - B => (x : ZMod p)) t‖)
    (b b' : ZMod p) (hb : b ∈ B) (hb' : b' ∈ B) :
    ‖ZMod.stdAddChar (t * (b - b')) - 1‖ ^ 2 < 8 * K * (1 - r) := by
  have hD : (B - B).Nonempty := hB.sub hB
  have hw : fourierSum (fun x : B - B => (x : ZMod p)) t ≠ 0 := by
    apply norm_pos_iff.mp
    exact (mul_pos hr (by exact_mod_cast hD.card_pos)).trans ht
  obtain ⟨z, hz, hsum⟩ := fourier_concentration (B - B) t hw
  let f : ZMod p → ℝ := fun x => ‖ZMod.stdAddChar (t * x) - z‖ ^ 2
  have hdist (a : ZMod p) : ‖ZMod.stdAddChar (t * (b - b')) - 1‖ ^ 2 ≤
      2 * f (a - b') + 2 * f (a - b) := by
    have hh := norm_sub_sq_le (ZMod.stdAddChar (t * (a - b')))
      (ZMod.stdAddChar (t * (a - b))) z
    rw [character_distance, show t * (a - b') - t * (a - b) = t * (b - b') by ring] at hh
    exact hh
  have hh := Finset.sum_le_sum (s := B) (fun a _ => hdist a)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  have h1 := translate_difference_sum_le B b hb f (fun _ => sq_nonneg _)
  have h2 := translate_difference_sum_le B b' hb' f (fun _ => sq_nonneg _)
  have hsum' : ∑ x ∈ B - B, f x < 2 * (1 - r) * (B - B).card := by
    rw [show (∑ x ∈ B - B, f x) = _ from hsum]
    nlinarith [ht]
  have hcard : ((B - B).card : ℝ) ≤ (K : ℝ) * B.card := by exact_mod_cast hK
  have hcoeff : 0 ≤ 2 * (1 - r) := by linarith
  have hsum'' := hsum'.trans_le (mul_le_mul_of_nonneg_left hcard hcoeff)
  have hN : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  apply (mul_lt_mul_iff_right₀ hN).mp
  nlinarith [hh, h1, h2, hsum'']

private lemma valMinAbs_control {p : ℕ} [NeZero p] (a : ZMod p) :
    4 * |(a.valMinAbs : ℝ)| / p ≤ ‖ZMod.stdAddChar a - 1‖ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hv : |(a.valMinAbs : ℝ)| ≤ (p : ℝ) / 2 := by
    have hh := a.valMinAbs_mem_Ioc
    have hl : -(p : ℝ) < (a.valMinAbs : ℝ) * 2 := by exact_mod_cast hh.1
    have hu : (a.valMinAbs : ℝ) * 2 ≤ p := by exact_mod_cast hh.2
    rw [abs_le]
    constructor <;> linarith
  let v : ℝ := 2 * Real.pi * (a.valMinAbs : ℝ) / p
  have he : ZMod.stdAddChar a = Complex.exp (Complex.I * (v : ℂ)) := by
    rw [← ZMod.coe_valMinAbs a, ZMod.stdAddChar_coe]
    congr 1
    dsimp [v]
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hv' : |v / 2| ≤ Real.pi / 2 := by
    have hvabs : |v / 2| = Real.pi * |(a.valMinAbs : ℝ)| / p := by
      dsimp [v]
      rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
        abs_of_pos hp]
      norm_num
      ring
    rw [hvabs]
    rw [div_le_iff₀ hp]
    have hh := mul_le_mul_of_nonneg_left hv Real.pi_pos.le
    nlinarith
  have hh := Real.mul_abs_le_abs_sin hv'
  have hval : 2 * (2 / Real.pi * |v / 2|) = 4 * |(a.valMinAbs : ℝ)| / p := by
    dsimp [v]
    rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hp]
    norm_num
    field_simp
    ring
  rw [← hval]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)

private lemma rectify_bounded_difference (K s : ℕ) (hK : 1 ≤ K) (hs : 1 ≤ s) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (B : Finset (ZMod p)),
      B.Nonempty → (B - B).card ≤ K * B.card → (B.card : ℝ) ≤ c * p →
      ∃ t : ZMod p, t ≠ 0 ∧ ∀ b ∈ B, ∀ b' ∈ B,
        |((t * (b - b')).valMinAbs : ℝ)| < (p : ℝ) / (4 * s) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  let ε : ℝ := 1 / (128 * K * (s : ℝ) ^ 2)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε < 1 := by
    have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    dsimp [ε]
    rw [div_lt_one (by positivity)]
    nlinarith
  obtain ⟨c, hc, hrect⟩ := large_fourier_of_cover (K ^ 5)
    (r := 1 - ε) (by linarith) (by linarith)
  refine ⟨c / K, div_pos hc hK0, ?_⟩
  intro p hp B hB hDB hdens
  obtain ⟨F, hF, hcov⟩ := bounded_difference_cover K B hB hDB
  have hd : ((B - B).card : ℝ) ≤ c * p := by
    have hdb' : ((B - B).card : ℝ) ≤ K * (B.card : ℝ) := by exact_mod_cast hDB
    calc
      _ ≤ K * (B.card : ℝ) := hdb'
      _ ≤ (K : ℝ) * (c / K * p) := mul_le_mul_of_nonneg_left hdens hK0.le
      _ = _ := by field_simp
  obtain ⟨t, ht, ht'⟩ := hrect p (B - B) F (hB.sub hB) hF hcov hd
  refine ⟨t, ht, ?_⟩
  intro b hb b' hb'
  have hnorm := pointwise_character_bound B hB K hDB t (by linarith : 0 < 1 - ε)
    (by linarith : 1 - ε < 1) ht' b b' hb hb'
  have he : 8 * (K : ℝ) * (1 - (1 - ε)) = 1 / (16 * (s : ℝ) ^ 2) := by
    dsimp [ε]
    field_simp
    ring
  rw [he] at hnorm
  have hn : ‖ZMod.stdAddChar (t * (b - b')) - 1‖ < 1 / (4 * (s : ℝ)) := by
    have hh : (1 / (4 * (s : ℝ))) ^ 2 = 1 / (16 * (s : ℝ) ^ 2) := by
      field_simp
      ring
    rw [← hh] at hnorm
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hnorm
  have hv := (valMinAbs_control (t * (b - b'))).trans_lt hn
  have hp0 : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  rw [div_lt_iff₀ hp0] at hv
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * s)]
  have hh := mul_lt_mul_of_pos_right hv (show (0 : ℝ) < s from hs0)
  have hh' : 1 / (4 * (s : ℝ)) * p * s = p / 4 := by field_simp
  rw [hh'] at hh
  nlinarith [abs_nonneg ((t * (b - b')).valMinAbs : ℝ)]

private lemma card_translate_inter {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A C : Finset G) (b : G) :
    ((A + {b}) ∩ C).card = (A.filter fun a => a + b ∈ C).card := by
  apply Finset.card_nbij' (s := (A + ({b} : Finset G)) ∩ C) (t := A.filter fun a => a + b ∈ C)
    (fun x : G => x - b) (fun x : G => x + b)
  · intro x hx
    have hx := Finset.mem_coe.mp hx
    simp only [Finset.mem_inter, Finset.mem_add, Finset.mem_singleton,
      exists_eq_left] at hx
    obtain ⟨⟨a, ha, rfl⟩, hab⟩ := hx
    simpa only [add_sub_cancel_right, Finset.mem_coe, Finset.mem_filter] using And.intro ha hab
  · intro a ha
    have ha := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
    exact Finset.mem_inter.mpr
      ⟨Finset.add_mem_add ha.1 (Finset.mem_singleton_self b), ha.2⟩
  · intro x hx
    simp
  · intro x hx
    simp

private lemma two_path_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B C : Finset G) (w : ℝ)
    (h : ∀ b ∈ B, ∀ b' ∈ B,
      w ≤ ((A.filter fun a => a + b ∈ C ∧ a + b' ∈ C).card : ℝ)) :
    (B - B).card * w ≤ (C.card : ℝ) ^ 2 := by
  classical
  have hl (z : G) (hz : z ∈ B - B) :
      w ≤ (((C ×ˢ C).filter fun xy => xy.1 - xy.2 = z).card : ℝ) := by
    obtain ⟨b, hb, b', hb', rfl⟩ := Finset.mem_sub.mp hz
    have hi : (A.filter fun a => a + b ∈ C ∧ a + b' ∈ C).card ≤
        ((C ×ˢ C).filter fun xy => xy.1 - xy.2 = b - b').card := by
      apply Finset.card_le_card_of_injOn (fun a => (a + b, a + b'))
      · intro a ha
        have ha' := (Finset.mem_filter.mp ha).2
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_product.mpr ha', by dsimp; abel⟩
      · intro a ha a' ha' hh
        exact add_right_cancel (Prod.mk.inj hh).1
    exact (h b hb b' hb').trans (by exact_mod_cast hi)
  calc
    (B - B).card * w = ∑ z ∈ B - B, w := by simp
    _ ≤ ∑ z ∈ B - B, (((C ×ˢ C).filter fun xy => xy.1 - xy.2 = z).card : ℝ) :=
      Finset.sum_le_sum hl
    _ ≤ (C.card : ℝ) ^ 2 := by
      have he := Finset.sum_card_fiberwise_eq_card_filter (C ×ˢ C) (B - B)
        (fun xy => xy.1 - xy.2)
      have hh := Finset.card_filter_le (C ×ˢ C) (fun xy => xy.1 - xy.2 ∈ B - B)
      rw [← he] at hh
      simpa [sq] using (show (∑ z ∈ B - B,
          (((C ×ˢ C).filter fun xy => xy.1 - xy.2 = z).card : ℝ)) ≤
          ((C ×ˢ C).card : ℝ) from by exact_mod_cast hh)

private lemma common_neighbors {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A C : Finset G) (b b' : G) (δ : ℝ)
    (h : (1 / 2 + δ) * A.card ≤ ((A.filter fun a => a + b ∈ C).card : ℝ))
    (h' : (1 / 2 + δ) * A.card ≤ ((A.filter fun a => a + b' ∈ C).card : ℝ)) :
    2 * δ * A.card ≤ ((A.filter fun a => a + b ∈ C ∧ a + b' ∈ C).card : ℝ) := by
  let U := A.filter fun a => a + b ∈ C
  let V := A.filter fun a => a + b' ∈ C
  have hh : ((U ∩ V).card : ℝ) + (U ∪ V).card = U.card + V.card := by
    exact_mod_cast Finset.card_inter_add_card_union U V
  have hu : ((U ∪ V).card : ℝ) ≤ A.card := by
    exact_mod_cast Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have he : U ∩ V = A.filter fun a => a + b ∈ C ∧ a + b' ∈ C := by
    ext a
    simp [U, V, and_left_comm, and_assoc]
  rw [he] at hh
  dsimp [U, V] at hh hu
  nlinarith

private lemma pair_union_difference {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (b b' : G) :
    (A + ({b, b'} : Finset G)).card +
      ((A ×ˢ A).filter fun uv => uv.1 - uv.2 = b' - b).card = 2 * A.card := by
  have hu : A + ({b, b'} : Finset G) = (A + ({b} : Finset G)) ∪ (A + ({b'} : Finset G)) := by
    rw [← Finset.add_union]
    congr 1
  have hi : ((A + ({b} : Finset G)) ∩ (A + ({b'} : Finset G))).card =
      ((A ×ˢ A).filter fun uv => uv.1 - uv.2 = b' - b).card := by
    apply Finset.card_nbij'
      (s := (A + ({b} : Finset G)) ∩ (A + ({b'} : Finset G)))
      (t := (A ×ˢ A).filter fun uv => uv.1 - uv.2 = b' - b)
      (fun z : G => (z - b, z - b')) (fun uv : G × G => uv.1 + b)
    · intro z hz
      have hz := Finset.mem_inter.mp (Finset.mem_coe.mp hz)
      have h1 : z - b ∈ A := by
        obtain ⟨a, ha, v, hv, rfl⟩ := Finset.mem_add.mp hz.1
        obtain rfl := Finset.mem_singleton.mp hv
        simpa using ha
      have h2 : z - b' ∈ A := by
        obtain ⟨a, ha, v, hv, rfl⟩ := Finset.mem_add.mp hz.2
        obtain rfl := Finset.mem_singleton.mp hv
        simpa using ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, by dsimp; abel⟩
    · intro uv huv
      have hh := Finset.mem_filter.mp (Finset.mem_coe.mp huv)
      have hu := (Finset.mem_product.mp hh.1).1
      have hv := (Finset.mem_product.mp hh.1).2
      have he : uv.1 + b = uv.2 + b' := by
        have := hh.2
        exact (sub_eq_sub_iff_add_eq_add.mp this).trans (add_comm _ _)
      apply Finset.mem_inter.mpr
      constructor
      · exact Finset.add_mem_add hu (Finset.mem_singleton_self _)
      · dsimp
        rw [he]
        exact Finset.add_mem_add hv (Finset.mem_singleton_self _)
    · intro z hz
      simp
    · intro uv huv
      have hh := (Finset.mem_filter.mp (Finset.mem_coe.mp huv)).2
      apply Prod.ext
      · simp
      · dsimp
        apply sub_eq_iff_eq_add.mpr
        exact (sub_eq_sub_iff_add_eq_add.mp hh).trans (add_comm _ _)
  rw [hu, ← hi, Finset.card_union_add_card_inter, Finset.card_add_singleton,
    Finset.card_add_singleton]
  omega

private lemma no_three_implies_difference {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty)
    (htrip : ∀ b ∈ B, ∀ b' ∈ B, ∀ b'' ∈ B,
      ((A + ({b, b', b''} : Finset G)).card : ℝ) ≤ 2 * A.card) :
    (B - B).card ≤ 8 * A.card := by
  classical
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  by_cases hpair : ∀ b ∈ B, ∀ b' ∈ B,
      ((A + ({b, b'} : Finset G)).card : ℝ) ≤ 7 / 4 * A.card
  · have hf (z : G) (hz : z ∈ B - B) :
        (A.card : ℝ) / 4 ≤ (((A ×ˢ A).filter fun uv => uv.1 - uv.2 = z).card : ℝ) := by
      obtain ⟨b', hb', b, hb, rfl⟩ := Finset.mem_sub.mp hz
      have hh := pair_union_difference A b b'
      have hh' : ((A + ({b, b'} : Finset G)).card : ℝ) +
          ((A ×ˢ A).filter fun uv => uv.1 - uv.2 = b' - b).card = 2 * A.card := by
        exact_mod_cast hh
      linarith [hpair b hb b' hb']
    have hs : ((B - B).card : ℝ) * (A.card / 4) ≤ (A.card : ℝ) ^ 2 := by
      calc
        _ = ∑ z ∈ B - B, (A.card : ℝ) / 4 := by simp
        _ ≤ ∑ z ∈ B - B, (((A ×ˢ A).filter fun uv => uv.1 - uv.2 = z).card : ℝ) :=
          Finset.sum_le_sum hf
        _ ≤ (A.card : ℝ) ^ 2 := by
          have hh := Finset.card_filter_le (A ×ˢ A) (fun uv => uv.1 - uv.2 ∈ B - B)
          rw [← Finset.sum_card_fiberwise_eq_card_filter] at hh
          have hh' : (∑ z ∈ B - B, (((A ×ˢ A).filter fun uv => uv.1 - uv.2 = z).card : ℝ)) ≤
              (A.card : ℝ) ^ 2 := by exact_mod_cast (by simpa [sq] using hh)
          exact hh'
    have hh : ((B - B).card : ℝ) ≤ 4 * A.card := by nlinarith
    have hh' : (B - B).card ≤ 4 * A.card := by exact_mod_cast hh
    omega
  · push Not at hpair
    obtain ⟨b, hb, b', hb', hpair⟩ := hpair
    let C := A + ({b, b'} : Finset G)
    have hC : (C.card : ℝ) ≤ 2 * A.card := by
      have hh := Finset.card_add_le (s := A) (t := ({b, b'} : Finset G))
      have htwo : ({b, b'} : Finset G).card ≤ 2 := Finset.card_le_two
      exact_mod_cast hh.trans (Nat.mul_le_mul_left _ htwo) |>.trans_eq (Nat.mul_comm _ _)
    have hdeg (v : G) (hv : v ∈ B) :
        (1 / 2 + 1 / 4 : ℝ) * A.card ≤ ((A.filter fun a => a + v ∈ C).card : ℝ) := by
      have hu : C ∪ (A + ({v} : Finset G)) = A + ({b, b', v} : Finset G) := by
        dsimp [C]
        rw [← Finset.add_union]
        congr 1
        ext x
        simp
      have hh := Finset.card_union_add_card_inter C (A + ({v} : Finset G))
      rw [hu, Finset.inter_comm, card_translate_inter, Finset.card_add_singleton] at hh
      have hh' : ((A + ({b, b', v} : Finset G)).card : ℝ) +
          (A.filter fun a => a + v ∈ C).card = C.card + A.card := by exact_mod_cast hh
      have ht := htrip b hb b' hb' v hv
      change 7 / 4 * A.card < (C.card : ℝ) at hpair
      linarith
    have hh := two_path_bound A B C ((A.card : ℝ) / 2)
      (fun v hv v' hv' => by
        have hi := common_neighbors A C v v' (1 / 4) (hdeg v hv) (hdeg v' hv')
        convert hi using 1; ring)
    have hh' : ((B - B).card : ℝ) ≤ 8 * A.card := by
      have hc0 : (0 : ℝ) ≤ C.card := Nat.cast_nonneg _
      have hn0 : (0 : ℝ) ≤ A.card := hn.le
      have hs : (C.card : ℝ) ^ 2 ≤ 4 * (A.card : ℝ) ^ 2 := by nlinarith
      nlinarith
    exact_mod_cast hh'

private lemma popular_sum_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B C : Finset G) (w : ℝ)
    (h : ∀ a ∈ A, w ≤ ((B.filter fun b => a + b ∈ C).card : ℝ)) :
    (A + B).card * w ≤ (C.card : ℝ) * (B - B).card := by
  classical
  have hl (z : G) (hz : z ∈ A + B) :
      w ≤ (((C ×ˢ (B - B)).filter fun uv => uv.1 + uv.2 = z).card : ℝ) := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    have hh : (B.filter fun b' => a + b' ∈ C).card ≤
        ((C ×ˢ (B - B)).filter fun uv => uv.1 + uv.2 = a + b).card := by
      apply Finset.card_le_card_of_injOn (fun b' => (a + b', b - b'))
      · intro b' hb'
        have hh := Finset.mem_filter.mp hb'
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hh.2, Finset.sub_mem_sub hb hh.1⟩, by dsimp; abel⟩
      · intro b' hb' b'' hb'' hbb
        exact add_left_cancel (Prod.mk.inj hbb).1
    exact (h a ha).trans (by exact_mod_cast hh)
  calc
    _ = ∑ z ∈ A + B, w := by simp
    _ ≤ ∑ z ∈ A + B, (((C ×ˢ (B - B)).filter fun uv => uv.1 + uv.2 = z).card : ℝ) :=
      Finset.sum_le_sum hl
    _ ≤ (C.card : ℝ) * (B - B).card := by
      have hh := Finset.card_filter_le (C ×ˢ (B - B)) (fun uv => uv.1 + uv.2 ∈ A + B)
      rw [← Finset.sum_card_fiberwise_eq_card_filter] at hh
      have hh' : (∑ z ∈ A + B, (((C ×ˢ (B - B)).filter fun uv => uv.1 + uv.2 = z).card : ℝ)) ≤
          (C.card : ℝ) * (B - B).card := by exact_mod_cast (by simpa using hh)
      exact hh'

private def Separated {G : Type*} [AddCommGroup G]
    (B : Finset G) (x : G) (s : ℕ) : Prop :=
  ∀ b ∈ B, ∀ b' ∈ B, ∀ i < s, ∀ j < s,
    b - i • x = b' - j • x → b = b' ∧ i = j

private def backwardBlock {G : Type*} [AddCommGroup G] [DecidableEq G]
    (x : G) (s : ℕ) (t : G) : Finset G :=
  (Finset.range s).image fun i => t - i • x

private def boundary {G : Type*} [AddCommGroup G] [DecidableEq G]
    (U : Finset G) (x : G) : Finset G := U.filter fun u => u - x ∉ U

private lemma block_mem {G : Type*} [AddCommGroup G] [DecidableEq G]
    {x t u : G} {s : ℕ} : u ∈ backwardBlock x s t ↔ ∃ i < s, t - i • x = u := by
  simp [backwardBlock]

private lemma Separated.translate {G : Type*} [AddCommGroup G] [DecidableEq G]
    {B : Finset G} {x : G} {s : ℕ} (h : Separated B x s) (a : G) :
    Separated (({a} : Finset G) + B) x s := by
  intro b hb b' hb' i hi j hj hij
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hb
  obtain rfl := Finset.mem_singleton.mp hu
  obtain ⟨u, hu, v', hv', rfl⟩ := Finset.mem_add.mp hb'
  obtain rfl := Finset.mem_singleton.mp hu
  have hh : v - i • x = v' - j • x := by
    apply add_left_cancel (a := u)
    simpa only [add_sub_assoc] using hij
  obtain ⟨rfl, rfl⟩ := h v hv v' hv' i hi j hj hh
  exact ⟨rfl, rfl⟩

private lemma Separated.block_card {G : Type*} [AddCommGroup G] [DecidableEq G]
    {B : Finset G} {x : G} {s : ℕ} (h : Separated B x s) (hB : B.Nonempty) (a : G) :
    (backwardBlock x s a).card = s := by
  obtain ⟨b, hb⟩ := hB
  rw [backwardBlock, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have hh : i • x = j • x := sub_right_injective hij
  exact (h b hb b hb i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
    (congrArg (fun z => b - z) hh)).2

private lemma Separated.blocks_disjoint {G : Type*} [AddCommGroup G] [DecidableEq G]
    {B : Finset G} {x : G} {s : ℕ} (h : Separated B x s)
    {b b' : G} (hb : b ∈ B) (hb' : b' ∈ B) (hne : b ≠ b') :
    Disjoint (backwardBlock x s b) (backwardBlock x s b') := by
  apply Finset.disjoint_left.mpr
  intro u hu hu'
  obtain ⟨i, hi, hei⟩ := block_mem.mp hu
  obtain ⟨j, hj, hej⟩ := block_mem.mp hu'
  exact hne (h b hb b' hb' i hi j hj (hei.trans hej.symm)).1

private lemma block_has_boundary {G : Type*} [AddCommGroup G] [DecidableEq G]
    (U : Finset G) (x : G) (s : ℕ) {t : G} (ht : t ∈ U)
    (hblock : ¬backwardBlock x s t ⊆ U) :
    (backwardBlock x s t ∩ boundary U x).Nonempty := by
  classical
  have hex : ∃ i : ℕ, i < s ∧ t - i • x ∉ U := by
    obtain ⟨u, hu, hnu⟩ := Finset.not_subset.mp hblock
    obtain ⟨i, hi, rfl⟩ := block_mem.mp hu
    exact ⟨i, hi, hnu⟩
  let i := Nat.find hex
  have hi : i < s ∧ t - i • x ∉ U := Nat.find_spec hex
  have hi0 : 0 < i := by
    by_contra hn
    have hzero : i = 0 := by omega
    have hh := hi.2
    simp only [hzero, zero_nsmul, sub_zero] at hh
    exact hh ht
  have hip : i - 1 < i := by omega
  have hprev : t - (i - 1) • x ∈ U := by
    have hh := Nat.find_min' hex (m := i - 1)
    by_contra hp
    have := hh ⟨by omega, hp⟩
    omega
  refine ⟨t - (i - 1) • x, Finset.mem_inter.mpr ⟨block_mem.mpr ⟨i - 1, by omega, rfl⟩, ?_⟩⟩
  apply Finset.mem_filter.mpr
  refine ⟨hprev, ?_⟩
  have he : t - (i - 1) • x - x = t - i • x := by
    rw [sub_sub, ← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ i)]
  rw [he]
  exact hi.2

private lemma boundary_packing {G : Type*} [AddCommGroup G] [DecidableEq G]
    (U T E : Finset G) (x : G) (s : ℕ) (hsep : Separated T x s)
    (w : ℝ) (hw : 0 ≤ w)
    (hfull : ∀ t ∈ T ∩ U, backwardBlock x s t ⊆ U →
      w ≤ ((backwardBlock x s t ∩ E).card : ℝ)) :
    ((T ∩ U).card : ℝ) * w ≤ (boundary U x).card * w + E.card := by
  classical
  let D := T ∩ U
  let J := D.filter fun t => backwardBlock x s t ⊆ U
  let H := D \ J
  have hjsub : J ⊆ D := Finset.filter_subset _ _
  have hb : H.card ≤ (boundary U x).card := by
    apply Finset.card_le_card_of_forall_subsingleton (r := fun t u => u ∈ backwardBlock x s t)
    · intro t ht
      have htd := (Finset.mem_sdiff.mp ht).1
      have hn : ¬backwardBlock x s t ⊆ U := by
        intro hh
        exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨htd, hh⟩)
      obtain ⟨u, hu⟩ := block_has_boundary U x s (Finset.mem_inter.mp htd).2 hn
      exact ⟨u, (Finset.mem_inter.mp hu).2, (Finset.mem_inter.mp hu).1⟩
    · intro u hu t ht t' ht'
      have htT : t ∈ T := (Finset.mem_inter.mp (Finset.mem_sdiff.mp ht.1).1).1
      have ht'T : t' ∈ T := (Finset.mem_inter.mp (Finset.mem_sdiff.mp ht'.1).1).1
      by_contra hne
      exact Finset.disjoint_left.mp (hsep.blocks_disjoint htT ht'T hne) ht.2 ht'.2
  have hj : (J.card : ℝ) * w ≤ E.card := by
    have hh := Finset.card_nsmul_le_card_nsmul
      (s := J) (t := E) (r := fun t u => u ∈ backwardBlock x s t) (m := w) (n := (1 : ℝ))
      (fun t ht => ?_) (fun u hu => ?_)
    · simpa [nsmul_eq_mul] using hh
    · have htf := Finset.mem_filter.mp ht
      have he : E.bipartiteAbove (fun t u => u ∈ backwardBlock x s t) t = backwardBlock x s t ∩ E := by
        ext u
        simp [and_comm]
      rw [he]
      exact hfull t htf.1 htf.2
    · rw [Nat.cast_le_one]
      apply Finset.card_le_one.mpr
      intro t ht t' ht'
      have htT := (Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1
      have ht'T := (Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht').1).1).1
      by_contra hne
      exact Finset.disjoint_left.mp (hsep.blocks_disjoint htT ht'T hne)
        (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp ht').2
  have he : H.card + J.card = D.card := Finset.card_sdiff_add_card_eq_card hjsub
  have he' : (H.card : ℝ) + J.card = D.card := by exact_mod_cast he
  have hb' : (H.card : ℝ) ≤ (boundary U x).card := by exact_mod_cast hb
  have hh := mul_le_mul_of_nonneg_right hb' hw
  change (D.card : ℝ) * w ≤ _
  nlinarith

private lemma boundary_union_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (U V : Finset G) (x : G) :
    (boundary (U ∪ V) x).card ≤ (boundary U x).card + (boundary V x).card := by
  have hh : boundary (U ∪ V) x ⊆ boundary U x ∪ boundary V x := by
    intro u hu
    have hh := Finset.mem_filter.mp hu
    have hn : u - x ∉ U ∧ u - x ∉ V := by simpa only [Finset.mem_union, not_or] using hh.2
    rcases Finset.mem_union.mp hh.1 with hU | hV
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hU, hn.1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hV, hn.2⟩)
  exact (Finset.card_le_card hh).trans (Finset.card_union_le _ _)

private lemma boundary_translate {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (x b : G) :
    boundary (A + ({b} : Finset G)) x = boundary A x + ({b} : Finset G) := by
  ext u
  simp only [boundary, Finset.mem_filter, Finset.mem_add, Finset.mem_singleton,
    exists_eq_left]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hna⟩
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    intro h
    apply hna
    exact ⟨a - x, h, by abel⟩
  · rintro ⟨a, ⟨ha, hna⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    rintro ⟨v, hv, he⟩
    have he' : v = a - x := by
      apply add_right_cancel (b := b)
      calc
        v + b = a + b - x := he
        _ = (a - x) + b := by abel
    exact hna (he' ▸ hv)

private lemma boundary_two_shifts {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (x : G) :
    (boundary (A ∪ (A + ({x} : Finset G))) x).card ≤ (boundary A x).card := by
  apply Finset.card_le_card
  intro u hu
  have hh := Finset.mem_filter.mp hu
  have hnot : u - x ∉ A := fun h => hh.2 (Finset.mem_union_left _ h)
  apply Finset.mem_filter.mpr
  refine ⟨?_, hnot⟩
  rcases Finset.mem_union.mp hh.1 with ha | ha
  · exact ha
  · obtain ⟨a, haA, b, hb, he⟩ := Finset.mem_add.mp ha
    have hb' := Finset.mem_singleton.mp hb
    rw [hb'] at he
    have he' : a = u - x := eq_sub_of_add_eq he
    exact False.elim (hnot (he' ▸ haA))

private lemma boundary_union_card {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (x : G) :
    (A ∪ (A + ({x} : Finset G))).card = A.card + (boundary A x).card := by
  have he : boundary A x = A \ (A + ({x} : Finset G)) := by
    ext a
    simp only [boundary, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_add,
      Finset.mem_singleton, exists_eq_left]
    constructor
    · intro h
      refine ⟨h.1, ?_⟩
      rintro ⟨v, hv, he⟩
      apply h.2
      have hv' : v = a - x := eq_sub_of_add_eq he
      exact hv' ▸ hv
    · intro h
      refine ⟨h.1, ?_⟩
      intro ha
      exact h.2 ⟨a - x, ha, sub_add_cancel _ _⟩
  have hc := Finset.card_sdiff_add_card A (A + ({x} : Finset G))
  rw [Finset.card_add_singleton, ← he] at hc
  omega

private lemma sparse_block_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (V B : Finset G) (x : G) (s : ℕ) (hsep : Separated B x s) (a : G) :
    (V ∩ backwardBlock x s a).card * B.card ≤ (V + B).card := by
  calc
    _ = ((V ∩ backwardBlock x s a) + B).card := by
      symm
      apply Finset.card_add_iff.mpr
      rintro ⟨u, b⟩ ⟨hu, hb⟩ ⟨u', b'⟩ ⟨hu', hb'⟩ he
      obtain ⟨i, hi, hei⟩ := block_mem.mp (Finset.mem_inter.mp hu).2
      obtain ⟨j, hj, hej⟩ := block_mem.mp (Finset.mem_inter.mp hu').2
      dsimp at hei hej he
      have he' : b - i • x = b' - j • x := by
        rw [← hei, ← hej] at he
        apply add_left_cancel (a := a)
        calc
          a + (b - i • x) = (a - i • x) + b := by abel
          _ = (a - j • x) + b' := he
          _ = a + (b' - j • x) := by abel
      obtain ⟨hbb, hij⟩ := hsep b hb b' hb' i hi j hj he'
      have huu : u = u' := by rw [← hei, ← hej, hij]
      exact Prod.ext huu hbb
    _ ≤ (V + B).card := Finset.card_le_card
      (Finset.add_subset_add_right Finset.inter_subset_left)

private lemma sparse_union_block_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (V B : Finset G) (x : G) (s : ℕ) (hsep : Separated B x s) (a : G) :
    ((V ∪ (V + ({x} : Finset G))) ∩ backwardBlock x s a).card * B.card ≤ 2 * (V + B).card := by
  have h1 := sparse_block_bound V B x s hsep a
  have h2 := sparse_block_bound (V + ({x} : Finset G)) B x s hsep a
  have he : ((V + ({x} : Finset G)) + B).card = (V + B).card := by
    rw [add_right_comm, Finset.card_add_singleton]
  rw [he] at h2
  have hu : (((V ∪ (V + ({x} : Finset G))) ∩ backwardBlock x s a).card) ≤
      (V ∩ backwardBlock x s a).card + ((V + ({x} : Finset G)) ∩ backwardBlock x s a).card := by
    rw [Finset.union_inter_distrib_right]
    exact Finset.card_union_le _ _
  have hh := Nat.mul_le_mul_right B.card hu
  nlinarith

private lemma packing_overlap {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A V T B : Finset G) (x : G) (s : ℕ) (hs : 0 < s)
    (hVA : V ⊆ A) (hsep : Separated B x s) (hB : B.Nonempty)
    (hT : Separated T x s) (hTT : T.Nonempty) (L : ℝ)
    (hL : ((V + B).card : ℝ) ≤ L * B.card)
    (hsL : 4 * L ≤ (s : ℝ)) :
    ((T ∩ (A ∪ (A + ({x} : Finset G)))).card : ℝ) ≤
      (boundary A x).card + 4 * (A.card - V.card) / s := by
  let U := A ∪ (A + ({x} : Finset G))
  let W := V ∪ (V + ({x} : Finset G))
  let E := (A \ V) ∪ ((A \ V) + ({x} : Finset G))
  have hcov : U ⊆ W ∪ E := by
    dsimp [U, W, E]
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · by_cases hv : a ∈ V
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, hv⟩))
    · obtain ⟨v, hv, u, hu, he⟩ := Finset.mem_add.mp ha
      by_cases hvV : v ∈ V
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_add.mpr ⟨v, hvV, u, hu, he⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_add.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvV⟩, u, hu, he⟩))
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hshort (a : G) : ((W ∩ backwardBlock x s a).card : ℝ) ≤ 2 * L := by
    have hh := sparse_union_block_bound V B x s hsep a
    have hh' : ((W ∩ backwardBlock x s a).card : ℝ) * B.card ≤ 2 * (V + B).card := by
      exact_mod_cast hh
    have hi := mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 2)
    apply (mul_le_mul_iff_left₀ hb).mp
    nlinarith
  have hfull (t : G) (ht : t ∈ T ∩ U) (hh : backwardBlock x s t ⊆ U) :
      (s : ℝ) / 2 ≤ ((backwardBlock x s t ∩ E).card : ℝ) := by
    have hsub : backwardBlock x s t ⊆ (backwardBlock x s t ∩ W) ∪ (backwardBlock x s t ∩ E) := by
      intro a ha
      rcases Finset.mem_union.mp (hcov (hh ha)) with hw | he
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ha, hw⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨ha, he⟩)
    have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [hT.block_card hTT t] at hh
    have hh' : (s : ℝ) ≤ (backwardBlock x s t ∩ W).card + (backwardBlock x s t ∩ E).card :=
      by exact_mod_cast hh
    have hi := hshort t
    rw [Finset.inter_comm W] at hi
    linarith
  have hh := boundary_packing U T E x s hT ((s : ℝ) / 2) (by positivity) hfull
  have hecard : (E.card : ℝ) ≤ 2 * (A.card - V.card) := by
    have hh := Finset.card_union_le (A \ V) ((A \ V) + ({x} : Finset G))
    rw [Finset.card_add_singleton, Finset.card_sdiff_of_subset hVA] at hh
    have hh' : (E.card : ℝ) ≤ 2 * (↑(A.card - V.card) : ℝ) := by
      dsimp [E]
      exact_mod_cast (by omega : ((A \ V) ∪ ((A \ V) + ({x} : Finset G))).card ≤ 2 * (A.card - V.card))
    rwa [Nat.cast_sub (Finset.card_le_card hVA)] at hh'
  have hbcard : ((boundary U x).card : ℝ) ≤ (boundary A x).card := by
    exact_mod_cast boundary_two_shifts A x
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hbd := mul_le_mul_of_nonneg_right hbcard (show (0 : ℝ) ≤ s / 2 by positivity)
  have hmain : ((T ∩ U).card : ℝ) * s ≤ (boundary A x).card * s + 4 * (A.card - V.card) := by
    linarith
  have heq : ((boundary A x).card + 4 * (A.card - V.card) / (s : ℝ)) * s =
      (boundary A x).card * s + 4 * (A.card - V.card) := by field_simp
  apply (mul_le_mul_iff_left₀ hs0).mp
  rw [heq]
  exact hmain

private lemma coarse_overlap {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A T : Finset G) (x b : G) (s : ℕ) (hs : 0 < s)
    (hT : Separated T x s) (hTT : T.Nonempty) :
    ((T ∩ (A ∪ (A + ({b} : Finset G)))).card : ℝ) ≤
      2 * (boundary A x).card + 2 * A.card / s := by
  let U := A ∪ (A + ({b} : Finset G))
  have hfull (t : G) (ht : t ∈ T ∩ U) (hh : backwardBlock x s t ⊆ U) :
      (s : ℝ) ≤ ((backwardBlock x s t ∩ U).card : ℝ) := by
    rw [Finset.inter_eq_left.mpr hh, hT.block_card hTT t]
  have hh := boundary_packing U T U x s hT s (Nat.cast_nonneg _) hfull
  have hb : ((boundary U x).card : ℝ) ≤ 2 * (boundary A x).card := by
    have hi := boundary_union_le A (A + ({b} : Finset G)) x
    rw [boundary_translate, Finset.card_add_singleton] at hi
    dsimp [U]
    exact_mod_cast (by omega : (boundary (A ∪ (A + ({b} : Finset G))) x).card ≤ 2 * (boundary A x).card)
  have hu : (U.card : ℝ) ≤ 2 * A.card := by
    have hi := Finset.card_union_le A (A + ({b} : Finset G))
    rw [Finset.card_add_singleton] at hi
    dsimp [U]
    exact_mod_cast (by omega : (A ∪ (A + ({b} : Finset G))).card ≤ 2 * A.card)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hb' := mul_le_mul_of_nonneg_right hb hs0.le
  have hmain : ((T ∩ U).card : ℝ) * s ≤ 2 * (boundary A x).card * s + 2 * A.card := by
    linarith
  apply (mul_le_mul_iff_left₀ hs0).mp
  have heq : (2 * (boundary A x).card + 2 * A.card / (s : ℝ)) * s =
      2 * (boundary A x).card * s + 2 * A.card := by field_simp
  rw [heq]
  exact hmain

private lemma separated_of_lifts {p : ℕ} [Fact p.Prime] (B : Finset (ZMod p))
    (t x : ZMod p) (ht : t ≠ 0) (s : ℕ) (m : ℤ) (hm : 0 < m)
    (hsm : (s : ℤ) * m < p) (f : ZMod p → ℤ)
    (hx : t * x = (m : ZMod p))
    (hf : ∀ b ∈ B, 0 ≤ f b ∧ f b < m ∧ (f b : ZMod p) = t * b) :
    Separated B x s := by
  intro b hb b' hb' i hi j hj hij
  obtain ⟨hfb, hfbm, hfbc⟩ := hf b hb
  obtain ⟨hfb', hfbm', hfbc'⟩ := hf b' hb'
  have hi0 : (0 : ℤ) ≤ i := Int.natCast_nonneg _
  have hj0 : (0 : ℤ) ≤ j := Int.natCast_nonneg _
  have hi' : (i : ℤ) < s := by exact_mod_cast hi
  have hj' : (j : ℤ) < s := by exact_mod_cast hj
  let d : ℤ := (f b - (i : ℤ) * m) - (f b' - (j : ℤ) * m)
  have hdcast : (d : ZMod p) = 0 := by
    dsimp [d]
    push_cast
    rw [hfbc, hfbc', ← hx]
    have he := congrArg (fun u : ZMod p => t * u) hij
    simp only [nsmul_eq_mul] at he
    linear_combination he
  have hdiv : (p : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hdcast
  have hdabs : |d| < (p : ℤ) := by
    dsimp [d]
    rw [abs_lt]
    have his : (i : ℤ) ≤ (s : ℤ) - 1 := by omega
    have hjs : (j : ℤ) ≤ (s : ℤ) - 1 := by omega
    constructor <;> nlinarith
  have hd0 : d = 0 := Int.eq_zero_of_abs_lt_dvd hdiv hdabs
  have heq : f b - (i : ℤ) * m = f b' - (j : ℤ) * m := sub_eq_zero.mp hd0
  have hij' : (i : ℤ) = j := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hn | hn
    · have hh : (i : ℤ) + 1 ≤ j := by omega
      nlinarith
    · have hh : (j : ℤ) + 1 ≤ i := by omega
      nlinarith
  have hijN : i = j := by exact_mod_cast hij'
  have hff : f b = f b' := by rw [hij'] at heq; exact sub_left_injective heq
  have hbb : b = b' := by
    apply mul_left_cancel₀ ht
    rw [← hfbc, ← hfbc', hff]
  exact ⟨hbb, hijN⟩

private lemma separated_endpoints {p : ℕ} [Fact p.Prime] (B : Finset (ZMod p))
    (hB : 1 < B.card) (s : ℕ) (hs : 1 ≤ s)
    (t : ZMod p) (ht : t ≠ 0)
    (hsmall : ∀ b ∈ B, ∀ b' ∈ B,
      |((t * (b - b')).valMinAbs : ℝ)| < (p : ℝ) / (4 * s)) :
    ∃ b₀ ∈ B, ∃ x : ZMod p,
      x ∈ B.image (fun b => b - b₀) ∧ x ≠ 0 ∧
      Separated ((B.image fun b => b - b₀).erase x) x s := by
  classical
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hBne.exists_mem
  let q : ZMod p → ℤ := fun b => (t * (b - a)).valMinAbs
  have hqinj : Function.Injective q := by
    intro b b' he
    apply sub_left_injective (b := a)
    apply mul_left_cancel₀ ht
    exact ZMod.injective_valMinAbs he
  obtain ⟨b₀, hb₀, hmin⟩ := Finset.exists_min_image B q hBne
  obtain ⟨b₁, hb₁, hmax⟩ := Finset.exists_max_image B q hBne
  let m := q b₁ - q b₀
  have hm : 0 < m := by
    have hle := hmin b₁ hb₁
    by_contra hn
    have hqe : q b₀ = q b₁ := by dsimp [m] at hn; omega
    have hsub : B.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro b hb b' hb'
      apply hqinj
      have hb1 := hmax b hb
      have hb0 := hmin b hb
      have hb1' := hmax b' hb'
      have hb0' := hmin b' hb'
      omega
    omega
  have hsm : (s : ℤ) * m < p := by
    have h1 := (abs_lt.mp (hsmall b₁ hb₁ a ha)).2
    have h0 := (abs_lt.mp (hsmall b₀ hb₀ a ha)).1
    have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
    have h1' : 4 * (s : ℝ) * (q b₁ : ℝ) < p := by
      have hh := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * s)).mp h1
      dsimp [q]
      nlinarith
    have h0' : -(p : ℝ) < 4 * (s : ℝ) * (q b₀ : ℝ) := by
      have hh := (neg_lt_iff_pos_add).mp h0
      have hi := mul_lt_mul_of_pos_right h0 (show (0 : ℝ) < 4 * s by positivity)
      have he : -(p / (4 * (s : ℝ))) * (4 * s) = -p := by field_simp
      rw [he] at hi
      dsimp [q]
      nlinarith
    have hh : (s : ℝ) * ((q b₁ : ℝ) - q b₀) < p := by nlinarith
    dsimp [m]
    exact_mod_cast hh
  let x := b₁ - b₀
  let f : ZMod p → ℤ := fun z => q (z + b₀) - q b₀
  have hfcast (z : ZMod p) : (f z : ZMod p) = t * z := by
    dsimp [f, q]
    push_cast
    ring
  have hx : t * x = (m : ZMod p) := by
    have hh := hfcast x
    simpa [f, x, m] using hh.symm
  have hx0 : x ≠ 0 := by
    intro hh
    have hb01 : b₁ = b₀ := sub_eq_zero.mp hh
    have hm' := hm
    simp [m, hb01] at hm'
  refine ⟨b₀, hb₀, x, Finset.mem_image.mpr ⟨b₁, hb₁, rfl⟩, hx0, ?_⟩
  apply separated_of_lifts _ t x ht s m hm hsm f hx
  intro z hz
  have hzx := (Finset.mem_erase.mp hz).1
  obtain ⟨b, hb, he⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hz).2
  have he' : z + b₀ = b := by rw [← he]; simp
  have hneq : b ≠ b₁ := by intro hh; apply hzx; rw [← he, hh]
  have hlt : q b < q b₁ := lt_of_le_of_ne (hmax b hb) (fun hh => hneq (hqinj hh))
  refine ⟨?_, ?_, hfcast z⟩
  · dsimp [f]
    rw [he']
    exact sub_nonneg.mpr (hmin b hb)
  · dsimp [f, m]
    rw [he']
    omega

private lemma overlap_double_count {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B U : Finset G) :
    ∑ b ∈ B, ((A + ({b} : Finset G)) ∩ U).card =
      ∑ a ∈ A, ((({a} : Finset G) + B) ∩ U).card := by
  simp_rw [card_translate_inter]
  have hh := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun a b => a + b ∈ U) (s := A) (t := B)
  dsimp [Finset.bipartiteAbove, Finset.bipartiteBelow] at hh
  rw [hh.symm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [add_comm ({a} : Finset G), card_translate_inter]
  congr 1
  ext b
  simp [add_comm]

private lemma union_sum_identity {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B U : Finset G) :
    (∑ b ∈ B, ((U ∪ (A + ({b} : Finset G))).card : ℝ)) +
      ∑ a ∈ A, (((({a} : Finset G) + B) ∩ U).card : ℝ) =
        (B.card : ℝ) * (U.card + A.card) := by
  have he : ∑ a ∈ A, (((({a} : Finset G) + B) ∩ U).card : ℝ) =
      ∑ b ∈ B, (((A + ({b} : Finset G)) ∩ U).card : ℝ) := by
    exact_mod_cast (overlap_double_count A B U).symm
  rw [he, ← Finset.sum_add_distrib]
  have hh (b : G) : ((U ∪ (A + ({b} : Finset G))).card : ℝ) +
      (((A + ({b} : Finset G)) ∩ U).card : ℝ) = U.card + A.card := by
    have hi := Finset.card_union_add_card_inter U (A + ({b} : Finset G))
    rw [Finset.inter_comm, Finset.card_add_singleton] at hi
    exact_mod_cast hi
  simp_rw [hh]
  simp only [Finset.sum_const, nsmul_eq_mul]

private lemma average_union_upper {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B U : Finset G) (hA : A.Nonempty) (hAB : A.card = B.card)
    (M q : ℝ)
    (hM : ∀ b ∈ B, ((U ∪ (A + ({b} : Finset G))).card : ℝ) ≤ M)
    (hq : ∀ a ∈ A, (((({a} : Finset G) + B) ∩ U).card : ℝ) ≤ q) :
    (U.card : ℝ) + A.card ≤ M + q := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have h1 : ∑ b ∈ B, ((U ∪ (A + ({b} : Finset G))).card : ℝ) ≤ (B.card : ℝ) * M := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hM
  have h2 : ∑ a ∈ A, (((({a} : Finset G) + B) ∩ U).card : ℝ) ≤ (A.card : ℝ) * q := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hq
  have he := union_sum_identity A B U
  rw [← hAB] at he h1
  have hh : (A.card : ℝ) * (U.card + A.card) ≤ A.card * (M + q) := by nlinarith
  exact (mul_le_mul_iff_right₀ hn).mp hh

private lemma erase_overlap_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B U : Finset G) (a x : G) :
    ((({a} : Finset G) + B) ∩ U).card ≤
      ((({a} : Finset G) + B.erase x) ∩ U).card + 1 := by
  have hsub : (({a} : Finset G) + B) ∩ U ⊆
      insert (a + x) ((({a} : Finset G) + B.erase x) ∩ U) := by
    intro z hz
    have hz' := Finset.mem_inter.mp hz
    obtain ⟨v, hv, b, hb, he⟩ := Finset.mem_add.mp hz'.1
    have hv' := Finset.mem_singleton.mp hv
    rw [hv'] at he
    by_cases hbx : b = x
    · rw [← he, hbx]
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_add.mpr ⟨a, Finset.mem_singleton_self _, b,
          Finset.mem_erase.mpr ⟨hbx, hb⟩, he⟩, hz'.2⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private lemma union_three_zero {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (b c : G) :
    (A ∪ (A + ({b} : Finset G))) ∪ (A + ({c} : Finset G)) =
      A + ({0, b, c} : Finset G) := by
  have hzero : A + ({(0 : G)} : Finset G) = A := add_zero A
  nth_rw 1 [← hzero]
  rw [← Finset.add_union, ← Finset.add_union]
  congr 1
  ext z
  simp

private lemma core_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty) (hAB : A.card = B.card)
    (hD : (B - B).card ≤ 8 * A.card) (x : G) :
    let U := A ∪ (A + ({x} : Finset G))
    let V := A.filter fun a => (A.card : ℝ) / 100 ≤ ((B.filter fun b => a + b ∈ U).card : ℝ)
    (V + B).card ≤ 1600 * A.card := by
  classical
  intro U V
  have hh := popular_sum_bound V B U ((A.card : ℝ) / 100)
    (fun a ha => (Finset.mem_filter.mp ha).2)
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hU : (U.card : ℝ) ≤ 2 * A.card := by
    have hi := Finset.card_union_le A (A + ({x} : Finset G))
    rw [Finset.card_add_singleton] at hi
    dsimp [U]
    exact_mod_cast (by omega : (A ∪ (A + ({x} : Finset G))).card ≤ 2 * A.card)
  have hD' : ((B - B).card : ℝ) ≤ 8 * A.card := by exact_mod_cast hD
  have hposU : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
  have hposD : (0 : ℝ) ≤ (B - B).card := Nat.cast_nonneg _
  have hb : (U.card : ℝ) * (B - B).card ≤ 16 * (A.card : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hU hposD
    have h2 := mul_le_mul_of_nonneg_left hD' (show (0 : ℝ) ≤ 2 * A.card by positivity)
    nlinarith
  have hh' : ((V + B).card : ℝ) ≤ 1600 * A.card := by nlinarith
  exact_mod_cast hh'

private lemma core_overlap_sum {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B V U : Finset G) (x : G) (hVA : V ⊆ A) (q : ℝ)
    (hin : ∀ a ∈ V, (((({a} : Finset G) + B.erase x) ∩ U).card : ℝ) ≤ q)
    (hout : ∀ a ∈ A \ V, (((({a} : Finset G) + B.erase x) ∩ U).card : ℝ) ≤ (A.card : ℝ) / 100) :
    (∑ a ∈ A, (((({a} : Finset G) + B.erase x) ∩ U).card : ℝ)) ≤
      (V.card : ℝ) * q + ((A.card : ℝ) - V.card) * (A.card / 100) := by
  rw [← Finset.sum_sdiff hVA]
  have h1 : ∑ a ∈ V, (((({a} : Finset G) + B.erase x) ∩ U).card : ℝ) ≤ V.card * q := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hin
  have h2 : ∑ a ∈ A \ V, (((({a} : Finset G) + B.erase x) ∩ U).card : ℝ) ≤
      ((A \ V).card : ℝ) * (A.card / 100) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hout
  rw [Finset.card_sdiff_of_subset hVA, Nat.cast_sub (Finset.card_le_card hVA)] at h2
  linarith

private lemma separated_forces_three {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty) (hAB : A.card = B.card) (hB : 2 ≤ B.card)
    (hzero : (0 : G) ∈ B) (x : G) (hx : x ∈ B)
    (hsep : Separated (B.erase x) x 20000) (hD : (B - B).card ≤ 8 * A.card) :
    ∃ b ∈ B, ∃ b' ∈ B, ∃ b'' ∈ B,
      2 * A.card - 1 ≤ (A + ({b, b', b''} : Finset G)).card := by
  classical
  by_contra! hbad
  let N : ℝ := A.card
  have hN : 2 ≤ N := by dsimp [N]; exact_mod_cast (hAB ▸ hB)
  have hN0 : 0 < N := by linarith
  have htrip (b : G) (hb : b ∈ B) (b' : G) (hb' : b' ∈ B) (b'' : G) (hb'' : b'' ∈ B) :
      ((A + ({b, b', b''} : Finset G)).card : ℝ) ≤ 2 * N - 2 := by
    have hh := hbad b hb b' hb' b'' hb''
    have hi : (A + ({b, b', b''} : Finset G)).card + 2 ≤ 2 * A.card := by omega
    have hi' : ((A + ({b, b', b''} : Finset G)).card : ℝ) + 2 ≤ 2 * N := by
      dsimp [N]
      exact_mod_cast hi
    linarith
  let U := A ∪ (A + ({x} : Finset G))
  let r : ℝ := (boundary A x).card
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hU : (U.card : ℝ) = N + r := by
    dsimp [U, N, r]
    exact_mod_cast boundary_union_card A x
  have hpair : (U.card : ℝ) ≤ 2 * N - 2 := by
    have hh := htrip 0 hzero x hx x hx
    have he : A + ({0, x, x} : Finset G) = U := by
      rw [← union_three_zero]
      dsimp [U]
      rw [Finset.union_assoc, Finset.union_self]
    rwa [he] at hh
  have hrN : r ≤ N - 2 := by linarith
  have hB' : (B.erase x).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hx]
    omega
  have hBc : ((B.erase x).card : ℝ) = N - 1 := by
    rw [Finset.card_erase_of_mem hx, Nat.cast_sub (by omega : 1 ≤ B.card), ← hAB]
    simp only [N, Nat.cast_one]
  have hT (a : G) : Separated (({a} : Finset G) + B.erase x) x 20000 := hsep.translate a
  have hTn (a : G) : ((({a} : Finset G) + B.erase x)).Nonempty :=
    (Finset.singleton_nonempty a).add hB'
  by_cases hlarge : (3 / 100 : ℝ) * (N - 1) ≤ r
  · let V := A.filter fun a => N / 100 ≤ ((B.filter fun b => a + b ∈ U).card : ℝ)
    have hVA : V ⊆ A := Finset.filter_subset _ _
    have hVbound : (V + B).card ≤ 1600 * A.card := core_bound A B hA hAB hD x
    have hL : ((V + B.erase x).card : ℝ) ≤ 3200 * (B.erase x).card := by
      have hi : (V + B.erase x).card ≤ 1600 * A.card :=
        (Finset.card_le_card (Finset.add_subset_add_left (Finset.erase_subset _ _))).trans hVbound
      have hi' : ((V + B.erase x).card : ℝ) ≤ 1600 * N := by dsimp [N]; exact_mod_cast hi
      rw [hBc]
      linarith
    have hout (a : G) (ha : a ∈ A \ V) :
        (((({a} : Finset G) + B.erase x) ∩ U).card : ℝ) ≤ N / 100 := by
      have hn : ¬ N / 100 ≤ ((B.filter fun b => a + b ∈ U).card : ℝ) := by
        intro hh
        exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, hh⟩)
      have he : ((({a} : Finset G) + B) ∩ U).card = (B.filter fun b => a + b ∈ U).card := by
        rw [add_comm ({a} : Finset G), card_translate_inter]
        congr 1
        ext b
        simp [add_comm]
      have hi : ((({a} : Finset G) + B.erase x) ∩ U).card ≤ ((({a} : Finset G) + B) ∩ U).card :=
        Finset.card_le_card (Finset.inter_subset_inter_right
          (Finset.add_subset_add_left (Finset.erase_subset _ _)))
      rw [he] at hi
      exact (show (((({a} : Finset G) + B.erase x) ∩ U).card : ℝ) ≤
        (B.filter fun b => a + b ∈ U).card from by exact_mod_cast hi).trans (not_le.mp hn).le
    have hin (a : G) (ha : a ∈ V) :
        (((({a} : Finset G) + B.erase x) ∩ U).card : ℝ) ≤ r + 4 * (N - V.card) / 20000 := by
      exact packing_overlap A V _ (B.erase x) x 20000 (by norm_num)
        hVA hsep hB' (hT a) (hTn a) 3200 hL (by norm_num)
    have hu := core_overlap_sum A B V U x hVA (r + 4 * (N - V.card) / 20000) hin hout
    have hl : (∑ b ∈ B.erase x, ((U ∪ (A + ({b} : Finset G))).card : ℝ)) ≤
        (B.erase x).card * (2 * N - 2) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro b hb
      change (((A ∪ (A + ({x} : Finset G))) ∪ (A + ({b} : Finset G))).card : ℝ) ≤ _
      rw [union_three_zero]
      exact htrip 0 hzero x hx b (Finset.mem_of_mem_erase hb)
    have he := union_sum_identity A (B.erase x) U
    rw [hBc, hU] at he
    rw [hBc] at hl
    change _ = (N - 1) * (N + r + N) at he
    let v : ℝ := V.card
    have hv0 : 0 ≤ v := Nat.cast_nonneg _
    have hvN : v ≤ N := by dsimp [v, N]; exact_mod_cast Finset.card_le_card hVA
    have hbad0 : 0 ≤ N - v := by linarith
    have hcoef : N / 100 + 4 * v / 20000 ≤ r := by nlinarith
    have hcharge := mul_le_mul_of_nonneg_right hcoef hbad0
    have hineq : 2 * (N - 1) ≤ r + (N - v) * (N / 100 + 4 * v / 20000 - r) := by
      dsimp [v]
      change _ ≤ (V.card : ℝ) * (r + 4 * (N - V.card) / 20000) +
        (N - V.card) * (N / 100) at hu
      nlinarith [he, hu, hl]
    nlinarith
  · have hsmall : r < (3 / 100 : ℝ) * (N - 1) := lt_of_not_ge hlarge
    let q : ℝ := 2 * r + 2 * N / 20000 + 1
    have hq (b a : G) : (((({a} : Finset G) + B) ∩ (A ∪ (A + ({b} : Finset G)))).card : ℝ) ≤ q := by
      have hi := coarse_overlap A (({a} : Finset G) + B.erase x) x b 20000
        (by norm_num) (hT a) (hTn a)
      have he := erase_overlap_le B (A ∪ (A + ({b} : Finset G))) a x
      have he' : (((({a} : Finset G) + B) ∩ (A ∪ (A + ({b} : Finset G)))).card : ℝ) ≤
          (((({a} : Finset G) + B.erase x) ∩ (A ∪ (A + ({b} : Finset G)))).card : ℝ) + 1 := by
        exact_mod_cast he
      dsimp [q, r, N]
      linarith
    have hbnd (b : G) (hb : b ∈ B) : ((A ∪ (A + ({b} : Finset G))).card : ℝ) ≤ N - 2 + q := by
      have hh := average_union_upper A B (A ∪ (A + ({b} : Finset G))) hA hAB
        (2 * N - 2) q (fun c hc => by rw [union_three_zero]; exact htrip 0 hzero b hb c hc)
        (fun a ha => hq b a)
      change _ + N ≤ _ at hh
      linarith
    have hqa (a : G) (ha : a ∈ A) : (((({a} : Finset G) + B) ∩ A).card : ℝ) ≤ q := by
      have hz : A + ({(0 : G)} : Finset G) = A := add_zero A
      simpa only [hz, Finset.union_self] using hq 0 a
    have hh := average_union_upper A B A hA hAB (N - 2 + q) q hbnd hqa
    change N + N ≤ _ at hh
    dsimp [q] at hh
    nlinarith

private lemma difference_translate {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (a : G) :
    (B.image fun b => b - a) - (B.image fun b => b - a) = B - B := by
  ext z
  constructor
  · intro hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.mp hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hv
    have he : b - a - (b' - a) = b - b' := by abel
    rw [he]
    exact Finset.sub_mem_sub hb hb'
  · intro hz
    obtain ⟨b, hb, b', hb', rfl⟩ := Finset.mem_sub.mp hz
    exact Finset.mem_sub.mpr
      ⟨b - a, Finset.mem_image.mpr ⟨b, hb, rfl⟩,
        b' - a, Finset.mem_image.mpr ⟨b', hb', rfl⟩, by abel⟩

private lemma sumset_translate {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A C : Finset G) (a : G) :
    A + (C.image fun c => c - a) = (A + C).image (fun z => z - a) := by
  ext z
  constructor
  · intro hz
    obtain ⟨b, hb, v, hv, he⟩ := Finset.mem_add.mp hz
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨b + c, Finset.add_mem_add hb hc, by rw [← he]; abel⟩
  · intro hz
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hz
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp hu
    exact Finset.mem_add.mpr
      ⟨b, hb, c - a, Finset.mem_image.mpr ⟨c, hc, rfl⟩, by rw [← he]; abel⟩

private lemma prime_three_translates :
    ∃ α : ℝ, 0 < α ∧ ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)),
      A.Nonempty → B.Nonempty → A.card = B.card → (A.card : ℝ) ≤ α * p →
      ∃ b ∈ B, ∃ b' ∈ B, ∃ b'' ∈ B,
        2 * A.card - 1 ≤ (A + ({b, b', b''} : Finset (ZMod p))).card := by
  obtain ⟨α, hα, hrect⟩ := rectify_bounded_difference 8 20000 (by norm_num) (by norm_num)
  refine ⟨α, hα, ?_⟩
  intro p hp A B hA hB hAB hdens
  by_cases hsmall : B.card ≤ 1
  · obtain ⟨b, hb⟩ := hB
    refine ⟨b, hb, b, hb, b, hb, ?_⟩
    have hAc : A.card ≤ 1 := hAB.trans_le hsmall
    have he : ({b, b, b} : Finset (ZMod p)) = {b} := by simp
    rw [he, Finset.card_add_singleton]
    omega
  have htwo : 2 ≤ B.card := by omega
  by_contra! hbad
  have htrip (b : ZMod p) (hb : b ∈ B) (b' : ZMod p) (hb' : b' ∈ B)
      (b'' : ZMod p) (hb'' : b'' ∈ B) :
      ((A + ({b, b', b''} : Finset (ZMod p))).card : ℝ) ≤ 2 * A.card := by
    have hh := hbad b hb b' hb' b'' hb''
    exact_mod_cast (by omega : (A + ({b, b', b''} : Finset (ZMod p))).card ≤ 2 * A.card)
  have hD : (B - B).card ≤ 8 * A.card := no_three_implies_difference A B hA htrip
  have hD' : (B - B).card ≤ 8 * B.card := by simpa only [hAB] using hD
  obtain ⟨t, ht, hclose⟩ := hrect p B hB hD' (by simpa only [hAB] using hdens)
  obtain ⟨b₀, hb₀, x, hx, hx0, hsep⟩ := separated_endpoints B (by omega) 20000
    (by norm_num) t ht hclose
  let B' := B.image fun b => b - b₀
  have hB'c : B'.card = B.card := Finset.card_image_of_injective _ sub_left_injective
  have hB'zero : (0 : ZMod p) ∈ B' := Finset.mem_image.mpr ⟨b₀, hb₀, sub_self _⟩
  have hB'D : (B' - B').card ≤ 8 * A.card := by
    dsimp [B']
    rw [difference_translate]
    exact hD
  obtain ⟨u, hu, v, hv, w, hw, huv⟩ := separated_forces_three A B' hA
    (hAB.trans hB'c.symm) (by omega) hB'zero x hx hsep hB'D
  obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hu
  obtain ⟨b', hb', he'⟩ := Finset.mem_image.mp hv
  obtain ⟨b'', hb'', he''⟩ := Finset.mem_image.mp hw
  have himage : ({b, b', b''} : Finset (ZMod p)).image (fun b => b - b₀) = {u, v, w} := by
    simp only [Finset.image_insert, Finset.image_singleton, he, he', he'']
  have hcard : (A + ({u, v, w} : Finset (ZMod p))).card =
      (A + ({b, b', b''} : Finset (ZMod p))).card := by
    rw [← himage, sumset_translate]
    exact Finset.card_image_of_injective _ sub_left_injective
  rw [hcard] at huv
  exact (hbad b hb b' hb' b'' hb'').not_ge huv

/-- There is an absolute `α > 0` such that, for prime `p` and nonempty finsets `A` and `B` in
`ZMod p` of common size `n ≤ α * p`, some subset `B₃` of `B` with at most three elements
satisfies `2 * n - 1 ≤ (A + B₃).card`.

This is Theorem 1.3 of Fox, Luo, Pham and Zhou (arXiv:2210.07196v1). -/
public theorem exists_subset_card_le_three_with_large_sumset :
    ∃ α : ℝ, 0 < α ∧ ∀ (p n : ℕ), p.Prime →
      ∀ (A B : Finset (ZMod p)), A.Nonempty → B.Nonempty →
        A.card = n → B.card = n → (n : ℝ) ≤ α * p →
        ∃ B₃ : Finset (ZMod p), B₃ ⊆ B ∧ B₃.card ≤ 3 ∧
          2 * n - 1 ≤ (A + B₃).card := by
  obtain ⟨α, hα, hmain⟩ := prime_three_translates
  refine ⟨α, hα, ?_⟩
  intro p n hp A B hA hB hAn hBn hdens
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, hb, b', hb', b'', hb'', hh⟩ := hmain p A B hA hB
    (hAn.trans hBn.symm) (by simpa only [hAn] using hdens)
  refine ⟨{b, b', b''}, ?_, Finset.card_le_three, ?_⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  · simpa only [hAn] using hh

end ZMod
