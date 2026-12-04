/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Wronskian

import MathlibExt.Algebra.Polynomial.WronskianComposition
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Complex polynomial pairs with real critical points

Theorem 1 of Alex Eremenko and Andrei Gabrielov's *Elementary proof of the B. and M.
Shapiro conjecture for rational functions* (arXiv:math/0512370v1) in polynomial coordinates.

The proof is copied from this repository's formalization of Eremenko and Gabrielov's paper,
`FormalizedPapers/AlgebraicGeometry/EremenkoGabrielov2005/RealCriticalPoints/Reality.lean`.
It uses finite-spin operators to obtain a polynomial differential equation with real
coefficients, then uses Taylor translation and reflection to handle arbitrary degrees and
critical multiplicities.
-/

namespace Polynomial

open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CriticalReality

private abbrev Spin (ι : Type*) := Finset ι → ℂ

private def lower {ι : Type*} [DecidableEq ι] (i : ι) : Module.End ℂ (Spin ι) where
  toFun v s := if i ∈ s then v (s.erase i) else 0
  map_add' v w := by ext s; by_cases h : i ∈ s <;> simp [h]
  map_smul' c v := by ext s; by_cases h : i ∈ s <;> simp [h]

private def raise {ι : Type*} [DecidableEq ι] (i : ι) : Module.End ℂ (Spin ι) where
  toFun v s := if i ∈ s then 0 else v (insert i s)
  map_add' v w := by ext s; by_cases h : i ∈ s <;> simp [h]
  map_smul' c v := by ext s; by_cases h : i ∈ s <;> simp [h]

private def diagonal {ι : Type*} [DecidableEq ι] (i : ι) : Module.End ℂ (Spin ι) where
  toFun v s := if i ∈ s then -v s else v s
  map_add' v w := by ext s; by_cases h : i ∈ s <;> simp [h, add_comm]
  map_smul' c v := by ext s; by_cases h : i ∈ s <;> simp [h]

private lemma lower_apply {ι : Type*} [DecidableEq ι] (i : ι) (v : Spin ι) (s : Finset ι) :
    lower i v s = if i ∈ s then v (s.erase i) else 0 := rfl

private lemma lower_comm {ι : Type*} [DecidableEq ι] (i j : ι) : lower i * lower j = lower j * lower i := by
  apply LinearMap.ext
  intro v
  funext s
  by_cases hij : i = j
  · subst j; rfl
  · by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
      simp [lower_apply, hi, hj, hij, Ne.symm hij,
        Finset.erase_right_comm]

private lemma raise_lower {ι : Type*} [DecidableEq ι] (i j : ι) :
    raise i * lower j - lower j * raise i = if i = j then diagonal i else 0 := by
  apply LinearMap.ext
  intro v
  funext s
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ s <;>
      simp [raise, lower_apply, diagonal, hi,
        Finset.insert_eq_of_mem, Finset.erase_eq_of_notMem]
  · by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
      simp [raise, lower_apply,
        hi, hj, hij, Ne.symm hij, Finset.erase_insert_of_ne]

private lemma diagonal_lower {ι : Type*} [DecidableEq ι] (i j : ι) :
    diagonal i * lower j - lower j * diagonal i =
      if i = j then (-2 : ℂ) • lower i else 0 := by
  apply LinearMap.ext
  intro v
  funext s
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ s <;>
      simp [lower_apply, diagonal, hi]
    ring
  · by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
      simp [lower_apply, diagonal, hi, hj,
        hij]

private def lowering {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℂ) : Module.End ℂ (Spin ι) := ∑ i, w i • lower i

private def raising {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℂ) : Module.End ℂ (Spin ι) := ∑ i, w i • raise i

private def diagonalSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℂ) : Module.End ℂ (Spin ι) := ∑ i, w i • diagonal i

private lemma lowering_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u w : ι → ℂ) : Commute (lowering u) (lowering w) := by
  apply Commute.sum_left
  intro i hi
  apply Commute.sum_right
  intro j hj
  exact (show Commute (lower i) (lower j) from lower_comm i j).smul_left _ |>.smul_right _

private lemma raise_lowering {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (w : ι → ℂ) :
    raise i * lowering w - lowering w * raise i = w i • diagonal i := by
  calc
    _ = ∑ j, w j • (raise i * lower j - lower j * raise i) := by
      simp only [lowering, Finset.mul_sum, Finset.sum_mul, smul_sub,
        Finset.sum_sub_distrib, mul_smul_comm, smul_mul_assoc]
    _ = _ := by simp [raise_lower, smul_ite]

private lemma diagonal_lowering {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (w : ι → ℂ) :
    diagonal i * lowering w - lowering w * diagonal i = (-2 * w i) • lower i := by
  calc
    _ = ∑ j, w j • (diagonal i * lower j - lower j * diagonal i) := by
      simp only [lowering, Finset.mul_sum, Finset.sum_mul, smul_sub,
        Finset.sum_sub_distrib, mul_smul_comm, smul_mul_assoc]
    _ = _ := by
      simp only [diagonal_lower, smul_ite, smul_smul, mul_neg, neg_smul, smul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_comm]
      apply LinearMap.ext
      intro v
      funext s
      simp only [LinearMap.smul_apply, LinearMap.neg_apply, Pi.smul_apply, Pi.neg_apply,
        smul_eq_mul]
      ring

private lemma raising_lowering {ι : Type*} [Fintype ι] [DecidableEq ι] (u w : ι → ℂ) :
    raising u * lowering w - lowering w * raising u = diagonalSum (fun i => u i * w i) := by
  calc
    _ = ∑ i, u i • (raise i * lowering w - lowering w * raise i) := by
      simp only [raising, Finset.sum_mul, Finset.mul_sum, smul_sub,
        Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm]
    _ = _ := by simp only [raise_lowering, smul_smul, diagonalSum]

private lemma diagonalSum_lowering {ι : Type*} [Fintype ι] [DecidableEq ι] (u w : ι → ℂ) :
    diagonalSum u * lowering w - lowering w * diagonalSum u =
      (-2 : ℂ) • lowering (fun i => u i * w i) := by
  calc
    _ = ∑ i, u i • (diagonal i * lowering w - lowering w * diagonal i) := by
      simp only [diagonalSum, Finset.sum_mul, Finset.mul_sum, smul_sub,
        Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm]
    _ = _ := by
      simp_rw [diagonal_lowering]
      simp only [lowering, Finset.smul_sum, smul_smul]
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      ring

private def vacuum {ι : Type*} [DecidableEq ι] : Spin ι := fun s => if s = ∅ then 1 else 0

private lemma raising_vacuum {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℂ) : raising w vacuum = 0 := by
  funext s
  simp [raising, raise, vacuum]

private lemma diagonalSum_vacuum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℂ) : diagonalSum w vacuum = (∑ i, w i) • vacuum := by
  funext s
  by_cases hs : s = ∅
  · subst s; simp [diagonalSum, diagonal, vacuum]
  · simp [diagonalSum, diagonal, vacuum, hs]

private def lowerProduct {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*}
    (w : κ → ι → ℂ) (s : Finset κ) : Module.End ℂ (Spin ι) :=
  s.noncommProd (fun a => lowering (w a)) (fun _ _ _ _ _ => lowering_comm _ _)

private def vector {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*}
    (w : κ → ι → ℂ) (s : Finset κ) : Spin ι := lowerProduct w s vacuum

private lemma lowerProduct_empty {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*}
    (w : κ → ι → ℂ) : lowerProduct w ∅ = 1 := by
  classical
  exact Finset.noncommProd_empty _ _

private lemma lowerProduct_insert {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [DecidableEq κ]
    (w : κ → ι → ℂ) (s : Finset κ) (a : κ) (ha : a ∉ s) :
    lowerProduct w (insert a s) = lowering (w a) * lowerProduct w s := by
  exact Finset.noncommProd_insert_of_notMem _ _ _ _ ha

private lemma vector_empty {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*}
    (w : κ → ι → ℂ) : vector w ∅ = vacuum := by
  classical
  rw [vector, lowerProduct_empty, one_apply_eq_self]

private lemma vector_insert {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [DecidableEq κ]
    (w : κ → ι → ℂ) (s : Finset κ) (a : κ) (ha : a ∉ s) :
    vector w (insert a s) = lowering (w a) (vector w s) := by
  rw [vector, lowerProduct_insert w s a ha, mul_apply_eq_comp, vector]

private lemma lowering_vector_erase {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [DecidableEq κ]
    (w : κ → ι → ℂ) (s : Finset κ) (a : κ) (ha : a ∈ s) :
    lowering (w a) (vector w (s.erase a)) = vector w s := by
  rw [← vector_insert w (s.erase a) a (Finset.notMem_erase _ _), Finset.insert_erase ha]

private lemma lowering_lowering_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (u w : ι → ℂ) (v : Spin ι) :
    lowering u (lowering w v) = lowering w (lowering u v) :=
  LinearMap.congr_fun (lowering_comm u w).eq v

private lemma diagonalSum_vector {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [DecidableEq κ]
    (u : ι → ℂ) (w : κ → ι → ℂ) (s : Finset κ) :
    diagonalSum u (vector w s) = (∑ i, u i) • vector w s -
      2 • ∑ a ∈ s, lowering (fun i => u i * w a i) (vector w (s.erase a)) := by
  induction s using Finset.induction_on with
  | empty => simp [vector_empty, diagonalSum_vacuum]
  | @insert a s ha ih =>
    have hc := LinearMap.congr_fun (diagonalSum_lowering u (w a)) (vector w s)
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at hc
    rw [sub_eq_iff_eq_add] at hc
    rw [vector_insert w s a ha, hc, ih, map_sub, map_smul, map_nsmul, map_sum,
      Finset.sum_insert ha, Finset.erase_insert ha]
    have hh : ∑ b ∈ s, lowering (w a)
        (lowering (fun i => u i * w b i) (vector w (s.erase b))) =
        ∑ b ∈ s, lowering (fun i => u i * w b i)
          (vector w ((insert a s).erase b)) := by
      apply Finset.sum_congr rfl
      intro b hb
      have hab : a ≠ b := fun h => ha (h ▸ hb)
      rw [Finset.erase_insert_of_ne hab,
        vector_insert w (s.erase b) a (fun h => ha (Finset.mem_of_mem_erase h)),
        lowering_lowering_apply]
    rw [hh]
    module

private def pairing {ι : Type*} [Fintype ι] (v w : Spin ι) : ℂ := ∑ s, star (v s) * w s

private def mass {ι : Type*} [Fintype ι] (v : Spin ι) : ℝ := ∑ s, Complex.normSq (v s)

private lemma pairing_self {ι : Type*} [Fintype ι] (v : Spin ι) : pairing v v = (mass v : ℂ) := by
  classical
  simp only [pairing, mass, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [mul_comm]
  exact Complex.mul_conj _

private lemma mass_nonneg {ι : Type*} [Fintype ι] (v : Spin ι) : 0 ≤ mass v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private lemma mass_eq_zero {ι : Type*} [Fintype ι] (v : Spin ι) : mass v = 0 ↔ v = 0 := by
  classical
  constructor
  · intro h
    funext s
    have hh := (Finset.sum_eq_zero_iff_of_nonneg
      (fun t (_ : t ∈ (Finset.univ : Finset (Finset ι))) => Complex.normSq_nonneg (v t))).mp h
    exact Complex.normSq_eq_zero.mp (hh s (Finset.mem_univ _))
  · rintro rfl
    simp [mass]

private lemma pairing_add_right {ι : Type*} [Fintype ι]
    (u v w : Spin ι) : pairing u (v + w) = pairing u v + pairing u w := by
  classical
  simp [pairing, mul_add, Finset.sum_add_distrib]

private lemma pairing_neg_right {ι : Type*} [Fintype ι] (u v : Spin ι) : pairing u (-v) = -pairing u v := by
  classical
  simp [pairing]

private lemma pairing_smul_right {ι : Type*} [Fintype ι]
    (u v : Spin ι) (c : ℂ) : pairing u (c • v) = c * pairing u v := by
  classical
  simp [pairing, Finset.mul_sum, mul_left_comm]

private lemma pairing_smul_left {ι : Type*} [Fintype ι] (u v : Spin ι) (c : ℂ) :
    pairing (c • u) v = star c * pairing u v := by
  classical
  simp [pairing, Finset.mul_sum, mul_assoc]

private lemma pairing_sum_right {ι : Type*} [Fintype ι]
    {α : Type*} (s : Finset α) (u : Spin ι) (v : α → Spin ι) :
    pairing u (∑ a ∈ s, v a) = ∑ a ∈ s, pairing u (v a) := by
  classical
  simp only [pairing, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma pairing_sum_left {ι : Type*} [Fintype ι]
    {α : Type*} (s : Finset α) (u : α → Spin ι) (v : Spin ι) :
    pairing (∑ a ∈ s, u a) v = ∑ a ∈ s, pairing (u a) v := by
  classical
  simp only [pairing, Finset.sum_apply, star_sum, Finset.sum_mul]
  exact Finset.sum_comm

private def flip {ι : Type*} [DecidableEq ι]
    (i : ι) (s : Finset ι) : Finset ι := if i ∈ s then s.erase i else insert i s

private lemma flip_involutive {ι : Type*} [DecidableEq ι] (i : ι) : Function.Involutive (flip i) := by
  intro s
  by_cases h : i ∈ s
  · simp [flip, h, Finset.insert_erase h]
  · simp [flip, h]

private lemma pairing_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (v w : Spin ι) : pairing v (lower i w) = pairing (raise i v) w := by
  unfold pairing
  let e : Finset ι ≃ Finset ι :=
    ⟨flip i, flip i, flip_involutive i, flip_involutive i⟩
  apply Fintype.sum_equiv e
  intro s
  by_cases hi : i ∈ s
  · simp [e, flip, lower_apply, raise, hi, Finset.insert_erase hi]
  · simp [e, flip, lower_apply, raise, hi]

private lemma pairing_conj {ι : Type*} [Fintype ι] (v w : Spin ι) : star (pairing v w) = pairing w v := by
  classical
  simp [pairing, mul_comm]

private lemma pairing_raise {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (v w : Spin ι) : pairing v (raise i w) = pairing (lower i v) w := by
  have h := congrArg star (pairing_lower i w v)
  simpa [pairing_conj] using h.symm

private lemma pairing_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (v w : Spin ι) :
    pairing v (diagonal i w) = pairing (diagonal i v) w := by
  unfold pairing
  apply Finset.sum_congr rfl
  intro s hs
  by_cases hi : i ∈ s <;> simp [diagonal, hi]

private lemma pairing_lowering {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℂ) (v w : Spin ι) :
    pairing v (lowering u w) = pairing (raising (fun i => star (u i)) v) w := by
  simp only [lowering, raising, LinearMap.sum_apply, LinearMap.smul_apply,
    pairing_sum_right, pairing_sum_left, pairing_smul_right, pairing_smul_left,
    star_star, pairing_lower]

private lemma pairing_raising {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℂ) (v w : Spin ι) :
    pairing v (raising u w) = pairing (lowering (fun i => star (u i)) v) w := by
  simp only [lowering, raising, LinearMap.sum_apply, LinearMap.smul_apply,
    pairing_sum_right, pairing_sum_left, pairing_smul_right, pairing_smul_left,
    star_star, pairing_raise]

private lemma pairing_diagonalSum {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℂ) (v w : Spin ι) :
    pairing v (diagonalSum u w) = pairing (diagonalSum (fun i => star (u i)) v) w := by
  simp only [diagonalSum, LinearMap.sum_apply, LinearMap.smul_apply,
    pairing_sum_right, pairing_sum_left, pairing_smul_right, pairing_smul_left,
    star_star, pairing_diagonal]

private def Pure {ι : Type*} (k : ℕ) (v : Spin ι) : Prop := ∀ s, s.card ≠ k → v s = 0

private lemma pure_vacuum {ι : Type*} [DecidableEq ι] : Pure 0 (vacuum : Spin ι) := by
  intro s hs
  simp [vacuum, Finset.card_eq_zero.not.mp hs]

private lemma pure_lowering {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {v : Spin ι} (hv : Pure k v) (w : ι → ℂ) :
    Pure (k + 1) (lowering w v) := by
  intro s hs
  simp only [lowering, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases his : i ∈ s
  · rw [lower_apply, ite_eq_left his, hv (s.erase i), mul_zero]
    have hc := Finset.card_erase_add_one his
    omega
  · simp [lower_apply, his]

private lemma pure_vector {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*}
    (w : κ → ι → ℂ) (s : Finset κ) : Pure s.card (vector w s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [vector_empty] using (pure_vacuum (ι := ι))
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, vector_insert w s a ha]
    exact pure_lowering ih _

private lemma diagonal_one_pure {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {v : Spin ι} (hv : Pure k v) :
    diagonalSum (fun _ => 1) v = ((Fintype.card ι : ℂ) - 2 * k) • v := by
  funext s
  by_cases hs : s.card = k
  · have h : (∑ i : ι, if i ∈ s then (1 : ℂ) else 0) = s.card := by simp
    simp only [diagonalSum, LinearMap.sum_apply, one_smul,
      Finset.sum_apply, diagonal, Pi.smul_apply, smul_eq_mul]
    calc
      _ = ∑ i : ι, (v s - 2 * (if i ∈ s then (1 : ℂ) else 0) * v s) := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases his : i ∈ s <;> simp [his]
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, h, hs]
        ring
  · have hvs := hv s hs
    simp [diagonalSum, diagonal, hvs]

private lemma lowering_one_injective_pure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {v : Spin ι} (hv : Pure k v)
    (hk : 2 * k < Fintype.card ι) (h : lowering (fun _ => 1) v = 0) : v = 0 := by
  have hc := LinearMap.congr_fun (raising_lowering (fun _ : ι => 1) (fun _ => 1)) v
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, one_mul] at hc
  rw [diagonal_one_pure hv, h, map_zero, zero_sub] at hc
  have hh := congrArg (fun w => pairing v w) hc
  have he : (fun _ : ι => star (1 : ℂ)) = (fun _ => (1 : ℂ)) := by simp
  have hl := pairing_lowering (fun _ : ι => 1) v (raising (fun _ => 1) v)
  rw [he] at hl
  have hh' : -(mass (raising (fun _ : ι => 1) v) : ℂ) =
      ((Fintype.card ι : ℂ) - 2 * k) * (mass v : ℂ) := by
    simpa only [pairing_neg_right, pairing_smul_right, hl, pairing_self] using hh
  have hre := congrArg Complex.re hh'
  have hk' : (0 : ℝ) < Fintype.card ι - 2 * k := by
    apply sub_pos.mpr
    exact_mod_cast hk
  norm_num [Complex.mul_re, Complex.sub_re, Complex.mul_im] at hre
  apply (mass_eq_zero v).mp
  have hvn := mass_nonneg v
  have hen := mass_nonneg (raising (fun _ : ι => 1) v)
  nlinarith

private def rescale {ι : Type*} (u : ι → ℂ) (v : Spin ι) : Spin ι := fun s => (∏ i ∈ s, u i) * v s

private lemma rescale_pure {ι : Type*} (u : ι → ℂ) {v : Spin ι} {k : ℕ} (hv : Pure k v) :
    Pure k (rescale u v) := by
  classical
  intro s hs
  simp [rescale, hv s hs]

private lemma rescale_injective {ι : Type*} (u : ι → ℂ) (hu : ∀ i, u i ≠ 0) :
    Function.Injective (rescale u) := by
  classical
  intro v w h
  funext s
  have hh := congrFun h s
  dsimp [rescale] at hh
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun i _ => hu i)) hh

private lemma rescale_lowering {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℂ) (v : Spin ι) :
    rescale u (lowering (fun _ => 1) v) = lowering u (rescale u v) := by
  funext s
  simp only [rescale, lowering, LinearMap.sum_apply, LinearMap.smul_apply,
    one_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases his : i ∈ s
  · simp only [lower_apply, his, ite_true, rescale]
    rw [← Finset.mul_prod_erase s u his]
    ring
  · simp [lower_apply, his]

private lemma lowering_injective_pure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {v : Spin ι} (hv : Pure k v)
    (hk : 2 * k < Fintype.card ι) (u : ι → ℂ) (hu : ∀ i, u i ≠ 0)
    (h : lowering u v = 0) : v = 0 := by
  let w := rescale (fun i => (u i)⁻¹) v
  have hw : Pure k w := rescale_pure _ hv
  have huv : rescale u w = v := by
    funext s
    have hn : (∏ i ∈ s, u i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hu i)
    simp [w, rescale, hn]
  have hz : rescale u (0 : Spin ι) = 0 := by simp [rescale, funext_iff]
  have hf : lowering (fun _ => 1) w = 0 := by
    apply rescale_injective u hu
    rw [rescale_lowering, huv, h, hz]
  have hwz := lowering_one_injective_pure hw hk hf
  rw [← huv, hwz, hz]

private lemma vector_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*}
    (w : κ → ι → ℂ) (s : Finset κ)
    (hw : ∀ a ∈ s, ∀ i, w a i ≠ 0) (hn : 2 * s.card ≤ Fintype.card ι) :
    vector w s ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro h
    have h0 := congrFun h ∅
    simp [vector_empty, vacuum] at h0
  | @insert a s ha ih =>
    intro h
    have hns : 2 * s.card < Fintype.card ι := by
      rw [Finset.card_insert_of_notMem ha] at hn
      omega
    apply ih (fun b hb => hw b (Finset.mem_insert_of_mem hb)) (le_of_lt hns)
    apply lowering_injective_pure (pure_vector w s) hns (w a)
      (hw a (Finset.mem_insert_self a s))
    rwa [vector_insert w s a ha] at h

private def casimir {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℂ) : Module.End ℂ (Spin ι) :=
  (1 / 2 : ℂ) • (diagonalSum u * diagonalSum u) +
    lowering u * raising u + raising u * lowering u

private lemma casimir_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) (hu : ∀ i, star (u i) = u i) (v : Spin ι) :
    pairing v (casimir u v) =
      ((1 / 2 : ℝ) * mass (diagonalSum u v) + mass (raising u v) +
        mass (lowering u v) : ℝ) := by
  have hu' : (fun i => star (u i)) = u := by
    funext i
    exact hu i
  simp only [casimir, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    pairing_add_right, pairing_smul_right, pairing_diagonalSum, pairing_lowering,
    pairing_raising, hu', pairing_self, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

private lemma casimir_eigen_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) (hu : ∀ i, star (u i) = u i)
    (v : Spin ι) (hv : v ≠ 0) (l : ℂ) (he : casimir u v = l • v) : l.im = 0 := by
  have h := casimir_pairing u hu v
  rw [he, pairing_smul_right, pairing_self] at h
  have him := congrArg Complex.im h
  simp [Complex.mul_im] at him
  exact him.resolve_right (fun hz => hv ((mass_eq_zero v).mp hz))

private lemma lowering_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (u w : ι → ℂ) :
    lowering (fun i => u i - w i) = lowering u - lowering w := by
  apply LinearMap.ext
  intro v
  funext s
  simp [lowering, sub_mul, Finset.sum_sub_distrib]

private lemma lowering_scale {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) (w : ι → ℂ) :
    lowering (fun i => c * w i) = c • lowering w := by
  simp [lowering, Finset.smul_sum, smul_smul]

private lemma diagonalSum_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (u w : ι → ℂ) :
    diagonalSum (fun i => u i - w i) = diagonalSum u - diagonalSum w := by
  apply LinearMap.ext
  intro v
  funext s
  simp [diagonalSum, sub_mul, Finset.sum_sub_distrib]

private lemma diagonalSum_scale {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) (w : ι → ℂ) :
    diagonalSum (fun i => c * w i) = c • diagonalSum w := by
  simp [diagonalSum, Finset.smul_sum, smul_smul]

private lemma casimir_comm {ι : Type*} [Fintype ι] [DecidableEq ι] (u w : ι → ℂ) :
    casimir u * lowering w - lowering w * casimir u =
      (2 : ℂ) • (lowering u * diagonalSum (fun i => u i * w i) -
        lowering (fun i => u i * w i) * diagonalSum u) := by
  let H := diagonalSum u
  let F := lowering u
  let E := raising u
  let G := lowering w
  let Hr := diagonalSum (fun i => u i * w i)
  let Fr := lowering (fun i => u i * w i)
  have hh : H * G - G * H = (-2 : ℂ) • Fr := diagonalSum_lowering u w
  have he : E * G - G * E = Hr := raising_lowering u w
  have hf : F * G = G * F := (lowering_comm u w).eq
  have hfe : G * (F * E) = F * (G * E) := by
    rw [← mul_assoc, ← hf, mul_assoc]
  have h1 : casimir u * G - G * casimir u =
      (1 / 2 : ℂ) • (H * (H * G - G * H) + (H * G - G * H) * H) +
        F * (E * G - G * E) + (E * G - G * E) * F := by
    change ((1 / 2 : ℂ) • (H * H) + F * E + E * F) * G -
      G * ((1 / 2 : ℂ) • (H * H) + F * E + E * F) = _
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      mul_assoc, ← hf, hfe]
    module
  rw [hh, he] at h1
  have h2 : Hr * F - F * Hr = H * Fr - Fr * H := by
    dsimp [Hr, H, F, Fr]
    rw [diagonalSum_lowering, diagonalSum_lowering]
    congr 2
    funext i
    ring
  change casimir u * G - G * casimir u = (2 : ℂ) • (F * Hr - Fr * H)
  rw [h1]
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_add]
  rw [smul_smul]
  norm_num
  rw [sub_eq_iff_eq_add] at h2
  rw [h2]
  module

private def recip {ι : Type*} (z : ι → ℂ) (x : ℂ) : ι → ℂ := fun i => (x - z i)⁻¹

private lemma recip_mul {ι : Type*} (z : ι → ℂ) {x t : ℂ} (hxt : x ≠ t)
    (hx : ∀ i, x ≠ z i) (ht : ∀ i, t ≠ z i) :
    (fun i => recip z x i * recip z t i) =
      (fun i => (x - t)⁻¹ * (recip z t i - recip z x i)) := by
  classical
  funext i
  dsimp [recip]
  field_simp [sub_ne_zero.mpr hxt, sub_ne_zero.mpr (hx i), sub_ne_zero.mpr (ht i)]
  ring

private lemma casimir_recip_comm {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℂ) {x t : ℂ} (hxt : x ≠ t)
    (hx : ∀ i, x ≠ z i) (ht : ∀ i, t ≠ z i) :
    casimir (recip z x) * lowering (recip z t) -
      lowering (recip z t) * casimir (recip z x) =
        (2 * (x - t)⁻¹) • (lowering (recip z x) * diagonalSum (recip z t) -
          lowering (recip z t) * diagonalSum (recip z x)) := by
  rw [casimir_comm, recip_mul z hxt hx ht, diagonalSum_scale, diagonalSum_sub,
    lowering_scale, lowering_sub]
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
  module

private lemma casimir_vacuum {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℂ) :
    casimir u vacuum = ((1 / 2 : ℂ) * (∑ i, u i) ^ 2 + ∑ i, u i ^ 2) • vacuum := by
  have hc := LinearMap.congr_fun (raising_lowering u u) (vacuum (ι := ι))
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, raising_vacuum, map_zero,
    sub_zero, diagonalSum_vacuum] at hc
  simp only [casimir, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    diagonalSum_vacuum, map_smul, raising_vacuum, map_zero, add_zero, hc]
  simp only [smul_smul]
  rw [← add_smul]
  congr 1
  simp [pow_two]

private lemma diagonal_recip_vector {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [DecidableEq κ]
    (z : ι → ℂ) (t : κ → ℂ) (s : Finset κ) (x : ℂ)
    (hx : ∀ i, x ≠ z i) (hxt : ∀ a ∈ s, x ≠ t a)
    (ht : ∀ a ∈ s, ∀ i, t a ≠ z i) :
    diagonalSum (recip z x) (vector (fun a => recip z (t a)) s) =
      ((∑ i, recip z x i) - 2 * ∑ a ∈ s, (x - t a)⁻¹) •
        vector (fun a => recip z (t a)) s +
      (2 : ℂ) • ∑ a ∈ s, (x - t a)⁻¹ •
        lowering (recip z x) (vector (fun a => recip z (t a)) (s.erase a)) := by
  rw [diagonalSum_vector]
  have hh : (∑ a ∈ s, lowering (fun i => recip z x i * recip z (t a) i)
        (vector (fun a => recip z (t a)) (s.erase a))) =
      (∑ a ∈ s, (x - t a)⁻¹) • vector (fun a => recip z (t a)) s -
        ∑ a ∈ s, (x - t a)⁻¹ • lowering (recip z x)
          (vector (fun a => recip z (t a)) (s.erase a)) := by
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [recip_mul z (hxt a ha) hx (ht a ha), lowering_scale, lowering_sub,
      LinearMap.smul_apply, LinearMap.sub_apply, smul_sub,
      lowering_vector_erase (fun a => recip z (t a)) s a ha]
  rw [hh]
  module

private def charge {ι : Type*} [Fintype ι] {κ : Type*} (z : ι → ℂ) (t : κ → ℂ) (s : Finset κ) (x : ℂ) : ℂ :=
  (∑ i, recip z x i) - 2 * ∑ a ∈ s, (x - t a)⁻¹

private def spectral {ι : Type*} [Fintype ι] {κ : Type*} (z : ι → ℂ) (t : κ → ℂ) (s : Finset κ) (x : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (charge z t s x) ^ 2 + ∑ i, (recip z x i) ^ 2 -
    2 * ∑ a ∈ s, ((x - t a)⁻¹) ^ 2

private lemma charge_insert {ι : Type*} [Fintype ι] {κ : Type*} [DecidableEq κ]
    (z : ι → ℂ) (t : κ → ℂ) (s : Finset κ) (a : κ)
    (ha : a ∉ s) (x : ℂ) :
    charge z t (insert a s) x = charge z t s x - 2 * (x - t a)⁻¹ := by
  classical
  simp only [charge, Finset.sum_insert ha]
  ring

private lemma spectral_insert {ι : Type*} [Fintype ι] {κ : Type*} [DecidableEq κ]
    (z : ι → ℂ) (t : κ → ℂ) (s : Finset κ) (a : κ)
    (ha : a ∉ s) (x : ℂ) :
    spectral z t (insert a s) x = spectral z t s x -
      2 * (x - t a)⁻¹ * charge z t s x := by
  classical
  simp only [spectral, charge_insert z t s a ha x, Finset.sum_insert ha]
  ring

private lemma recip_pair_identity {x a b : ℂ} (hx : x ≠ a) (hy : x ≠ b) (hab : a ≠ b) :
    (x - a)⁻¹ * ((a - b)⁻¹ - (x - b)⁻¹) = (x - b)⁻¹ * (a - b)⁻¹ := by
  field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hy, sub_ne_zero.mpr hab]
  ring

private lemma casimir_step {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [DecidableEq κ]
    (z : ι → ℂ) (t : κ → ℂ) (s : Finset κ) (a : κ) (x : ℂ)
    (hx : ∀ i, x ≠ z i) (hxa : x ≠ t a) (hta : ∀ i, t a ≠ z i)
    (hxt : ∀ b ∈ s, x ≠ t b) (hat : ∀ b ∈ s, t a ≠ t b)
    (ht : ∀ b ∈ s, ∀ i, t b ≠ z i) :
    casimir (recip z x) (lowering (recip z (t a)) (vector (fun b => recip z (t b)) s)) =
      lowering (recip z (t a)) (casimir (recip z x) (vector (fun b => recip z (t b)) s)) +
      (2 * (x - t a)⁻¹ * charge z t s (t a)) •
        lowering (recip z x) (vector (fun b => recip z (t b)) s) -
      (2 * (x - t a)⁻¹ * charge z t s x) •
        lowering (recip z (t a)) (vector (fun b => recip z (t b)) s) +
      ∑ b ∈ s, (4 * (x - t b)⁻¹ * (t a - t b)⁻¹) •
        lowering (recip z x) (lowering (recip z (t a))
          (vector (fun b => recip z (t b)) (s.erase b))) := by
  have hc := LinearMap.congr_fun (casimir_recip_comm z hxa hx hta)
    (vector (fun b => recip z (t b)) s)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp] at hc
  rw [sub_eq_iff_eq_add] at hc
  rw [hc, diagonal_recip_vector z t s x hx hxt ht,
    diagonal_recip_vector z t s (t a) hta hat ht]
  change (2 * (x - t a)⁻¹) •
      (lowering (recip z x)
        (charge z t s (t a) • vector (fun b => recip z (t b)) s +
          (2 : ℂ) • ∑ b ∈ s, (t a - t b)⁻¹ • lowering (recip z (t a))
            (vector (fun b => recip z (t b)) (s.erase b))) -
       lowering (recip z (t a))
        (charge z t s x • vector (fun b => recip z (t b)) s +
          (2 : ℂ) • ∑ b ∈ s, (x - t b)⁻¹ • lowering (recip z x)
            (vector (fun b => recip z (t b)) (s.erase b)))) + _ = _
  simp only [map_add, map_smul, map_sum, lowering_lowering_apply (recip z (t a))
    (recip z x)]
  have hh : (2 * (x - t a)⁻¹) •
      ((2 : ℂ) • ∑ b ∈ s, (t a - t b)⁻¹ • lowering (recip z x)
        (lowering (recip z (t a)) (vector (fun b => recip z (t b)) (s.erase b))) -
       (2 : ℂ) • ∑ b ∈ s, (x - t b)⁻¹ • lowering (recip z x)
        (lowering (recip z (t a)) (vector (fun b => recip z (t b)) (s.erase b)))) =
      ∑ b ∈ s, (4 * (x - t b)⁻¹ * (t a - t b)⁻¹) •
        lowering (recip z x) (lowering (recip z (t a))
          (vector (fun b => recip z (t b)) (s.erase b))) := by
    simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, smul_sub, smul_smul]
    apply Finset.sum_congr rfl
    intro b hb
    rw [← sub_smul]
    congr 1
    have hr := recip_pair_identity hxa (hxt b hb) (hat b hb)
    linear_combination 4 * hr
  rw [← hh]
  module

private lemma casimir_vector {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [DecidableEq κ]
    (z : ι → ℂ) (t : κ → ℂ) (s : Finset κ) (x : ℂ)
    (hx : ∀ i, x ≠ z i) (hxt : ∀ a ∈ s, x ≠ t a)
    (ht : ∀ a ∈ s, ∀ i, t a ≠ z i)
    (htt : (s : Set κ).Pairwise (fun a b => t a ≠ t b)) :
    casimir (recip z x) (vector (fun a => recip z (t a)) s) =
      spectral z t s x • vector (fun a => recip z (t a)) s +
      ∑ a ∈ s, (2 * (x - t a)⁻¹ * charge z t (s.erase a) (t a)) •
        lowering (recip z x) (vector (fun a => recip z (t a)) (s.erase a)) := by
  induction s using Finset.induction_on with
  | empty => simp [vector_empty, casimir_vacuum, spectral, charge]
  | @insert a s ha ih =>
    have hxa := hxt a (Finset.mem_insert_self a s)
    have hta := ht a (Finset.mem_insert_self a s)
    have hxts : ∀ b ∈ s, x ≠ t b := fun b hb => hxt b (Finset.mem_insert_of_mem hb)
    have hts : ∀ b ∈ s, ∀ i, t b ≠ z i := fun b hb => ht b (Finset.mem_insert_of_mem hb)
    have hats : ∀ b ∈ s, t a ≠ t b := by
      intro b hb
      exact htt (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb)
        (fun he => ha (he ▸ hb))
    have htts : (s : Set κ).Pairwise (fun a b => t a ≠ t b) :=
      htt.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    rw [vector_insert _ s a ha, casimir_step z t s a x hx hxa hta hxts hats hts,
      ih hxts hts htts, map_add, map_smul, map_sum]
    simp only [map_smul, lowering_lowering_apply (recip z (t a)) (recip z x)]
    rw [Finset.sum_insert ha, Finset.erase_insert ha, spectral_insert z t s a ha x]
    have hh : (∑ b ∈ s, (2 * (x - t b)⁻¹ * charge z t (s.erase b) (t b)) •
        lowering (recip z x) (lowering (recip z (t a))
          (vector (fun b => recip z (t b)) (s.erase b)))) +
        (∑ b ∈ s, (4 * (x - t b)⁻¹ * (t a - t b)⁻¹) •
        lowering (recip z x) (lowering (recip z (t a))
          (vector (fun b => recip z (t b)) (s.erase b)))) =
        ∑ b ∈ s, (2 * (x - t b)⁻¹ * charge z t ((insert a s).erase b) (t b)) •
          lowering (recip z x) (vector (fun b => recip z (t b)) ((insert a s).erase b)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b hb
      have hab : a ≠ b := fun he => ha (he ▸ hb)
      have hae : a ∉ s.erase b := fun h => ha (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hab, vector_insert _ _ _ hae,
        charge_insert z t (s.erase b) a hae (t b), ← add_smul]
      congr 1
      rw [show t b - t a = -(t a - t b) by ring, inv_neg]
      ring
    rw [← hh]
    module

private lemma spectral_real {ι : Type*} [Fintype ι] {κ : Type*} [DecidableEq κ]
    (z : ι → ℝ) (t : κ → ℂ) (s : Finset κ) (x : ℝ)
    (hx : ∀ i, (x : ℂ) ≠ z i) (hxt : ∀ a ∈ s, (x : ℂ) ≠ t a)
    (ht : ∀ a ∈ s, ∀ i, t a ≠ z i)
    (htt : (s : Set κ).Pairwise (fun a b => t a ≠ t b)) (hn : 2 * s.card ≤ Fintype.card ι)
    (hb : ∀ a ∈ s, charge (fun i => (z i : ℂ)) t (s.erase a) (t a) = 0) :
    (spectral (fun i => (z i : ℂ)) t s x).im = 0 := by
  classical
  let zc : ι → ℂ := fun i => z i
  have hv : vector (fun a => recip zc (t a)) s ≠ 0 := by
    apply vector_ne_zero _ _ _ hn
    intro a ha i
    exact inv_ne_zero (sub_ne_zero.mpr (ht a ha i))
  apply casimir_eigen_real (recip zc x) (fun i => by simp [recip, zc])
    _ hv (spectral zc t s x)
  rw [casimir_vector zc t s x hx hxt ht htt]
  rw [add_eq_left]
  apply Finset.sum_eq_zero
  intro a ha
  dsimp [zc]
  rw [hb a ha, mul_zero, zero_smul]

end CriticalReality

namespace PolynomialReality

private def RealCoeffs (p : ℂ[X]) : Prop := ∀ n, (p.coeff n).im = 0

private lemma realCoeffs_iff (p : ℂ[X]) :
    RealCoeffs p ↔ ∃ P : ℝ[X], P.map Complex.ofRealHom = p := by
  rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
  constructor
  · intro h n
    exact ⟨(p.coeff n).re, Complex.ext (by simp) (by simpa using (h n).symm)⟩
  · rintro h n
    obtain ⟨r, hr⟩ := h n
    rw [← hr]
    rfl

private def conjugate (p : ℂ[X]) : ℂ[X] := p.map (starRingEnd ℂ)

private lemma conjugate_eq_iff (p : ℂ[X]) : conjugate p = p ↔ RealCoeffs p := by
  constructor
  · intro h n
    have hh := congrArg (fun q : ℂ[X] => (q.coeff n).im) h
    simp [conjugate] at hh
    linarith
  · intro h
    ext n
    apply Complex.ext
    · simp [conjugate]
    · simp [conjugate, h n]

private lemma conjugate_eval_real (p : ℂ[X]) (x : ℝ) :
    (conjugate p).eval (x : ℂ) = star (p.eval (x : ℂ)) := by
  have h := Polynomial.eval₂_at_apply (p := p) (starRingEnd ℂ) (x : ℂ)
  simpa [conjugate, Polynomial.eval_map] using h

private lemma conjugate_derivative (p : ℂ[X]) :
    conjugate p.derivative = (conjugate p).derivative := by
  exact (Polynomial.derivative_map _ _).symm

private lemma exists_real_eval_ne_zero (p : ℂ[X]) (hp : p ≠ 0) : ∃ x : ℝ, p.eval (x : ℂ) ≠ 0 := by
  by_contra! h
  have hf : {x : ℝ | p.eval (x : ℂ) = 0}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hp).preimage Complex.ofReal_injective.injOn
  have he : {x : ℝ | p.eval (x : ℂ) = 0} = Set.univ := by ext x; simp [h]
  rw [he] at hf
  exact Set.infinite_univ hf

private lemma realCoeffs_of_eval_real (p : ℂ[X]) (b : ℂ[X]) (hb : b ≠ 0)
    (h : ∀ x : ℝ, b.eval (x : ℂ) ≠ 0 → (p.eval (x : ℂ)).im = 0) : RealCoeffs p := by
  apply (conjugate_eq_iff p).mp
  by_contra hn
  have hp : (conjugate p - p) * b ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hn) hb
  obtain ⟨x, hx⟩ := exists_real_eval_ne_zero _ hp
  have hbx : b.eval (x : ℂ) ≠ 0 := by
    intro h0
    apply hx
    simp [h0]
  apply hx
  simp only [eval_mul, eval_sub, conjugate_eval_real]
  have hr : star (p.eval (x : ℂ)) = p.eval (x : ℂ) := by
    apply Complex.ext
    · rfl
    · simp [h x hbx]
  rw [hr, sub_self, zero_mul]

private lemma realCoeffs_eval {p : ℂ[X]} (hp : RealCoeffs p) (x : ℝ) : (p.eval (x : ℂ)).im = 0 := by
  obtain ⟨P, rfl⟩ := (realCoeffs_iff p).mp hp
  rw [eval_map]
  change (eval₂ Complex.ofRealHom (Complex.ofRealHom x) P).im = 0
  rw [eval₂_at_apply]
  rfl

private lemma wronskian_differential (p q : ℂ[X]) :
    wronskian q p * q.derivative.derivative - (wronskian q p).derivative * q.derivative +
      (p.derivative.derivative * q.derivative - p.derivative * q.derivative.derivative) * q = 0 := by
  simp only [wronskian, derivative_sub, derivative_mul]
  ring

private lemma wronskian_differential' (p q : ℂ[X]) :
    wronskian q p * p.derivative.derivative - (wronskian q p).derivative * p.derivative +
      (p.derivative.derivative * q.derivative - p.derivative * q.derivative.derivative) * p = 0 := by
  simp only [wronskian, derivative_sub, derivative_mul]
  ring

private lemma ode_unique_zero (W U V y : ℂ[X]) (hw : W.coeff 0 ≠ 0)
    (he : W * y.derivative.derivative + U * y.derivative + V * y = 0)
    (h0 : y.coeff 0 = 0) (h1 : y.coeff 1 = 0) : y = 0 := by
  have hh : ∀ n, y.coeff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | n
      · exact h0
      · exact h1
      · have hu : (U * y.derivative).coeff n = 0 := by
          rw [coeff_mul]
          apply Finset.sum_eq_zero
          intro ij hij
          have hij' := Finset.mem_antidiagonal.mp hij
          rw [coeff_derivative, ih (ij.2 + 1) (by omega)]
          ring
        have hv : (V * y).coeff n = 0 := by
          rw [coeff_mul]
          apply Finset.sum_eq_zero
          intro ij hij
          have hij' := Finset.mem_antidiagonal.mp hij
          rw [ih ij.2 (by omega), mul_zero]
        have hdd : (W * y.derivative.derivative).coeff n =
            W.coeff 0 * (y.coeff (n + 2) * (n + 2) * (n + 1)) := by
          rw [coeff_mul]
          rw [Finset.sum_eq_single (0, n)]
          · simp only [coeff_derivative, Nat.add_assoc, Nat.reduceAdd, Nat.cast_add,
              Nat.cast_one]
            ring
          · intro ij hij hne
            have hij' := Finset.mem_antidiagonal.mp hij
            have hj : ij.2 + 2 < n + 2 := by
              have : ij.1 ≠ 0 := by
                intro hi
                apply hne
                apply Prod.ext <;> simp_all
              omega
            simp [coeff_derivative, ih (ij.2 + 2) hj, Nat.add_assoc]
          · simp
        have hc := congrArg (fun p : ℂ[X] => p.coeff n) he
        simp only [coeff_add, coeff_zero, hu, hv, add_zero, hdd] at hc
        have hn1 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
        have hn2 : (n + 2 : ℂ) ≠ 0 := by exact_mod_cast (Nat.add_one_ne_zero (n + 1))
        exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hw)).resolve_right
          hn1)).resolve_right hn2
  ext n
  simpa using hh n

private lemma ode_unique (W U V y : ℂ[X]) (a : ℂ) (hw : W.eval a ≠ 0)
    (he : W * y.derivative.derivative + U * y.derivative + V * y = 0)
    (h0 : y.eval a = 0) (h1 : y.derivative.eval a = 0) : y = 0 := by
  have hey := congrArg (taylor a) he
  have hd : (taylor a W) * (taylor a y).derivative.derivative +
      (taylor a U) * (taylor a y).derivative + (taylor a V) * taylor a y = 0 := by
    simpa only [← taylor_derivative, map_add, taylor_mul, map_zero] using hey
  have hc0 : (taylor a y).coeff 0 = 0 := by rw [taylor_coeff_zero]; exact h0
  have hc1 : (taylor a y).coeff 1 = 0 := by rw [taylor_coeff_one]; exact h1
  have hw₀ : (taylor a W).coeff 0 ≠ 0 := by simpa only [taylor_coeff_zero] using hw
  have hy : taylor a y = 0 := ode_unique_zero _ _ _ _ hw₀ hd hc0 hc1
  exact (taylor_eq_zero a y).mp hy

private lemma real_solution (W U V y : ℂ[X]) (hW : RealCoeffs W) (hU : RealCoeffs U)
    (hV : RealCoeffs V) (a : ℝ) (hw : W.eval (a : ℂ) ≠ 0)
    (he : W * y.derivative.derivative + U * y.derivative + V * y = 0)
    (h0 : (y.eval (a : ℂ)).im = 0) (h1 : (y.derivative.eval (a : ℂ)).im = 0) : RealCoeffs y := by
  have hc := congrArg conjugate he
  have hW' := (conjugate_eq_iff W).mpr hW
  have hU' := (conjugate_eq_iff U).mpr hU
  have hV' := (conjugate_eq_iff V).mpr hV
  have hce : W * (conjugate y).derivative.derivative + U * (conjugate y).derivative +
      V * conjugate y = 0 := by
    change (W * y.derivative.derivative + U * y.derivative + V * y).map (starRingEnd ℂ) =
      (0 : ℂ[X]).map (starRingEnd ℂ) at hc
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_zero,
      ← Polynomial.derivative_map] at hc
    change W.map (starRingEnd ℂ) = W at hW'
    change U.map (starRingEnd ℂ) = U at hU'
    change V.map (starRingEnd ℂ) = V at hV'
    simpa only [hW', hU', hV', conjugate] using hc
  have hd : W * (conjugate y - y).derivative.derivative + U * (conjugate y - y).derivative +
      V * (conjugate y - y) = 0 := by
    simp only [derivative_sub]
    linear_combination hce - he
  have hy0 : (conjugate y - y).eval (a : ℂ) = 0 := by
    simp only [eval_sub, conjugate_eval_real]
    apply sub_eq_zero.mpr
    apply Complex.ext
    · rfl
    · simp [h0]
  have hy1 : (conjugate y - y).derivative.eval (a : ℂ) = 0 := by
    rw [derivative_sub, eval_sub, ← conjugate_derivative, conjugate_eval_real]
    apply sub_eq_zero.mpr
    apply Complex.ext
    · rfl
    · simp [h1]
  exact (conjugate_eq_iff y).mp (sub_eq_zero.mp (ode_unique W U V _ a hw hd hy0 hy1))

private lemma realCoeffs_derivative {p : ℂ[X]} (hp : RealCoeffs p) : RealCoeffs p.derivative := by
  apply (conjugate_eq_iff _).mp
  rw [conjugate_derivative, (conjugate_eq_iff p).mpr hp]

private lemma realCoeffs_neg {p : ℂ[X]} (hp : RealCoeffs p) : RealCoeffs (-p) := by
  intro n
  simp [hp n]

private lemma ode_linear_combination (W U V p q : ℂ[X]) (a b : ℂ)
    (hp : W * p.derivative.derivative + U * p.derivative + V * p = 0)
    (hq : W * q.derivative.derivative + U * q.derivative + V * q = 0) :
    W * (C a * p + C b * q).derivative.derivative +
      U * (C a * p + C b * q).derivative + V * (C a * p + C b * q) = 0 := by
  simp only [derivative_add, derivative_C_mul]
  linear_combination C a * hp + C b * hq

private lemma real_basis_of_ode (p q W U V : ℂ[X]) (hW : RealCoeffs W) (hU : RealCoeffs U)
    (hV : RealCoeffs V) (hw : W ≠ 0) (hwr : wronskian q p ≠ 0)
    (hp : W * p.derivative.derivative + U * p.derivative + V * p = 0)
    (hq : W * q.derivative.derivative + U * q.derivative + V * q = 0) :
    ∃ (P Q : ℝ[X]) (a b c d : ℂ), Q ≠ 0 ∧ a * d - b * c ≠ 0 ∧
      p = C a * P.map Complex.ofRealHom + C b * Q.map Complex.ofRealHom ∧
      q = C c * P.map Complex.ofRealHom + C d * Q.map Complex.ofRealHom := by
  obtain ⟨r, hr⟩ := exists_real_eval_ne_zero (W * wronskian q p) (mul_ne_zero hw hwr)
  have hrW : W.eval (r : ℂ) ≠ 0 := fun h => hr (by simp [h])
  have hrw : (wronskian q p).eval (r : ℂ) ≠ 0 := fun h => hr (by simp [h])
  let Δ := (wronskian q p).eval (r : ℂ)
  have hΔ : Δ ≠ 0 := hrw
  have hΔeq : Δ = q.eval (r : ℂ) * p.derivative.eval (r : ℂ) -
      q.derivative.eval (r : ℂ) * p.eval (r : ℂ) := by simp [Δ, wronskian]
  let u := C (-q.derivative.eval (r : ℂ) / Δ) * p + C (p.derivative.eval (r : ℂ) / Δ) * q
  let v := C (q.eval (r : ℂ) / Δ) * p + C (-p.eval (r : ℂ) / Δ) * q
  have hue : W * u.derivative.derivative + U * u.derivative + V * u = 0 :=
    ode_linear_combination W U V p q _ _ hp hq
  have hve : W * v.derivative.derivative + U * v.derivative + V * v = 0 :=
    ode_linear_combination W U V p q _ _ hp hq
  have hu0 : u.eval (r : ℂ) = 1 := by
    dsimp [u]
    simp only [eval_add, eval_mul, eval_C]
    field_simp
    linear_combination -hΔeq
  have hu1 : u.derivative.eval (r : ℂ) = 0 := by
    simp only [u, derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C]
    ring
  have hv0 : v.eval (r : ℂ) = 0 := by
    simp only [v, eval_add, eval_mul, eval_C]
    ring
  have hv1 : v.derivative.eval (r : ℂ) = 1 := by
    simp only [v, derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C]
    field_simp
    linear_combination -hΔeq
  have hur := real_solution W U V u hW hU hV r hrW hue
    (by rw [hu0]; rfl) (by rw [hu1]; rfl)
  have hvr := real_solution W U V v hW hU hV r hrW hve
    (by rw [hv0]; rfl) (by rw [hv1]; rfl)
  obtain ⟨P, hP⟩ := (realCoeffs_iff u).mp hur
  obtain ⟨Q, hQ⟩ := (realCoeffs_iff v).mp hvr
  refine ⟨P, Q, p.eval (r : ℂ), p.derivative.eval (r : ℂ), q.eval (r : ℂ),
    q.derivative.eval (r : ℂ), ?_, ?_, ?_, ?_⟩
  · intro hQ0
    have hvz : v = 0 := by rw [← hQ, hQ0, Polynomial.map_zero]
    simp [hvz] at hv1
  · intro hz
    apply hΔ
    rw [hΔeq]
    linear_combination -hz
  · rw [hP, hQ]
    apply Eq.symm
    have : C (p.eval (r : ℂ)) * u + C (p.derivative.eval (r : ℂ)) * v = p := by
      dsimp [u, v]
      have hdC : C Δ ≠ (0 : ℂ[X]) := C_ne_zero.mpr hΔ
      apply mul_left_cancel₀ hdC
      have hCd : C Δ * C (-q.derivative.eval (r : ℂ) / Δ) = C (-q.derivative.eval (r : ℂ)) := by
        rw [← C_mul]; congr 1; field_simp
      have hCp : C Δ * C (p.derivative.eval (r : ℂ) / Δ) = C (p.derivative.eval (r : ℂ)) := by
        rw [← C_mul]; congr 1; field_simp
      have hCq : C Δ * C (q.eval (r : ℂ) / Δ) = C (q.eval (r : ℂ)) := by
        rw [← C_mul]; congr 1; field_simp
      have hCpn : C Δ * C (-p.eval (r : ℂ) / Δ) = C (-p.eval (r : ℂ)) := by
        rw [← C_mul]; congr 1; field_simp
      calc
        _ = (C (p.eval (r : ℂ)) * (C Δ * C (-q.derivative.eval (r : ℂ) / Δ)) +
              C (p.derivative.eval (r : ℂ)) * (C Δ * C (q.eval (r : ℂ) / Δ))) * p +
            (C (p.eval (r : ℂ)) * (C Δ * C (p.derivative.eval (r : ℂ) / Δ)) +
              C (p.derivative.eval (r : ℂ)) * (C Δ * C (-p.eval (r : ℂ) / Δ))) * q := by ring
        _ = _ := by rw [hCd, hCp, hCq, hCpn, hΔeq]; simp only [C_sub, C_mul, C_neg]; ring
    exact this
  · rw [hP, hQ]
    have heq : C (q.eval (r : ℂ)) * u + C (q.derivative.eval (r : ℂ)) * v = q := by
      have hd := ode_linear_combination W U V u v (q.eval (r : ℂ)) (q.derivative.eval (r : ℂ)) hue hve
      have hz := ode_unique W U V
        (C (q.eval (r : ℂ)) * u + C (q.derivative.eval (r : ℂ)) * v - q) (r : ℂ) hrW
      apply sub_eq_zero.mp
      apply hz
      · simp only [derivative_sub]
        linear_combination hd - hq
      · simp [hu0, hv0]
      · simp [derivative_sub, derivative_add, hu1, hv1]
    exact heq.symm

private def rootPoly {κ : Type*} (s : Finset κ) (t : κ → ℂ) : ℂ[X] := ∏ a ∈ s, (X - C (t a))

private lemma rootPoly_eval_ne_zero {κ : Type*} (s : Finset κ) (t : κ → ℂ) (x : ℂ)
    (hx : ∀ a ∈ s, x ≠ t a) : (rootPoly s t).eval x ≠ 0 := by
  classical
  simp only [rootPoly, eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr (hx a ha)

private lemma rootPoly_log {κ : Type*} (s : Finset κ) (t : κ → ℂ) (x : ℂ)
    (hx : ∀ a ∈ s, x ≠ t a) :
    (rootPoly s t).derivative.eval x / (rootPoly s t).eval x = ∑ a ∈ s, (x - t a)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rootPoly]
  | @insert a s ha ih =>
    have hx' := hx a (Finset.mem_insert_self a s)
    have hxs : ∀ b ∈ s, x ≠ t b := fun b hb => hx b (Finset.mem_insert_of_mem hb)
    have hn := rootPoly_eval_ne_zero s t x hxs
    have hp : rootPoly (insert a s) t = (X - C (t a)) * rootPoly s t := by
      exact Finset.prod_insert ha
    rw [hp, derivative_mul, derivative_sub, derivative_X, derivative_C]
    simp only [sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C,
      Finset.sum_insert ha]
    rw [← ih hxs]
    field_simp [hn, sub_ne_zero.mpr hx']

private lemma rootPoly_log_two {κ : Type*} (s : Finset κ) (t : κ → ℂ) (x : ℂ)
    (hx : ∀ a ∈ s, x ≠ t a) :
    (rootPoly s t).derivative.derivative.eval x / (rootPoly s t).eval x =
      (∑ a ∈ s, (x - t a)⁻¹) ^ 2 - ∑ a ∈ s, ((x - t a)⁻¹) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rootPoly]
  | @insert a s ha ih =>
    have hx' := hx a (Finset.mem_insert_self a s)
    have hxs : ∀ b ∈ s, x ≠ t b := fun b hb => hx b (Finset.mem_insert_of_mem hb)
    have hn := rootPoly_eval_ne_zero s t x hxs
    have hp : rootPoly (insert a s) t = (X - C (t a)) * rootPoly s t := by
      exact Finset.prod_insert ha
    rw [hp]
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_C,
      sub_zero, one_mul, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, Finset.sum_insert ha]
    have hl := rootPoly_log s t x hxs
    have hll := ih hxs
    have h1 := (div_eq_iff hn).mp hl
    have h2 := (div_eq_iff hn).mp hll
    rw [h1, h2]
    field_simp [hn, sub_ne_zero.mpr hx']
    ring

private lemma scaled_rootPoly_log {κ : Type*} (c : ℂ) (hc : c ≠ 0) (s : Finset κ) (t : κ → ℂ) (x : ℂ)
    (hx : ∀ a ∈ s, x ≠ t a) :
    (C c * rootPoly s t).derivative.eval x / (C c * rootPoly s t).eval x =
      ∑ a ∈ s, (x - t a)⁻¹ := by
  classical
  simp only [derivative_C_mul, eval_mul, eval_C, mul_div_mul_left _ _ hc]
  exact rootPoly_log s t x hx

private lemma scaled_rootPoly_log_two {κ : Type*} (c : ℂ) (hc : c ≠ 0) (s : Finset κ) (t : κ → ℂ) (x : ℂ)
    (hx : ∀ a ∈ s, x ≠ t a) :
    (C c * rootPoly s t).derivative.derivative.eval x / (C c * rootPoly s t).eval x =
      (∑ a ∈ s, (x - t a)⁻¹) ^ 2 - ∑ a ∈ s, ((x - t a)⁻¹) ^ 2 := by
  classical
  simp only [derivative_C_mul, eval_mul, eval_C, mul_div_mul_left _ _ hc]
  exact rootPoly_log_two s t x hx

private lemma rootPoly_at_root {κ : Type*} [DecidableEq κ] (c : ℂ) (hc : c ≠ 0) (s : Finset κ) (t : κ → ℂ)
    (htt : (s : Set κ).Pairwise (fun a b => t a ≠ t b)) (a : κ) (ha : a ∈ s) :
    (C c * rootPoly s t).derivative.eval (t a) ≠ 0 ∧
    (C c * rootPoly s t).derivative.derivative.eval (t a) /
      (C c * rootPoly s t).derivative.eval (t a) =
        2 * ∑ b ∈ s.erase a, (t a - t b)⁻¹ := by
  have hn : ∀ b ∈ s.erase a, t a ≠ t b := by
    intro b hb
    exact htt ha (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm
  have he := rootPoly_eval_ne_zero (s.erase a) t (t a) hn
  have hp : rootPoly s t = (X - C (t a)) * rootPoly (s.erase a) t :=
    (Finset.mul_prod_erase s (fun b => X - C (t b)) ha).symm
  have h1 : (C c * rootPoly s t).derivative.eval (t a) = c * (rootPoly (s.erase a) t).eval (t a) := by
    rw [hp]
    simp [derivative_mul]
  have h2 : (C c * rootPoly s t).derivative.derivative.eval (t a) =
      2 * c * (rootPoly (s.erase a) t).derivative.eval (t a) := by
    rw [hp]
    simp only [derivative_mul, derivative_sub, derivative_C, derivative_X, derivative_add,
      sub_zero, zero_mul, zero_add, one_mul, add_zero, eval_mul,
      eval_add, eval_sub, eval_X, eval_C, sub_self]
    ring
  refine ⟨h1 ▸ mul_ne_zero hc he, ?_⟩
  rw [h2, h1, ← rootPoly_log (s.erase a) t (t a) hn]
  field_simp

private lemma polynomial_root_representation (p : ℂ[X]) :
    p = C p.leadingCoeff *
      rootPoly Finset.univ (fun a : p.roots.toEnumFinset => a.val.1) := by
  classical
  calc
    p = C p.leadingCoeff * (p.roots.map (fun a => X - C a)).prod :=
      (IsAlgClosed.splits p).eq_prod_roots
    _ = _ := by rw [rootPoly, Multiset.prod_map_eq_prod_toEnumFinset,
      ← Finset.prod_coe_sort]

private lemma simple_root_representation (p : ℂ[X]) (hp : p.Separable) :
    p = C p.leadingCoeff * rootPoly p.roots.toFinset id := by
  classical
  have hh := p.roots.toFinset_val
  rw [Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hp)] at hh
  calc
    p = C p.leadingCoeff * (p.roots.map (fun a => X - C a)).prod :=
      (IsAlgClosed.splits p).eq_prod_roots
    _ = _ := by simp only [rootPoly, Finset.prod, hh, id_eq]

private lemma normalize_wronskian_real (W : ℂ[X]) (hw : W ≠ 0)
    (hr : ∀ x, W.eval x = 0 → x.im = 0) : RealCoeffs (C W.leadingCoeff⁻¹ * W) := by
  classical
  let s := W.roots.toEnumFinset
  let z : s → ℝ := fun a => a.val.1.re
  have hz : ∀ a : s, (z a : ℂ) = a.val.1 := by
    intro a
    have hm := Multiset.mem_of_mem_toEnumFinset a.property
    have he : W.eval a.val.1 = 0 := (Polynomial.mem_roots hw).mp hm
    apply Complex.ext
    · rfl
    · simpa using (hr _ he).symm
  apply (realCoeffs_iff _).mpr
  refine ⟨∏ a : s, (X - C (z a)), ?_⟩
  conv_rhs => arg 2; rw [polynomial_root_representation W]
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Complex.ofRealHom_eq_coe, hz, rootPoly]
  rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hw), C_1, one_mul]

private lemma coprime_eval {p q : ℂ[X]} (h : IsCoprime p q) (x : ℂ) :
    p.eval x ≠ 0 ∨ q.eval x ≠ 0 := by
  simpa only [coe_aeval_eq_eval] using aeval_ne_zero_of_isCoprime h x

private lemma scalar_spectral_identity (w dw q dq ddq v A B C D : ℂ)
    (hw : w ≠ 0) (hq : q ≠ 0) (he : w * ddq - dw * dq + v * q = 0)
    (h1 : dq / q = B) (h2 : ddq / q = B ^ 2 - D) (h3 : dw / w = A) :
    (1 / 2 : ℂ) * (A - 2 * B) ^ 2 + C - 2 * D =
      (1 / 2 : ℂ) * A ^ 2 + C - 2 * (v / w) := by
  have h1' := (div_eq_iff hq).mp h1
  have h2' := (div_eq_iff hq).mp h2
  have h3' := (div_eq_iff hw).mp h3
  rw [h1', h2', h3'] at he
  have hv : v = (A * B - (B ^ 2 - D)) * w := by
    apply mul_right_cancel₀ hq
    linear_combination he
  rw [hv, mul_div_cancel_right₀ _ hw]
  ring

private lemma spectral_identity {ι κ : Type*} [Fintype ι]
    (z : ι → ℂ) (t : κ → ℂ) (s : Finset κ) (x : ℂ) (w dw q dq ddq v : ℂ)
    (hw : w ≠ 0) (hq : q ≠ 0) (he : w * ddq - dw * dq + v * q = 0)
    (h1 : dq / q = ∑ a ∈ s, (x - t a)⁻¹)
    (h2 : ddq / q = (∑ a ∈ s, (x - t a)⁻¹) ^ 2 - ∑ a ∈ s, ((x - t a)⁻¹) ^ 2)
    (h3 : dw / w = ∑ i, (x - z i)⁻¹) :
    CriticalReality.spectral z t s x =
      (1 / 2 : ℂ) * (∑ i, (x - z i)⁻¹) ^ 2 + ∑ i, ((x - z i)⁻¹) ^ 2 - 2 * (v / w) := by
  classical
  exact scalar_spectral_identity w dw q dq ddq v _ _ _ _ hw hq he h1 h2 h3

private lemma spectral_ratio_real {ι κ : Type*} [Fintype ι]
    (z : ι → ℝ) (t : κ → ℂ) (s : Finset κ) (x : ℝ) (v : ℂ)
    (he : CriticalReality.spectral (fun i => (z i : ℂ)) t s x =
      (1 / 2 : ℂ) * (∑ i, ((x : ℂ) - z i)⁻¹) ^ 2 +
        ∑ i, (((x : ℂ) - z i)⁻¹) ^ 2 - 2 * v)
    (hr : (CriticalReality.spectral (fun i => (z i : ℂ)) t s x).im = 0) : v.im = 0 := by
  classical
  have hh : (∑ i : ι, ((x : ℂ) - z i)⁻¹) = ((∑ i : ι, (x - z i)⁻¹ : ℝ) : ℂ) := by simp
  have hh2 : (∑ i : ι, (((x : ℂ) - z i)⁻¹)^2) = ((∑ i : ι, ((x - z i)⁻¹)^2 : ℝ) : ℂ) := by simp
  rw [he, hh, hh2] at hr
  have aux (A B : ℝ) (v : ℂ)
      (h : ((1 / 2 : ℂ) * (A : ℂ) ^ 2 + (B : ℂ) - 2 * v).im = 0) : v.im = 0 := by
    norm_num [pow_two, Complex.mul_im] at h
    exact h
  exact aux _ _ v hr

private lemma low_degree_reality (p q : ℂ[X]) (hq : q ≠ 0) (hqsep : q.Separable)
    (hc : IsCoprime p q) (hwr : wronskian q p ≠ 0)
    (hr : ∀ z, (wronskian q p).eval z = 0 → z.im = 0)
    (hd : 2 * q.natDegree ≤ (wronskian q p).natDegree) :
    ∃ (P Q : ℝ[X]) (a b c d : ℂ), Q ≠ 0 ∧ a * d - b * c ≠ 0 ∧
      p = C a * P.map Complex.ofRealHom + C b * Q.map Complex.ofRealHom ∧
      q = C c * P.map Complex.ofRealHom + C d * Q.map Complex.ofRealHom := by
  classical
  let W := wronskian q p
  let l := W.leadingCoeff
  let W₀ := C l⁻¹ * W
  let V₀ := C l⁻¹ * (p.derivative.derivative * q.derivative - p.derivative * q.derivative.derivative)
  have hl : l ≠ 0 := leadingCoeff_ne_zero.mpr hwr
  have hW₀ : W₀ ≠ 0 := mul_ne_zero (C_ne_zero.mpr (inv_ne_zero hl)) hwr
  have hWeq : W₀ = C l⁻¹ * W := rfl
  have hWr : RealCoeffs W₀ := normalize_wronskian_real W hwr hr
  have hqe : W₀ * q.derivative.derivative - W₀.derivative * q.derivative + V₀ * q = 0 := by
    dsimp [W₀, V₀, W]
    rw [derivative_C_mul]
    linear_combination C l⁻¹ * wronskian_differential p q
  have hpe : W₀ * p.derivative.derivative - W₀.derivative * p.derivative + V₀ * p = 0 := by
    dsimp [W₀, V₀, W]
    rw [derivative_C_mul]
    linear_combination C l⁻¹ * wronskian_differential' p q
  let ι := W.roots.toEnumFinset
  let z : ι → ℝ := fun a => a.val.1.re
  have hz : ∀ a : ι, (z a : ℂ) = a.val.1 := by
    intro a
    have hm := Multiset.mem_of_mem_toEnumFinset a.property
    have he : W.eval a.val.1 = 0 := (Polynomial.mem_roots hwr).mp hm
    apply Complex.ext
    · rfl
    · simpa using (hr _ he).symm
  have hWp : W = C l * rootPoly Finset.univ (fun i => (z i : ℂ)) := by
    simpa only [hz, l] using polynomial_root_representation W
  have hW₀p : W₀ = rootPoly Finset.univ (fun i => (z i : ℂ)) := by
    rw [hWeq, hWp, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hl, C_1, one_mul]
  let s := q.roots.toFinset
  have hqp : q = C q.leadingCoeff * rootPoly s id := simple_root_representation q hqsep
  have hqc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have ht : ∀ a ∈ s, ∀ i : ι, a ≠ z i := by
    intro a ha i hai
    have hqa : q.eval a = 0 := (mem_roots hq).mp (Multiset.mem_toFinset.mp ha)
    have hda : q.derivative.eval a ≠ 0 := by
      exact (coprime_eval hqsep a).resolve_left (not_ne_iff.mpr hqa)
    have hpa : p.eval a ≠ 0 := by
      exact (coprime_eval hc a).resolve_right (not_ne_iff.mpr hqa)
    have hwa : W.eval a ≠ 0 := by simpa [W, wronskian, hqa] using mul_ne_zero hda hpa
    apply hwa
    rw [hai, hz i]
    exact (mem_roots hwr).mp (Multiset.mem_of_mem_toEnumFinset i.property)
  have hn : 2 * s.card ≤ Fintype.card ι := by
    dsimp [s, ι]
    rw [Fintype.card_coe, Multiset.card_toEnumFinset,
      Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hqsep),
      ← (IsAlgClosed.splits q).natDegree_eq_card_roots,
      ← (IsAlgClosed.splits W).natDegree_eq_card_roots]
    exact hd
  have htt : (s : Set ℂ).Pairwise (fun a b : ℂ => id a ≠ id b) := fun _ _ _ _ h => h
  have hb : ∀ a ∈ s, CriticalReality.charge (fun i => (z i : ℂ)) id (s.erase a) a = 0 := by
    intro a ha
    have hqa : q.eval a = 0 := (mem_roots hq).mp (Multiset.mem_toFinset.mp ha)
    have hqroot := rootPoly_at_root q.leadingCoeff hqc s id htt a ha
    rw [← hqp] at hqroot
    simp only [id_eq] at hqroot
    have hpa : p.eval a ≠ 0 := by
      exact (coprime_eval hc a).resolve_right (not_ne_iff.mpr hqa)
    have hwa : W.eval a ≠ 0 := by
      simpa [W, wronskian, hqa] using mul_ne_zero hqroot.1 hpa
    have hwl := scaled_rootPoly_log l hl Finset.univ (fun i => (z i : ℂ)) a
      (fun i _ => ht a ha i)
    rw [← hWp] at hwl
    have hid : W.derivative.eval a / W.eval a = q.derivative.derivative.eval a / q.derivative.eval a := by
      dsimp [W]
      simp only [wronskian, derivative_sub, derivative_mul, eval_sub, eval_mul, eval_add, hqa,
        zero_mul]
      have hdq : q.derivative.eval a ≠ 0 := hqroot.1
      field_simp [hpa, hdq]
      ring
    change (∑ i : ι, (a - (z i : ℂ))⁻¹) - 2 * ∑ b ∈ s.erase a, (a - id b)⁻¹ = 0
    rw [← hwl, hid, hqroot.2]
    simp only [id_eq, sub_self]
  have hVr : RealCoeffs V₀ := by
    apply realCoeffs_of_eval_real V₀ (W₀ * q) (mul_ne_zero hW₀ hq)
    intro x hx
    have hwx : W₀.eval (x : ℂ) ≠ 0 := fun h => hx (by simp [h])
    have hqx : q.eval (x : ℂ) ≠ 0 := fun h => hx (by simp [h])
    have hxx : ∀ i : ι, (x : ℂ) ≠ z i := by
      intro i hi
      apply hwx
      rw [hW₀p]
      simp only [rootPoly, eval_prod, eval_sub, eval_X, eval_C]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact sub_eq_zero.mpr hi
    have hxs : ∀ a ∈ s, (x : ℂ) ≠ id a := by
      intro a ha he
      apply hqx
      rw [he]
      exact (mem_roots hq).mp (Multiset.mem_toFinset.mp ha)
    have hspectral := CriticalReality.spectral_real z id s x hxx hxs ht htt hn hb
    have hqlog := scaled_rootPoly_log q.leadingCoeff hqc s id (x : ℂ) hxs
    have hqlog2 := scaled_rootPoly_log_two q.leadingCoeff hqc s id (x : ℂ) hxs
    rw [← hqp] at hqlog hqlog2
    have hwlog := rootPoly_log Finset.univ (fun i => (z i : ℂ)) (x : ℂ) (fun i _ => hxx i)
    rw [← hW₀p] at hwlog
    have hvx := congrArg (fun f : ℂ[X] => f.eval (x : ℂ)) hqe
    simp only [eval_add, eval_sub, eval_mul, eval_zero] at hvx
    have heval : CriticalReality.spectral (fun i => (z i : ℂ)) id s (x : ℂ) =
        (1 / 2 : ℂ) * (∑ i : ι, ((x : ℂ) - z i)⁻¹) ^ 2 +
          (∑ i : ι, (((x : ℂ) - z i)⁻¹) ^ 2) - 2 * (V₀.eval (x : ℂ) / W₀.eval (x : ℂ)) := by
      exact spectral_identity (fun i => (z i : ℂ)) id s x _ _ _ _ _ _
        hwx hqx hvx hqlog hqlog2 hwlog
    have hratio : (V₀.eval (x : ℂ) / W₀.eval (x : ℂ)).im = 0 := by
      exact spectral_ratio_real z id s x _ heval hspectral
    have hrw := realCoeffs_eval hWr x
    rw [← div_mul_cancel₀ (V₀.eval (x : ℂ)) hwx]
    simp [Complex.mul_im, hratio, hrw]
  apply real_basis_of_ode p q W₀ (-W₀.derivative) V₀ hWr
    (realCoeffs_neg (realCoeffs_derivative hWr)) hVr hW₀ hwr
  · simpa only [neg_mul, sub_eq_add_neg] using hpe
  · simpa only [neg_mul, sub_eq_add_neg] using hqe

private lemma separable_of_eval (p : ℂ[X]) (h : ∀ a : ℂ, p.eval a = 0 → p.derivative.eval a ≠ 0) :
    p.Separable := by
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  simp only [coe_aeval_eq_eval]
  intro a
  by_cases ha : p.eval a = 0
  · exact Or.inr (h a ha)
  · exact Or.inl ha

private lemma wronskian_linear (p q : ℂ[X]) (a b : ℂ) :
    wronskian q (C a * p + C b * q) = C a * wronskian q p := by
  simp only [← smul_eq_C_mul, ← wronskianBilin_apply, map_add, map_smul]
  simp [wronskian_self_eq_zero]

private lemma nonzero_combination (p q : ℂ[X]) (hw : wronskian q p ≠ 0)
    (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) : C a * p + C b * q ≠ 0 := by
  intro h
  have hwq : C a * wronskian q p = 0 := by rw [← wronskian_linear, h, wronskian_zero_right]
  have ha : a = 0 := C_eq_zero.mp ((mul_eq_zero.mp hwq).resolve_right hw)
  have hb : b ≠ 0 := hab.resolve_left (not_ne_iff.mpr ha)
  have hq : q ≠ 0 := by intro hq; apply hw; rw [hq, wronskian_zero_left]
  simp only [ha, C_0, zero_mul, zero_add] at h
  exact mul_ne_zero (C_ne_zero.mpr hb) hq h

private lemma good_fiber (p q : ℂ[X]) (hq : q ≠ 0) (hc : IsCoprime p q)
    (hw : wronskian q p ≠ 0) :
    ∃ a : ℝ, q.eval (a : ℂ) ≠ 0 ∧ (wronskian q p).eval (a : ℂ) ≠ 0 ∧
      (p.coeff (max p.natDegree q.natDegree) * q.eval (a : ℂ) -
        q.coeff (max p.natDegree q.natDegree) * p.eval (a : ℂ)) ≠ 0 ∧
      (C (q.eval (a : ℂ)) * p - C (p.eval (a : ℂ)) * q).Separable := by
  classical
  let d := max p.natDegree q.natDegree
  let L := C (p.coeff d) * q - C (q.coeff d) * p
  have hp : p ≠ 0 := by intro hp; apply hw; rw [hp, wronskian_zero_right]
  have hL : L ≠ 0 := by
    have hn : -q.coeff d ≠ 0 ∨ p.coeff d ≠ 0 := by
      rcases le_total p.natDegree q.natDegree with hd | hd
      · left
        simpa only [d, max_eq_right hd, neg_ne_zero, leadingCoeff] using leadingCoeff_ne_zero.mpr hq
      · right
        simpa only [d, max_eq_left hd, leadingCoeff] using leadingCoeff_ne_zero.mpr hp
    have h := nonzero_combination p q hw (-q.coeff d) (p.coeff d) hn
    convert h using 1
    simp only [L, C_neg]
    ring
  let f := fun r : ℂ => C (q.eval r) * p - C (p.eval r) * q
  have hf : ∀ r : ℂ, f r ≠ 0 := by
    intro r
    have hh := coprime_eval hc r
    have h := nonzero_combination p q hw (q.eval r) (-p.eval r)
      (hh.elim (fun h => Or.inr (neg_ne_zero.mpr h)) Or.inl)
    simpa only [f, C_neg, neg_mul, sub_eq_add_neg] using h
  let B := q * wronskian q p * L * ∏ r ∈ (wronskian q p).roots.toFinset, f r
  have hB : B ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hq hw) hL)
    (Finset.prod_ne_zero_iff.mpr fun r _ => hf r)
  obtain ⟨a, ha⟩ := exists_real_eval_ne_zero B hB
  have hqa : q.eval (a : ℂ) ≠ 0 := by intro h; apply ha; simp [B, h]
  have hwa : (wronskian q p).eval (a : ℂ) ≠ 0 := by intro h; apply ha; simp [B, h]
  have hla : L.eval (a : ℂ) ≠ 0 := by intro h; apply ha; simp [B, h]
  have hfa : ∀ r ∈ (wronskian q p).roots.toFinset, (f r).eval (a : ℂ) ≠ 0 := by
    intro r hr h
    apply ha
    have hz : (∏ r ∈ (wronskian q p).roots.toFinset, (f r).eval (a : ℂ)) = 0 :=
      Finset.prod_eq_zero hr h
    simp only [B, eval_mul, eval_prod, hz, mul_zero]
  refine ⟨a, hqa, hwa, ?_, ?_⟩
  · simpa [L, d] using hla
  · apply separable_of_eval
    intro r hr hdr
    have hcr : (wronskian q p).eval r = 0 := by
      have h := congrArg (fun g : ℂ[X] => g.eval r) (wronskian_linear p q
        (q.eval (a : ℂ)) (-p.eval (a : ℂ)))
      have hh : C (q.eval (a : ℂ)) * p + C (-p.eval (a : ℂ)) * q =
          C (q.eval (a : ℂ)) * p - C (p.eval (a : ℂ)) * q := by simp [sub_eq_add_neg]
      rw [hh] at h
      simp only [wronskian, eval_sub, eval_mul, eval_C, hr, hdr, mul_zero, sub_self] at h
      simpa only [wronskian, eval_sub, eval_mul] using (mul_eq_zero.mp h.symm).resolve_left hqa
    have hf0 : (f r).eval (a : ℂ) = 0 := by
      simp only [f, eval_sub, eval_mul, eval_C] at hr ⊢
      linear_combination -hr
    exact hfa r (Multiset.mem_toFinset.mpr ((mem_roots hw).mpr hcr)) hf0

private lemma reflect_eval (p : ℂ[X]) (d : ℕ) (hp : p.natDegree ≤ d) (x : ℂ) (hx : x ≠ 0) :
    (p.reflect d).eval x = x ^ d * p.eval x⁻¹ := by
  let := invertibleOfNonzero (inv_ne_zero hx)
  have h := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) x⁻¹ d p hp
  simp only [invOf_eq_inv, inv_inv, eval₂_id, inv_pow] at h
  have hxpow : x ^ d ≠ 0 := pow_ne_zero d hx
  calc
    (p.reflect d).eval x = ((p.reflect d).eval x * (x ^ d)⁻¹) * x ^ d := by
      rw [mul_assoc, inv_mul_cancel₀ hxpow, mul_one]
    _ = p.eval x⁻¹ * x ^ d := congrArg (fun c => c * x ^ d) h
    _ = _ := mul_comm _ _

private lemma euler_coeff (p : ℂ[X]) (n : ℕ) : (X * p.derivative).coeff n = p.coeff n * n := by
  cases n with
  | zero => simp
  | succ n => simp only [coeff_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]

private lemma reflect_euler (p : ℂ[X]) (d : ℕ) (hp : p.natDegree ≤ d) :
    X * (p.reflect d).derivative = C (d : ℂ) * p.reflect d - (X * p.derivative).reflect d := by
  ext n
  rcases n with _ | n
  · simp only [coeff_sub, coeff_C_mul, coeff_reflect, revAt_zero]
    rcases d with _ | d
    · simp
    · simp [coeff_X_mul, coeff_derivative, mul_comm]
  · rw [coeff_X_mul, coeff_derivative, coeff_sub, coeff_C_mul, coeff_reflect, coeff_reflect]
    by_cases hn : n + 1 ≤ d
    · rw [revAt_le hn, euler_coeff]
      have hd : (d : ℂ) = (n + 1 : ℂ) + ((d - (n + 1) : ℕ) : ℂ) := by
        exact_mod_cast (Nat.add_sub_of_le hn).symm
      rw [hd]
      ring
    · have hn' : d < n + 1 := Nat.lt_of_not_ge hn
      rw [revAt_eq_self_of_lt hn', coeff_X_mul, coeff_derivative]
      have h0 : p.coeff (n + 1) = 0 := coeff_eq_zero_of_natDegree_lt (hp.trans_lt hn')
      simp [h0]

private lemma reflect_derivative_eval (p : ℂ[X]) (d : ℕ) (hp : p.natDegree ≤ d)
    (x : ℂ) (hx : x ≠ 0) :
    x ^ 2 * (p.reflect d).derivative.eval x =
      (d : ℂ) * x * (p.reflect d).eval x - x ^ d * p.derivative.eval x⁻¹ := by
  have hd : (X * p.derivative).natDegree ≤ d := by
    by_cases hpd : p.derivative = 0
    · simp [hpd]
    · have hp' : 1 ≤ p.natDegree := by
        by_contra hn
        have h0 : p.natDegree = 0 := by omega
        exact hpd (derivative_of_natDegree_zero h0)
      have h := natDegree_mul_le (p := (X : ℂ[X])) (q := p.derivative)
      have h' := natDegree_derivative_le p
      simpa using h.trans (by rw [natDegree_X]; omega)
  have he := congrArg (fun f : ℂ[X] => f.eval x) (reflect_euler p d hp)
  simp only [eval_mul, eval_X, eval_sub, eval_C] at he
  rw [reflect_eval _ d hd x hx] at he
  simp only [eval_mul, eval_X] at he
  have h := congrArg (fun c => x * c) he
  have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  calc
    _ = x * (x * (p.reflect d).derivative.eval x) := by ring
    _ = x * ((d : ℂ) * (p.reflect d).eval x - x ^ d * (x⁻¹ * p.derivative.eval x⁻¹)) := h
    _ = _ := by
      calc
        _ = (d : ℂ) * x * (p.reflect d).eval x - x ^ d * (x * x⁻¹) * p.derivative.eval x⁻¹ := by ring
        _ = _ := by rw [hxx, mul_one]

private lemma reflect_simple (p : ℂ[X]) (d : ℕ) (hp : p.natDegree ≤ d)
    (hd : p.coeff d ≠ 0) (hs : p.Separable) : (p.reflect d).Separable := by
  apply separable_of_eval
  intro x hx hdx
  have hx0 : x ≠ 0 := by
    intro h0
    subst x
    apply hd
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero] at hx
    exact hx
  have hev := reflect_eval p d hp x hx0
  have hde := reflect_derivative_eval p d hp x hx0
  have hpz : p.eval x⁻¹ = 0 := by
    rw [hx] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero d hx0)
  have hpd : p.derivative.eval x⁻¹ = 0 := by
    rw [hx, hdx] at hde
    simp only [mul_zero, zero_sub] at hde
    exact (mul_eq_zero.mp (neg_eq_zero.mp hde.symm)).resolve_left (pow_ne_zero d hx0)
  exact (coprime_eval hs x⁻¹).elim (fun h => h hpz) (fun h => h hpd)

private lemma scalar_inversion_wronskian (x n h P Q DP DQ p q dp dq : ℂ)
    (hh : h ≠ 0) (hp : P = h * p) (hq : Q = h * q)
    (hdp : x ^ 2 * DP = n * x * P - h * dp)
    (hdq : x ^ 2 * DQ = n * x * Q - h * dq)
    (hw : Q * DP - DQ * P = 0) : q * dp - dq * p = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hh)
  rw [mul_zero]
  simp only [hp, hq] at hdp hdq hw
  linear_combination (h * q) * hdp - (h * p) * hdq - x ^ 2 * hw

private lemma reflect_wronskian_root (p q : ℂ[X]) (d : ℕ) (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (x : ℂ) (hx : x ≠ 0)
    (hw : (wronskian (q.reflect d) (p.reflect d)).eval x = 0) :
    (wronskian q p).eval x⁻¹ = 0 := by
  simp only [wronskian, eval_sub, eval_mul] at hw ⊢
  exact scalar_inversion_wronskian x d (x ^ d) _ _ _ _ _ _ _ _
    (pow_ne_zero d hx) (reflect_eval p d hp x hx) (reflect_eval q d hq x hx)
    (reflect_derivative_eval p d hp x hx) (reflect_derivative_eval q d hq x hx) hw

private lemma wronskian_top (p q : ℂ[X]) (m : ℕ) (hp : p.natDegree ≤ m + 1)
    (hq : q.natDegree ≤ m) :
    (wronskian q p).coeff (2 * m) = q.coeff m * p.coeff (m + 1) := by
  have hpd : p.derivative.natDegree ≤ m := (natDegree_derivative_le p).trans (by omega)
  have ha : (q * p.derivative).coeff (2 * m) =
      q.coeff m * (p.coeff (m + 1) * (m + 1)) := by
    rw [show 2 * m = m + m by omega, coeff_mul_add_eq_of_natDegree_le hq hpd, coeff_derivative]
  rcases m with _ | m
  · have hqd : q.derivative = 0 := derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero hq)
    simp [wronskian, hqd, coeff_derivative]
  · have hqd : q.derivative.natDegree ≤ m := (natDegree_derivative_le q).trans (by omega)
    have hb : (q.derivative * p).coeff (2 * (m + 1)) =
        (q.coeff (m + 1) * (m + 1)) * p.coeff (m + 1 + 1) := by
      rw [show 2 * (m + 1) = m + (m + 1 + 1) by omega,
        coeff_mul_add_eq_of_natDegree_le hqd hp, coeff_derivative]
    rw [wronskian, coeff_sub, ha, hb]
    push_cast
    ring

private lemma taylor_wronskian (p q : ℂ[X]) (a : ℂ) :
    wronskian (taylor a q) (taylor a p) = taylor a (wronskian q p) := by
  simp only [wronskian, ← taylor_derivative, map_sub, taylor_mul]

private def RealBasis (p q : ℂ[X]) : Prop :=
  ∃ (P Q : ℝ[X]) (a b c d : ℂ), Q ≠ 0 ∧ a * d - b * c ≠ 0 ∧
    p = C a * P.map Complex.ofRealHom + C b * Q.map Complex.ofRealHom ∧
    q = C c * P.map Complex.ofRealHom + C d * Q.map Complex.ofRealHom

private lemma realBasis_reflect (p q : ℂ[X]) (n : ℕ)
    (h : RealBasis (p.reflect n) (q.reflect n)) : RealBasis p q := by
  obtain ⟨P, Q, a, b, c, d, hQ, hdet, hp, hq⟩ := h
  refine ⟨P.reflect n, Q.reflect n, a, b, c, d,
    (reflect_eq_zero_iff.not.mpr hQ), hdet, ?_, ?_⟩
  · have hh := congrArg (Polynomial.reflect n) hp
    simpa only [reflect_reflect, reflect_add, reflect_C_mul, reflect_map] using hh
  · have hh := congrArg (Polynomial.reflect n) hq
    simpa only [reflect_reflect, reflect_add, reflect_C_mul, reflect_map] using hh

private lemma realBasis_taylor (p q : ℂ[X]) (r : ℝ)
    (h : RealBasis (taylor (r : ℂ) p) (taylor (r : ℂ) q)) : RealBasis p q := by
  obtain ⟨P, Q, a, b, c, d, hQ, hdet, hp, hq⟩ := h
  refine ⟨taylor (-r) P, taylor (-r) Q, a, b, c, d,
    (taylor_eq_zero (-r) Q).not.mpr hQ, hdet, ?_, ?_⟩
  · have hh := congrArg (taylor (-(r : ℂ))) hp
    simpa only [taylor_taylor, neg_add_cancel, taylor_zero, map_add, taylor_mul,
      taylor_C, map_taylor, Complex.ofRealHom_eq_coe, Complex.ofReal_neg] using hh
  · have hh := congrArg (taylor (-(r : ℂ))) hq
    simpa only [taylor_taylor, neg_add_cancel, taylor_zero, map_add, taylor_mul,
      taylor_C, map_taylor, Complex.ofRealHom_eq_coe, Complex.ofReal_neg] using hh

private lemma realBasis_linear_inverse (p q : ℂ[X]) (a b : ℂ) (ha : a ≠ 0)
    (h : RealBasis q (C a * p - C b * q)) : RealBasis p q := by
  obtain ⟨P, Q, c, d, e, f, hQ, hdet, hq, hr⟩ := h
  refine ⟨P, Q, (e + b * c) / a, (f + b * d) / a, c, d, hQ, ?_, ?_, hq⟩
  · intro hz
    have hh : ((e + b * c) / a * d - (f + b * d) / a * c) =
        -(c * f - d * e) / a := by ring
    rw [hh] at hz
    exact hdet (neg_eq_zero.mp ((div_eq_zero_iff).mp hz |>.resolve_right ha))
  · apply mul_left_cancel₀ (C_ne_zero.mpr ha)
    have h1 : C a * C ((e + b * c) / a) = C (e + b * c) := by
      rw [← C_mul]; congr 1; field_simp
    have h2 : C a * C ((f + b * d) / a) = C (f + b * d) := by
      rw [← C_mul]; congr 1; field_simp
    rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2]
    rw [sub_eq_iff_eq_add] at hr
    rw [hr, hq]
    simp only [C_add, C_mul]
    ring

private lemma reduce_to_low_degree (p q : ℂ[X]) (hq : q ≠ 0) (hc : IsCoprime p q)
    (hw : wronskian q p ≠ 0)
    (hr : ∀ z, (wronskian q p).eval z = 0 → z.im = 0) : RealBasis p q := by
  classical
  obtain ⟨a, hqa, hwa, hla, hsep⟩ := good_fiber p q hq hc hw
  let d := max p.natDegree q.natDegree
  have hp : p.natDegree ≤ d := le_max_left _ _
  have hq' : q.natDegree ≤ d := le_max_right _ _
  let r := C (q.eval (a : ℂ)) * p - C (p.eval (a : ℂ)) * q
  have hrd : r.natDegree ≤ d := by
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans hp) ((natDegree_C_mul_le _ _).trans hq')
  have hrcoeff : r.coeff d ≠ 0 := by
    change (C (q.eval (a : ℂ)) * p - C (p.eval (a : ℂ)) * q).coeff d ≠ 0
    rw [coeff_sub, coeff_C_mul, coeff_C_mul]
    simpa only [d, mul_comm] using hla
  have hdpos : 0 < d := by
    by_contra hn
    have hd0 : d = 0 := by omega
    have hpd : p.derivative = 0 := derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero (hd0 ▸ hp))
    have hqd : q.derivative = 0 := derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero (hd0 ▸ hq'))
    exact hw (by simp [wronskian, hpd, hqd])
  have hrc : IsCoprime q r := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    simp only [coe_aeval_eq_eval]
    intro x
    by_cases hqx : q.eval x = 0
    · right
      have hpx := (coprime_eval hc x).resolve_right (not_ne_iff.mpr hqx)
      simpa [r, hqx] using mul_ne_zero hqa hpx
    · exact Or.inl hqx
  let P := taylor (a : ℂ) q
  let Q := taylor (a : ℂ) r
  have hPd : P.natDegree ≤ d := by simpa only [P, natDegree_taylor] using hq'
  have hQd : Q.natDegree ≤ d := by simpa only [Q, natDegree_taylor] using hrd
  have hQtop : Q.coeff d ≠ 0 := by
    have hrd' : r.natDegree = d := natDegree_eq_of_le_of_coeff_ne_zero hrd hrcoeff
    have h := coeff_taylor_natDegree (r := (a : ℂ)) (f := r)
    rw [hrd'] at h
    change (taylor (a : ℂ) r).coeff d ≠ 0
    rw [h]
    exact leadingCoeff_ne_zero.mpr (fun hz => hrcoeff (by simp [hz]))
  have hPzero : P.coeff 0 ≠ 0 := by simpa only [P, taylor_coeff_zero] using hqa
  have hQzero : Q.coeff 0 = 0 := by simp [Q, taylor_coeff_zero, r, mul_comm]
  have hQone : Q.coeff 1 ≠ 0 := by
    have he : r.eval (a : ℂ) = 0 := by simp [r, mul_comm]
    have h := (coprime_eval hsep (a : ℂ)).resolve_left (not_ne_iff.mpr he)
    simpa only [Q, taylor_coeff_one] using h
  let shift : ℂ[X] →+* ℂ[X] := taylorAlgHom (a : ℂ)
  have shift_apply (f : ℂ[X]) : shift f = taylor (a : ℂ) f :=
    congrFun (congrArg DFunLike.coe (coe_taylorAlgHom (a : ℂ))) f
  have hPQc : IsCoprime P Q := by
    simpa only [P, Q, shift_apply] using hrc.map shift
  have hQsep : Q.Separable := by
    rw [separable_def]
    change IsCoprime (taylor (a : ℂ) r) (derivative (taylor (a : ℂ) r))
    rw [← taylor_derivative]
    simpa only [shift_apply] using IsCoprime.map hsep shift
  let PP := P.reflect d
  let QQ := Q.reflect d
  have hPPd : PP.natDegree ≤ d := natDegree_reflect_le.trans (max_le le_rfl hPd)
  have hQQd : QQ.natDegree ≤ d := natDegree_reflect_le.trans (max_le le_rfl hQd)
  have hPPtop : PP.coeff d ≠ 0 := by simpa [PP, coeff_reflect, revAt_le] using hPzero
  have hQQtop : QQ.coeff d = 0 := by simpa [QQ, coeff_reflect, revAt_le] using hQzero
  have hQQnext : QQ.coeff (d - 1) ≠ 0 := by
    simpa only [QQ, coeff_reflect, revAt_le (Nat.sub_le d 1),
      Nat.sub_sub_self (by omega : 1 ≤ d)] using hQone
  have hQQdeg : QQ.natDegree ≤ d - 1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_cases hnd : n = d
    · simpa [hnd] using hQQtop
    · exact coeff_eq_zero_of_natDegree_lt (hQQd.trans_lt (by omega))
  have hQQnz : QQ ≠ 0 := fun h => hQQnext (by simp [h])
  have hQQsep : QQ.Separable := reflect_simple Q d hQd hQtop hQsep
  have hQdegree : Q.natDegree = d := natDegree_eq_of_le_of_coeff_ne_zero hQd hQtop
  have hmax : max P.natDegree Q.natDegree = d := by
    rw [hQdegree, max_eq_right hPd]
  have hPQw : wronskian P Q ≠ 0 := by
    intro hz
    have hdz := (hPQc.wronskian_eq_zero_iff.mp hz).2
    exact hQone (by simpa [coeff_derivative] using congrArg (fun f : ℂ[X] => f.coeff 0) hdz)
  -- Reflection clears the common denominator after precomposing by the reciprocal map.
  have hinversion := isCoprime_and_wronskian_ne_zero_comp_of_wronskian_ne_zero
    (u := (1 : ℂ[X])) (v := X) (s := P) (t := Q) (U := PP) (V := QQ)
    isCoprime_one_left (by simp) (by simp [wronskian]) hPQc (hmax ▸ hdpos) hPQw
    (by simpa only [hmax, eval_X, eval_one, one_div] using reflect_eval P d hPd)
    (by simpa only [hmax, eval_X, eval_one, one_div] using reflect_eval Q d hQd)
  have hPPQQc : IsCoprime PP QQ := hinversion.1
  have hwwcoeff : (wronskian QQ PP).coeff (2 * (d - 1)) ≠ 0 := by
    have hd : d - 1 + 1 = d := by omega
    rw [wronskian_top PP QQ (d - 1) (by simpa only [hd] using hPPd) hQQdeg, hd]
    exact mul_ne_zero hQQnext hPPtop
  have hww : wronskian QQ PP ≠ 0 := by
    rw [← wronskian_neg_eq]
    exact neg_ne_zero.mpr hinversion.2.2
  have hbound : 2 * QQ.natDegree ≤ (wronskian QQ PP).natDegree :=
    (Nat.mul_le_mul_left 2 hQQdeg).trans (le_natDegree_of_ne_zero hwwcoeff)
  have hreal : ∀ z, (wronskian QQ PP).eval z = 0 → z.im = 0 := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    have hinv := reflect_wronskian_root P Q d hPd hQd x hx0 hx
    have hwrq : wronskian r q = -C (q.eval (a : ℂ)) * wronskian q p := by
      simp only [r, wronskian, derivative_sub, derivative_C_mul]
      ring
    rw [taylor_wronskian q r (a : ℂ), hwrq] at hinv
    simp only [taylor_apply, eval_comp, eval_add, eval_X, eval_C, eval_mul, eval_neg] at hinv
    have hw0 := (mul_eq_zero.mp hinv).resolve_left (neg_ne_zero.mpr hqa)
    have hir := hr (x⁻¹ + (a : ℂ)) hw0
    have hi : x⁻¹.im = 0 := by simpa using hir
    have hcomplex : ((x⁻¹.re : ℝ) : ℂ) = x⁻¹ := Complex.ext (by simp) (by simpa using hi.symm)
    have hxreal : x = (((x⁻¹.re)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv, hcomplex, inv_inv]
    rw [hxreal]
    rfl
  have hrealBasis : RealBasis PP QQ := low_degree_reality PP QQ hQQnz hQQsep hPPQQc hww hreal hbound
  have hPQ : RealBasis P Q := realBasis_reflect P Q d hrealBasis
  have hqr : RealBasis q r := realBasis_taylor q r a hPQ
  exact realBasis_linear_inverse p q (q.eval (a : ℂ)) (p.eval (a : ℂ)) hqa hqr

end PolynomialReality

/-- If every root of the Wronskian of a coprime complex polynomial pair is real, the pair
is an invertible complex linear combination of two real polynomials. In rational function
coordinates, this is the Eremenko–Gabrielov theorem on real critical points, including
critical poles. The second real polynomial is nonzero. -/
public theorem exists_real_basis_of_wronskian_roots_real (p q : ℂ[X]) (hq : q ≠ 0) (hpq : IsCoprime p q)
    (hcritical : ∀ z : ℂ, (wronskian q p).eval z = 0 → z.im = 0) :
    ∃ (P Q : ℝ[X]) (a b c d : ℂ),
      Q ≠ 0 ∧ a * d - b * c ≠ 0 ∧
      p = C a * P.map Complex.ofRealHom + C b * Q.map Complex.ofRealHom ∧
      q = C c * P.map Complex.ofRealHom + C d * Q.map Complex.ofRealHom := by
  have hw : wronskian q p ≠ 0 := by
    intro h
    have hi := hcritical Complex.I (by simp [h])
    simp at hi
  exact PolynomialReality.reduce_to_low_degree p q hq hpq hw hcritical

end

end Polynomial
