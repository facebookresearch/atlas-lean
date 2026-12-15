/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.StochasticFoodChain.Model
public import Mathlib

/-! Helpers for the stochastic food chain persistence and extinction theorem. -/

@[expose] public section
open WantedExt.Biology.StochasticFoodChainWanted Matrix

namespace Domains.Biology.Ecology.StochasticFoodChain.FoodChainEq
variable {n : ℕ} (a : Coefficients n)

theorem coordinate_of_lt {m : ℕ} (x : State m) {k : ℕ} (hk : k < m) :
    coordinate x k = x ⟨k, hk⟩ := by simp [coordinate, hk]

theorem coordinate_of_le {m : ℕ} (x : State m) {k : ℕ} (hk : m ≤ k) :
    coordinate x k = 0 := by simp [coordinate, Nat.not_lt.mpr hk]

/- Row formula for the equilibrium matrix. -/
theorem mulVec_apply (j : ℕ) (y : Fin j → ℝ) (i : Fin j) :
    (equilibriumMatrix a j *ᵥ y) i =
      (if i.val = 0 then a.selfLimitation * coordinate y 0
        else -coordinate a.efficiency i.val * coordinate y (i.val - 1)) +
      coordinate a.attack i.val * coordinate y (i.val + 1) := by
  classical
  have hsplit : ∀ k : Fin j, equilibriumMatrix a j i k * y k =
      (if k.val = 0 ∧ i.val = 0 then a.selfLimitation * y k else 0) +
      (if k.val = i.val + 1 then coordinate a.attack i.val * y k else 0) +
      (if k.val + 1 = i.val then -coordinate a.efficiency i.val * y k else 0) := by
    intro k
    simp only [equilibriumMatrix]
    split_ifs <;> first | (exfalso; omega) | ring1
  simp only [mulVec, dotProduct, hsplit, Finset.sum_add_distrib]
  have hA : (∑ k : Fin j, if k.val = 0 ∧ i.val = 0 then a.selfLimitation * y k else 0) =
      if i.val = 0 then a.selfLimitation * coordinate y 0 else 0 := by
    by_cases hi : i.val = 0
    · have hj : 0 < j := by omega
      rw [Finset.sum_eq_single ⟨0, hj⟩]
      · simp [hi, coordinate_of_lt y hj]
      · intro b _ hb
        have : b.val ≠ 0 := fun h => hb (Fin.ext h)
        simp [this]
      · simp
    · simp [hi]
  have hB : (∑ k : Fin j, if k.val = i.val + 1 then coordinate a.attack i.val * y k else 0) =
      coordinate a.attack i.val * coordinate y (i.val + 1) := by
    by_cases hlt : i.val + 1 < j
    · rw [Finset.sum_eq_single ⟨i.val + 1, hlt⟩]
      · simp [coordinate_of_lt y hlt]
      · intro b _ hb
        have : b.val ≠ i.val + 1 := fun h => hb (Fin.ext h)
        simp [this]
      · simp
    · rw [coordinate_of_le y (by omega)]
      simp only [mul_zero]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : k.val ≠ i.val + 1 := by have := k.isLt; omega
      simp [this]
  have hC : (∑ k : Fin j, if k.val + 1 = i.val then -coordinate a.efficiency i.val * y k else 0) =
      if i.val = 0 then 0 else -coordinate a.efficiency i.val * coordinate y (i.val - 1) := by
    by_cases hi : i.val = 0
    · simp only [hi, ite_true]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp
    · have hlt : i.val - 1 < j := by have := i.isLt; omega
      rw [Finset.sum_eq_single ⟨i.val - 1, hlt⟩]
      · have : i.val - 1 + 1 = i.val := by omega
        simp [hi, this, coordinate_of_lt y hlt]
      · intro b _ hb
        have : b.val + 1 ≠ i.val := fun h => hb (Fin.ext (by simp; omega))
        simp [this]
      · simp
  rw [hA, hB, hC]
  split_ifs <;> ring

/- The row expression of the equilibrium matrix, on `ℕ`-indexed vectors. -/
noncomputable def row (i : ℕ) (z : ℕ → ℝ) : ℝ :=
  (if i = 0 then a.selfLimitation * z 0 else -coordinate a.efficiency i * z (i - 1)) +
    coordinate a.attack i * z (i + 1)

theorem mulVec_eq_row (j : ℕ) (y : Fin j → ℝ) (i : Fin j) :
    (equilibriumMatrix a j *ᵥ y) i = row a i.val (coordinate y) :=
  mulVec_apply a j y i

theorem row_sub (i : ℕ) (z w : ℕ → ℝ) : row a i (z - w) = row a i z - row a i w := by
  simp only [row, Pi.sub_apply]; split_ifs <;> ring

theorem coordinate_sub {m : ℕ} (x y : State m) :
    coordinate (x - y) = coordinate x - coordinate y := by
  funext k; simp only [coordinate, Pi.sub_apply]; split_ifs <;> simp

/- Downward positivity: if `E i * X (i - 1) = C i * X (i + 1) + D i` for `1 ≤ i < j` with
`E, D > 0` and `C ≥ 0`, `X (j - 1) > 0` and `X j = 0`, then `X k > 0` for `k < j`. -/
theorem down_pos (j : ℕ) (X E C D : ℕ → ℝ) (hE : ∀ i, 1 ≤ i → i < j → 0 < E i)
    (hC : ∀ i, 1 ≤ i → i < j → 0 ≤ C i) (hD : ∀ i, 1 ≤ i → i < j → 0 < D i)
    (hrow : ∀ i, 1 ≤ i → i < j → E i * X (i - 1) = C i * X (i + 1) + D i)
    (htop : 0 < X (j - 1)) (hzero : X j = 0) : ∀ k < j, 0 < X k := by
  suffices h : ∀ m k, k + m = j - 1 → k < j → 0 < X k by
    intro k hk; exact h (j - 1 - k) k (by omega) hk
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k hkm hkj
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have : k = j - 1 := by omega
      rw [this]; exact htop
    · have h1 : 1 ≤ k + 1 := by omega
      have h2 : k + 1 < j := by omega
      have hr := hrow (k + 1) h1 h2
      have hk1 : k + 1 - 1 = k := by omega
      rw [hk1] at hr
      have hX2 : 0 ≤ X (k + 1 + 1) := by
        by_cases hm1 : m = 1
        · have : k + 1 + 1 = j := by omega
          rw [this, hzero]
        · exact (ih (m - 2) (by omega) (k + 2) (by omega) (by omega)).le
      have hpos : 0 < C (k + 1) * X (k + 1 + 1) + D (k + 1) :=
        add_pos_of_nonneg_of_pos (mul_nonneg (hC _ h1 h2) hX2) (hD _ h1 h2)
      rw [← hr] at hpos
      exact pos_of_mul_pos_right hpos (hE _ h1 h2).le

/- Parity structure of the homogeneous rows: if `E i * z (i - 1) = C i * z (i + 1)` for
`1 ≤ i ≤ j - 2` with `E, C > 0`, then each `z (j - 1 - m)` is a positive multiple of
`z (j - 1)` (for even `m`) or of `z (j - 2)` (for odd `m`). -/
theorem parity (j : ℕ) (z E C : ℕ → ℝ) (hE : ∀ i, 1 ≤ i → i + 2 ≤ j → 0 < E i)
    (hC : ∀ i, 1 ≤ i → i + 2 ≤ j → 0 < C i)
    (hrow : ∀ i, 1 ≤ i → i + 2 ≤ j → E i * z (i - 1) = C i * z (i + 1)) :
    ∀ m, m + 1 ≤ j → ∃ p : ℝ, 0 < p ∧
      z (j - 1 - m) = p * (if Even m then z (j - 1) else z (j - 2)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hmj
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m
      · exact ⟨1, one_pos, by simp⟩
      · refine ⟨1, one_pos, ?_⟩
        have : j - 1 - 1 = j - 2 := by omega
        simp [this]
    · obtain ⟨p, hp, hz⟩ := ih (m - 2) (by omega) (by omega)
      set k := j - 1 - m with hk
      have h1 : 1 ≤ k + 1 := by omega
      have h2 : k + 1 + 2 ≤ j := by omega
      have hr := hrow (k + 1) h1 h2
      have e1 : k + 1 - 1 = k := by omega
      have e2 : k + 1 + 1 = j - 1 - (m - 2) := by omega
      rw [e1, e2, hz] at hr
      have hpar : Even (m - 2) ↔ Even m := by
        constructor
        · intro h; have := h.add (even_two); rwa [Nat.sub_add_cancel hm] at this
        · intro h; exact (Nat.even_sub hm).mpr (by simp [h])
      refine ⟨C (k + 1) * p / E (k + 1), div_pos (mul_pos (hC _ h1 h2) hp) (hE _ h1 h2), ?_⟩
      have hEne : E (k + 1) ≠ 0 := (hE _ h1 h2).ne'
      rw [show (if Even m then z (j - 1) else z (j - 2)) =
          (if Even (m - 2) then z (j - 1) else z (j - 2)) by simp [hpar]]
      field_simp
      linarith [hr]

section Positive

variable {a}

theorem selfLimitation_pos (ha : a.Positive) : 0 < a.selfLimitation := ha.1

theorem efficiency_pos (ha : a.Positive) {i : ℕ} (h1 : 1 ≤ i) (hn : i < n) :
    0 < coordinate a.efficiency i := by
  rw [coordinate_of_lt _ hn]; exact ha.2.2.1 ⟨i, hn⟩ (by change 0 < i; omega)

theorem attack_pos (ha : a.Positive) {i : ℕ} (hn : i + 1 < n) : 0 < coordinate a.attack i := by
  rw [coordinate_of_lt _ (by omega)]; exact ha.2.2.2.1 ⟨i, by omega⟩ (by simpa using hn)

theorem attack_nonneg (ha : a.Positive) (i : ℕ) : 0 ≤ coordinate a.attack i := by
  by_cases hn : i + 1 < n
  · exact (attack_pos ha hn).le
  · by_cases hi : i < n
    · rw [coordinate_of_lt _ hi, ha.2.2.2.2 ⟨i, hi⟩ (by simp; omega)]
    · rw [coordinate_of_le _ (by omega)]

theorem noiseVariance_nonneg (Γ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : 0 ≤ noiseVariance Γ k := by
  unfold noiseVariance coordinate covariance
  split_ifs
  · simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun l _ => mul_self_nonneg _
  · exact le_rfl

theorem predatorDeath_pos (ha : a.Positive) (Γ : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : k < n) :
    0 < predatorDeath a Γ k := by
  unfold predatorDeath
  rw [coordinate_of_lt _ hk]
  have := ha.2.1 ⟨k, hk⟩
  have := noiseVariance_nonneg Γ k
  linarith

/- The equilibrium matrix of the first `j ≤ n` species has trivial kernel. -/
theorem mulVec_eq_zero (ha : a.Positive) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) {z : Fin j → ℝ}
    (hz : equilibriumMatrix a j *ᵥ z = 0) : z = 0 := by
  set Z := coordinate z with hZ
  have hrow : ∀ i (hi : i < j), row a i Z = 0 := fun i hi => by
    have := congrFun hz ⟨i, hi⟩; rwa [mulVec_eq_row] at this
  have hZj : Z j = 0 := coordinate_of_le z le_rfl
  -- all coordinates vanish
  suffices hall : ∀ k < j, Z k = 0 by
    funext k; have := hall k.val k.isLt; rwa [hZ, coordinate_of_lt z k.isLt] at this
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · have hj1 : j = 1 := by omega
    subst hj1
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have h0 := hrow 0 hj
    simp only [row, ↓reduceIte, zero_add] at h0
    rw [hZj, mul_zero, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (selfLimitation_pos ha).ne'
  · -- the top row gives `Z (j - 2) = 0`
    have htop := hrow (j - 1) (by omega)
    simp only [row, ite_eq_right (show j - 1 ≠ 0 by omega)] at htop
    rw [show j - 1 + 1 = j by omega, hZj, mul_zero, add_zero, show j - 1 - 1 = j - 2 by omega]
      at htop
    have hZ2 : Z (j - 2) = 0 := by
      have he := efficiency_pos ha (i := j - 1) (by omega) (by omega)
      have h' : coordinate a.efficiency (j - 1) * Z (j - 2) = 0 := by linarith
      exact (mul_eq_zero.mp h').resolve_left he.ne'
    have hpar := parity j Z (fun i => coordinate a.efficiency i) (fun i => coordinate a.attack i)
      (fun i h1 h2 => efficiency_pos ha h1 (by omega)) (fun i h1 h2 => attack_pos ha (by omega))
      (fun i h1 h2 => by
        have := hrow i (by omega)
        simp only [row, ite_eq_right (show i ≠ 0 by omega)] at this
        linarith)
    -- row zero
    have h0 := hrow 0 (by omega)
    simp only [row, ↓reduceIte, zero_add] at h0
    obtain ⟨p0, hp0, hz0⟩ := hpar (j - 1) (by omega)
    obtain ⟨p1, hp1, hz1⟩ := hpar (j - 2) (by omega)
    rw [show j - 1 - (j - 1) = 0 by omega] at hz0
    rw [show j - 1 - (j - 2) = 1 by omega] at hz1
    have hs := selfLimitation_pos ha
    have hc := attack_pos ha (i := 0) (by omega)
    have hZtop : Z (j - 1) = 0 := by
      rcases Nat.even_or_odd (j - 1) with he | ho
      · have hno : ¬ Even (j - 2) := by
          rw [Nat.not_even_iff_odd]
          have : j - 1 = (j - 2) + 1 := by omega
          rw [this, Nat.even_add_one] at he; exact Nat.not_even_iff_odd.mp he
        rw [ite_eq_left he] at hz0; rw [ite_eq_right hno, hZ2, mul_zero] at hz1
        rw [hz0, hz1, mul_zero, add_zero] at h0
        have := mul_eq_zero.mp h0
        rcases this with h | h
        · exact absurd h hs.ne'
        · exact (mul_eq_zero.mp h).resolve_left hp0.ne'
      · have he2 : Even (j - 2) := by
          have : j - 1 = (j - 2) + 1 := by omega
          rw [this, Nat.odd_add_one] at ho; exact Nat.not_odd_iff_even.mp ho
        have hno : ¬ Even (j - 1) := Nat.not_even_iff_odd.mpr ho
        rw [ite_eq_right hno, hZ2, mul_zero] at hz0; rw [ite_eq_left he2] at hz1
        rw [hz0, mul_zero, zero_add, hz1] at h0
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h hc.ne'
        · exact (mul_eq_zero.mp h).resolve_left hp1.ne'
    intro k hk
    obtain ⟨p, hp, hzk⟩ := hpar (j - 1 - k) (by omega)
    rw [show j - 1 - (j - 1 - k) = k by omega] at hzk
    rw [hzk]; split_ifs <;> simp [hZtop, hZ2]

/- With the homogeneous rows `1 ≤ i ≤ j - 2`, a homogeneous row zero and `Z (j - 2) < 0`,
the top coordinate `Z (j - 1)` is positive. -/
theorem top_pos (ha : a.Positive) {j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n) (Z : ℕ → ℝ)
    (hrow : ∀ i, 1 ≤ i → i + 2 ≤ j →
      coordinate a.efficiency i * Z (i - 1) = coordinate a.attack i * Z (i + 1))
    (h0 : a.selfLimitation * Z 0 + coordinate a.attack 0 * Z 1 = 0) (hZ2 : Z (j - 2) < 0) :
    0 < Z (j - 1) := by
  have hpar := parity j Z (fun i => coordinate a.efficiency i) (fun i => coordinate a.attack i)
    (fun i h1 h2 => efficiency_pos ha h1 (by omega)) (fun i h1 h2 => attack_pos ha (by omega))
    hrow
  obtain ⟨p0, hp0, hz0⟩ := hpar (j - 1) (by omega)
  obtain ⟨p1, hp1, hz1⟩ := hpar (j - 2) (by omega)
  rw [show j - 1 - (j - 1) = 0 by omega] at hz0
  rw [show j - 1 - (j - 2) = 1 by omega] at hz1
  have hs := selfLimitation_pos ha
  have hc := attack_pos ha (i := 0) (by omega)
  rcases Nat.even_or_odd (j - 1) with he | ho
  · have hno : ¬ Even (j - 2) := by
      rw [Nat.not_even_iff_odd]
      have : j - 1 = (j - 2) + 1 := by omega
      rw [this, Nat.even_add_one] at he; exact Nat.not_even_iff_odd.mp he
    rw [ite_eq_left he] at hz0; rw [ite_eq_right hno] at hz1
    rw [hz0, hz1] at h0
    by_contra hW
    push Not at hW
    have h1 : a.selfLimitation * (p0 * Z (j - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs.le (mul_nonpos_of_nonneg_of_nonpos hp0.le hW)
    have h2 : coordinate a.attack 0 * (p1 * Z (j - 2)) < 0 :=
      mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hp1 hZ2)
    linarith
  · have he2 : Even (j - 2) := by
      have : j - 1 = (j - 2) + 1 := by omega
      rw [this, Nat.odd_add_one] at ho; exact Nat.not_odd_iff_even.mp ho
    have hno : ¬ Even (j - 1) := Nat.not_even_iff_odd.mpr ho
    rw [ite_eq_right hno] at hz0; rw [ite_eq_left he2] at hz1
    rw [hz0, hz1] at h0
    by_contra hW
    push Not at hW
    have h1 : a.selfLimitation * (p0 * Z (j - 2)) < 0 :=
      mul_neg_of_pos_of_neg hs (mul_neg_of_pos_of_neg hp0 hZ2)
    have h2 : coordinate a.attack 0 * (p1 * Z (j - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc.le (mul_nonpos_of_nonneg_of_nonpos hp1.le hW)
    linarith

theorem isUnit_det (ha : a.Positive) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    IsUnit (equilibriumMatrix a j).det := by
  have hinj : Function.Injective (equilibriumMatrix a j).mulVec := by
    intro x y hxy
    have h : equilibriumMatrix a j *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp (mulVec_eq_zero ha hj hjn h)
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)

/- The rows of the truncated equilibrium hold. -/
theorem row_equilibrium (ha : a.Positive) (Γ : Matrix (Fin n) (Fin n) ℝ) {j : ℕ} (hj : 1 ≤ j)
    (hjn : j ≤ n) {i : ℕ} (hi : i < j) :
    row a i (equilibrium a Γ j) = correctedGrowth a Γ i := by
  have hM : equilibriumMatrix a j *ᵥ ((equilibriumMatrix a j)⁻¹ *ᵥ
      (fun i : Fin j => correctedGrowth a Γ i.val)) =
        fun i : Fin j => correctedGrowth a Γ i.val := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det ha hj hjn), Matrix.one_mulVec]
  have := congrFun hM ⟨i, hi⟩
  rw [mulVec_eq_row] at this
  exact this

theorem equilibrium_of_le (Γ : Matrix (Fin n) (Fin n) ℝ) {j k : ℕ} (hk : j ≤ k) :
    equilibrium a Γ j k = 0 := coordinate_of_le _ hk

/- **Positivity of the truncated equilibrium.** If the invasion rate of the `j`-th species
is positive, every coordinate of the equilibrium of the first `j` species is positive. -/
theorem equilibrium_pos (ha : a.Positive) (Γ : Matrix (Fin n) (Fin n) ℝ) {j : ℕ} (hj : 1 ≤ j)
    (hjn : j ≤ n) (hI : 0 < invasion a Γ j) : ∀ k < j, 0 < equilibrium a Γ j k := by
  set X := equilibrium a Γ j with hXdef
  have hXj : X j = 0 := equilibrium_of_le Γ le_rfl
  have hrowX : ∀ i, i < j → row a i X = correctedGrowth a Γ i :=
    fun i hi => row_equilibrium ha Γ hj hjn hi
  have hcg : ∀ i, 1 ≤ i → correctedGrowth a Γ i = -predatorDeath a Γ i := fun i hi => by
    simp [correctedGrowth, show i ≠ 0 by omega]
  have htop : 0 < X (j - 1) := by
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · have hj1 : j = 1 := by omega
      subst hj1
      have h0 := hrowX 0 hj
      simp only [row, ↓reduceIte, zero_add] at h0
      rw [hXj, mul_zero, add_zero] at h0
      simp only [invasion, ↓reduceIte] at hI
      simp only [correctedGrowth, ↓reduceIte] at h0
      have hs := selfLimitation_pos ha
      change 0 < X 0
      rw [← h0] at hI
      exact pos_of_mul_pos_right hI hs.le
    · set Y := equilibrium a Γ (j - 1) with hYdef
      have hYj : Y (j - 1) = 0 := equilibrium_of_le Γ le_rfl
      have hYj' : Y j = 0 := equilibrium_of_le Γ (by omega)
      have hrowY : ∀ i, i < j - 1 → row a i Y = correctedGrowth a Γ i :=
        fun i hi => row_equilibrium ha Γ (j := j - 1) (by omega) (by omega) hi
      have hIdef : invasion a Γ j = -predatorDeath a Γ (j - 1) +
          coordinate a.efficiency (j - 1) * Y (j - 2) := by
        simp only [invasion, ite_eq_right (show j ≠ 1 by omega), hYdef]
      set D := X - Y with hD
      have hrowD : ∀ i < j - 1, row a i D = 0 := fun i hi => by
        rw [hD, row_sub, hrowX i (by omega), hrowY i hi, sub_self]
      have hDtop : row a (j - 1) D = invasion a Γ j := by
        rw [hD, row_sub, hrowX (j - 1) (by omega), hcg (j - 1) (by omega), hIdef]
        simp only [row, ite_eq_right (show j - 1 ≠ 0 by omega), show j - 1 + 1 = j by omega, hYj',
          show j - 1 - 1 = j - 2 by omega]
        ring
      have hDj : D j = 0 := by simp [hD, hXj, hYj']
      have hD2 : D (j - 2) < 0 := by
        simp only [row, ite_eq_right (show j - 1 ≠ 0 by omega), show j - 1 + 1 = j by omega, hDj,
          show j - 1 - 1 = j - 2 by omega, mul_zero, add_zero] at hDtop
        have he := efficiency_pos ha (i := j - 1) (by omega) (by omega)
        by_contra h
        push Not at h
        nlinarith
      have hpos := top_pos ha hj2 hjn D (fun i h1 h2 => by
          have := hrowD i (by omega)
          simp only [row, ite_eq_right (show i ≠ 0 by omega)] at this
          linarith)
        (by have := hrowD 0 (by omega); simpa [row] using this) hD2
      have : X (j - 1) = Y (j - 1) + D (j - 1) := by simp [hD]
      rw [this, hYj, zero_add]; exact hpos
  apply down_pos j X (fun i => coordinate a.efficiency i) (fun i => coordinate a.attack i)
    (fun i => predatorDeath a Γ i) (fun i h1 h2 => efficiency_pos ha h1 (by omega))
    (fun i _ _ => attack_nonneg ha i) (fun i _ h2 => predatorDeath_pos ha Γ (by omega))
    _ htop hXj
  intro i h1 h2
  have := hrowX i h2
  simp only [row, ite_eq_right (show i ≠ 0 by omega), hcg i h1] at this
  linarith

/- The difference of consecutive truncated equilibria: homogeneous rows below the top,
`D (j - 2) = -I_j / e_{j-1}` and `D (j - 1)` the top coordinate of the `j`-equilibrium. -/
theorem diff_props (ha : a.Positive) (Γ : Matrix (Fin n) (Fin n) ℝ) {j : ℕ} (hj2 : 2 ≤ j)
    (hjn : j ≤ n) :
    let D := equilibrium a Γ j - equilibrium a Γ (j - 1)
    (∀ i, 1 ≤ i → i + 2 ≤ j →
      coordinate a.efficiency i * D (i - 1) = coordinate a.attack i * D (i + 1)) ∧
    a.selfLimitation * D 0 + coordinate a.attack 0 * D 1 = 0 ∧
    coordinate a.efficiency (j - 1) * D (j - 2) = -invasion a Γ j ∧
    D (j - 1) = equilibrium a Γ j (j - 1) := by
  intro D
  have hcg : ∀ i, 1 ≤ i → correctedGrowth a Γ i = -predatorDeath a Γ i := fun i hi => by
    simp [correctedGrowth, show i ≠ 0 by omega]
  have hrowX : ∀ i, i < j → row a i (equilibrium a Γ j) = correctedGrowth a Γ i :=
    fun i hi => row_equilibrium ha Γ (by omega) hjn hi
  have hrowY : ∀ i, i < j - 1 → row a i (equilibrium a Γ (j - 1)) = correctedGrowth a Γ i :=
    fun i hi => row_equilibrium ha Γ (j := j - 1) (by omega) (by omega) hi
  have hYj : equilibrium a Γ (j - 1) (j - 1) = 0 := equilibrium_of_le Γ le_rfl
  have hYj' : equilibrium a Γ (j - 1) j = 0 := equilibrium_of_le Γ (by omega)
  have hXj : equilibrium a Γ j j = 0 := equilibrium_of_le Γ le_rfl
  have hrowD : ∀ i < j - 1, row a i D = 0 := fun i hi => by
    change row a i (equilibrium a Γ j - equilibrium a Γ (j - 1)) = 0
    rw [row_sub, hrowX i (by omega), hrowY i hi, sub_self]
  have hIdef : invasion a Γ j = -predatorDeath a Γ (j - 1) +
      coordinate a.efficiency (j - 1) * equilibrium a Γ (j - 1) (j - 2) := by
    simp only [invasion, ite_eq_right (show j ≠ 1 by omega)]
  refine ⟨fun i h1 h2 => ?_, ?_, ?_, ?_⟩
  · have := hrowD i (by omega)
    simp only [row, ite_eq_right (show i ≠ 0 by omega)] at this
    linarith
  · have := hrowD 0 (by omega); simpa [row] using this
  · have htop : row a (j - 1) D = invasion a Γ j := by
      change row a (j - 1) (equilibrium a Γ j - equilibrium a Γ (j - 1)) = _
      rw [row_sub, hrowX (j - 1) (by omega), hcg (j - 1) (by omega), hIdef]
      simp only [row, ite_eq_right (show j - 1 ≠ 0 by omega), show j - 1 + 1 = j by omega, hYj',
        show j - 1 - 1 = j - 2 by omega]
      ring
    have hDj : D j = 0 := by
      change (equilibrium a Γ j - equilibrium a Γ (j - 1)) j = 0
      simp [hXj, hYj']
    simp only [row, ite_eq_right (show j - 1 ≠ 0 by omega), show j - 1 + 1 = j by omega, hDj,
      show j - 1 - 1 = j - 2 by omega, mul_zero, add_zero] at htop
    linarith
  · change (equilibrium a Γ j - equilibrium a Γ (j - 1)) (j - 1) = _
    simp [hYj]

/- The top coordinate of the `j`-equilibrium is positive only if the invasion rate is. -/
theorem invasion_pos_of_equilibrium_pos (ha : a.Positive) (Γ : Matrix (Fin n) (Fin n) ℝ)
    {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) (h : 0 < equilibrium a Γ j (j - 1)) :
    0 < invasion a Γ j := by
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · have hj1 : j = 1 := by omega
    subst hj1
    have h0 := row_equilibrium ha Γ hj hjn (i := 0) (by omega)
    simp only [row, ↓reduceIte, zero_add, equilibrium_of_le Γ (show 1 ≤ 1 from le_rfl), mul_zero,
      add_zero, correctedGrowth] at h0
    simp only [invasion, ↓reduceIte]
    rw [← h0]
    exact mul_pos (selfLimitation_pos ha) h
  · obtain ⟨hrow, h0, htop, hlast⟩ := diff_props ha Γ hj2 hjn
    set D := equilibrium a Γ j - equilibrium a Γ (j - 1)
    by_contra hI
    push Not at hI
    have he := efficiency_pos ha (i := j - 1) (by omega) (by omega)
    rcases hI.lt_or_eq with hlt | heq
    · -- `D (j - 2) > 0`, so `-D` has a negative entry there and `D (j - 1) < 0`
      have hD2 : 0 < D (j - 2) := by
        by_contra hc; push Not at hc; nlinarith
      have := top_pos ha hj2 hjn (-D) (fun i h1 h2 => by
          simp only [Pi.neg_apply]; rw [mul_neg, mul_neg, hrow i h1 h2])
        (by simp only [Pi.neg_apply]; linarith) (by simp only [Pi.neg_apply]; linarith)
      simp only [Pi.neg_apply] at this
      linarith
    · -- `D (j - 2) = 0`, so `D` solves the homogeneous system and vanishes
      have hD2 : D (j - 2) = 0 := by
        rw [heq, neg_zero] at htop
        exact (mul_eq_zero.mp htop).resolve_left he.ne'
      have hpar := parity j D (fun i => coordinate a.efficiency i) (fun i => coordinate a.attack i)
        (fun i h1 h2 => efficiency_pos ha h1 (by omega)) (fun i h1 h2 => attack_pos ha (by omega))
        hrow
      obtain ⟨p0, hp0, hz0⟩ := hpar (j - 1) (by omega)
      obtain ⟨p1, hp1, hz1⟩ := hpar (j - 2) (by omega)
      rw [show j - 1 - (j - 1) = 0 by omega] at hz0
      rw [show j - 1 - (j - 2) = 1 by omega] at hz1
      have hs := selfLimitation_pos ha
      have hc := attack_pos ha (i := 0) (by omega)
      have hW : D (j - 1) = 0 := by
        rcases Nat.even_or_odd (j - 1) with hev | ho
        · have hno : ¬ Even (j - 2) := by
            rw [Nat.not_even_iff_odd]
            have : j - 1 = (j - 2) + 1 := by omega
            rw [this, Nat.even_add_one] at hev; exact Nat.not_even_iff_odd.mp hev
          rw [ite_eq_left hev] at hz0; rw [ite_eq_right hno, hD2, mul_zero] at hz1
          rw [hz0, hz1, mul_zero, add_zero] at h0
          rcases mul_eq_zero.mp h0 with h' | h'
          · exact absurd h' hs.ne'
          · exact (mul_eq_zero.mp h').resolve_left hp0.ne'
        · have he2 : Even (j - 2) := by
            have : j - 1 = (j - 2) + 1 := by omega
            rw [this, Nat.odd_add_one] at ho; exact Nat.not_odd_iff_even.mp ho
          have hno : ¬ Even (j - 1) := Nat.not_even_iff_odd.mpr ho
          rw [ite_eq_right hno, hD2, mul_zero] at hz0; rw [ite_eq_left he2] at hz1
          rw [hz0, mul_zero, zero_add, hz1] at h0
          rcases mul_eq_zero.mp h0 with h' | h'
          · exact absurd h' hc.ne'
          · exact (mul_eq_zero.mp h').resolve_left hp1.ne'
      rw [hlast] at hW
      linarith

/- **Monotonicity of invasion rates.** A positive invasion rate of the `j`-th species forces a
positive invasion rate of the `(j - 1)`-th. -/
theorem invasion_pos_pred (ha : a.Positive) (Γ : Matrix (Fin n) (Fin n) ℝ) {j : ℕ}
    (hj2 : 2 ≤ j) (hjn : j ≤ n) (hI : 0 < invasion a Γ j) : 0 < invasion a Γ (j - 1) := by
  apply invasion_pos_of_equilibrium_pos ha Γ (by omega) (by omega)
  obtain ⟨-, -, htop, -⟩ := diff_props ha Γ hj2 hjn
  have hX := equilibrium_pos ha Γ (by omega) hjn hI (j - 2) (by omega)
  have he := efficiency_pos ha (i := j - 1) (by omega) (by omega)
  have hD2 : (equilibrium a Γ j - equilibrium a Γ (j - 1)) (j - 2) < 0 := by
    by_contra hc; push Not at hc; nlinarith
  rw [show j - 1 - 1 = j - 2 by omega]
  simp only [Pi.sub_apply] at hD2
  linarith

/- All lower invasion rates are positive. -/
theorem invasion_pos_of_le (ha : a.Positive) (Γ : Matrix (Fin n) (Fin n) ℝ) {j : ℕ}
    (hjn : j ≤ n) (hI : 0 < invasion a Γ j) : ∀ i, 1 ≤ i → i ≤ j → 0 < invasion a Γ i := by
  intro i hi1 hij
  suffices h : ∀ d i, i + d = j → 1 ≤ i → 0 < invasion a Γ i from h (j - i) i (by omega) hi1
  intro d
  induction d with
  | zero => intro i hi _; simpa [← hi] using hI
  | succ d ih =>
    intro i hi h1
    have h := ih (i + 1) (by omega) (by omega)
    have := invasion_pos_pred ha Γ (j := i + 1) (by omega) (by omega) h
    simpa using this

/- A vector solving the rows of the first `j` species and vanishing above them is the
truncated equilibrium. -/
theorem eq_equilibrium_of_rows (ha : a.Positive) (Γ : Matrix (Fin n) (Fin n) ℝ) {j : ℕ}
    (hj : 1 ≤ j) (hjn : j ≤ n) (m : ℕ → ℝ) (hm0 : ∀ k, j ≤ k → m k = 0)
    (hrow : ∀ k, k < j → row a k m = correctedGrowth a Γ k) :
    ∀ k, m k = equilibrium a Γ j k := by
  set z : Fin j → ℝ := fun i => m i.val - equilibrium a Γ j i.val
  have hz : coordinate z = m - equilibrium a Γ j := by
    funext k
    by_cases hk : k < j
    · simp [coordinate_of_lt z hk, z]
    · rw [coordinate_of_le z (by omega)]
      simp [hm0 k (by omega), equilibrium_of_le Γ (show j ≤ k by omega)]
  have hMz : equilibriumMatrix a j *ᵥ z = 0 := by
    funext i
    rw [mulVec_eq_row, hz, row_sub, hrow i.val i.isLt, row_equilibrium ha Γ hj hjn i.isLt,
      sub_self]
    rfl
  have h0 := mulVec_eq_zero ha hj hjn hMz
  intro k
  by_cases hk : k < j
  · have := congrFun h0 ⟨k, hk⟩
    simp only [z, Pi.zero_apply] at this
    linarith
  · rw [hm0 k (by omega), equilibrium_of_le Γ (show j ≤ k by omega)]

end Positive

/- `logDrift` is the corrected growth rate minus the row of the equilibrium matrix. -/
theorem logDrift_eq_sub_row (Γ : Matrix (Fin n) (Fin n) ℝ) (y : State n) (k : Fin n) :
    logDrift a Γ y k = correctedGrowth a Γ k.val - row a k.val (coordinate y) := by
  simp only [logDrift, row]
  rw [coordinate_of_lt a.attack k.isLt, coordinate_of_lt a.efficiency k.isLt]
  split_ifs with h
  · rw [coordinate_of_lt y (show 0 < n by omega)]
    have hk : (⟨0, by omega⟩ : Fin n) = k := Fin.ext h.symm
    have hk' : (⟨k.val, k.isLt⟩ : Fin n) = k := rfl
    rw [hk, hk']
    ring
  · ring

end Domains.Biology.Ecology.StochasticFoodChain.FoodChainEq
end
