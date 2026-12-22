/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.ClosestIncoherentState

noncomputable section
open PhyslibExt.QuantumInfo.ClosestIncoherentState Finset
namespace PhyslibExtTest.QuantumInfo.ClosestIncoherentState

private abbrev I (n : ℕ) := Fin (n + 1)
private lemma pre {n} (x : I n → ℝ) (i : I n) :
    (∑ j ∈ Finset.Iic i, x j) = ∑ j, if j ≤ i then x j else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext j; simp
private lemma post {n} (x : I n → ℝ) (i : I n) :
    (∑ j ∈ (Finset.Iic i)ᶜ, x j ^ 2) = ∑ j, if i < j then x j ^ 2 else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext j; simp
/-- Substitute a verified active index and prefix statistics into the full uniqueness theorem. -/
private lemma sample {n} (ψ : Ket (I n)) (e : Equiv.Perm (I n)) (x : I n → ℝ)
    (hx : (fun j ↦ ‖ψ.vec (e j)‖) = x) (ord : Antitone x) (k : I n) (q s m : ℝ)
    (maxi : IsGreatest {i | threshold x i < x i} k) (cut : threshold x k = q)
    (ss : ∑ j ∈ Finset.Iic k, x j = s) (mm : ∑ j ∈ (Finset.Iic k)ᶜ, x j ^ 2 = m) :
    ∃ D : ProbDistribution (I n), (∀ j,
      (D (e j) : ℝ) = max (x j - q) 0 / (s - (k.val + 1 : ℝ) * q)) ∧
      diagonalError ψ D = 2 * (q * s + m) ∧ ∀ d, diagonalError ψ d = 2 * (q * s + m) ↔ d = D := by
  have ho : Antitone (fun j ↦ ‖ψ.vec (e j)‖) := hx ▸ ord
  have h := closest_diagonal ψ e ho
  dsimp only at h
  rw [hx] at h
  have ex (j) : ‖ψ.vec (e j)‖ = x j := congrFun hx j
  simp only [ex] at h
  obtain ⟨i, g, D, w, hit, all⟩ := h; have same := g.unique maxi; subst i
  rw [cut, ss] at w; rw [cut, ss, mm] at hit all; exact ⟨D, w, hit, fun d ↦ (all d).2⟩
private def equalKet : Ket (Fin 2) := ⟨![⟨1 / 2, 1 / 2⟩, ⟨1 / 2, -1 / 2⟩],
  by norm_num [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]⟩

-- Equal-magnitude qubit with different phases : the unique solution is the uniform density.
example : diagonalError equalKet ProbDistribution.uniform = 1 ∧
    ∀ d, diagonalError equalKet d = 1 ↔ d = ProbDistribution.uniform := by
  let a := Real.sqrt 2 / 2; let x : I 1 → ℝ := fun _ ↦ a
  have ap : 0 < a := by dsimp [a]; positivity
  have sq : a ^ 2 = 1 / 2 := by dsimp [a]; norm_num [div_pow, Real.sq_sqrt]
  have hx : (fun j ↦ ‖equalKet.vec ((Equiv.refl _) j)‖) = x := by
    funext j
    apply (sq_eq_sq₀ (norm_nonneg _) ap.le).mp
    rw [Complex.sq_norm]
    fin_cases j <;> simp [equalKet, sq, Complex.normSq_apply] <;> norm_num
  have ss : ∑ j ∈ Finset.Iic (1 : I 1), x j = 2 * a := by rw [pre, Fin.sum_univ_two]; simp [x]; ring
  have mm : ∑ j ∈ (Finset.Iic (1 : I 1))ᶜ, x j ^ 2 = 0 := by rw [post, Fin.sum_univ_two]; norm_num
  have cut : threshold x 1 = a / 2 := by
    rw [threshold, ss, mm]
    norm_num [mul_pow, sq]
    field_simp
    nlinarith
  have maxi : IsGreatest {i | threshold x i < x i} 1
    := ⟨by change threshold x 1 < a; rw [cut]; linarith, fun j _ ↦ by fin_cases j <;> decide⟩
  obtain ⟨D, w, hit, all⟩ := sample equalKet (Equiv.refl _) x hx
    (fun _ _ _ ↦ le_rfl) 1 _ _ _ maxi cut ss mm
  have de : D = ProbDistribution.uniform := by
    apply ProbDistribution.ext
    intro j
    apply Subtype.ext
    specialize w j
    change (D j : ℝ) = _ at w
    rw [w]
    simp only [ProbDistribution.uniform_def, card_univ, Fintype.card_fin, Fin.val_one, Nat.cast_one]
    change max (a - a / 2) 0 / (2 * a - (1 + 1) * (a / 2)) = 1 / 2
    rw [max_eq_left (by linarith)]
    field_simp
    nlinarith
  have val : 2 * (a / 2 * (2 * a) + 0) = 1 := by nlinarith
  rw [val, de] at hit all; exact ⟨hit, all⟩

/-- An unequal complex ket, with zero tail and a nontrivial sorting permutation. -/
private def phased : Ket (Fin 3) := ⟨![⟨3 / 5, 0⟩, ⟨0, 4 / 5⟩, 0],
  by norm_num [Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]⟩
example : ∃ D : ProbDistribution (I 2), (D 0 : ℝ) = 9 / 25 ∧ (D 1 : ℝ) = 16 / 25 ∧ (D 2 : ℝ) = 0 ∧
    diagonalError phased D = 24 / 25 ∧ ∀ d, diagonalError phased d = 24 / 25 ↔ d = D := by
  let e := Equiv.swap (0 : I 2) 1; let x : I 2 → ℝ := ![4 / 5, 3 / 5, 0]
  have hx : (fun j ↦ ‖phased.vec (e j)‖) = x := by
    funext j
    fin_cases j <;> apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num [x])).mp <;> norm_num [phased,
      e, Equiv.swap_apply_def, x, Complex.sq_norm, Complex.normSq_apply]
  have ord : Antitone x := by intro a b h; fin_cases a <;> fin_cases b <;> norm_num [x] at *
  have ss : ∑ j ∈ Finset.Iic (1 : I 2), x j = 7 / 5 := by rw [pre, Fin.sum_univ_three]; norm_num [x]
  have mm : ∑ j ∈ (Finset.Iic (1 : I 2))ᶜ, x j ^ 2 = 0 := by
    rw [post, Fin.sum_univ_three]
    norm_num [x]
  have cut : threshold x 1 = 12 / 35 := by
    rw [threshold, ss, mm]
    norm_num [Real.sqrt_sq_eq_abs]
    rw [show Real.sqrt 576 = 24 from (Real.sqrt_eq_iff_mul_self_eq (by norm_num)
      (by norm_num)).mpr (by norm_num),
      show Real.sqrt 625 = 25 from (Real.sqrt_eq_iff_mul_self_eq (by norm_num)
      (by norm_num)).mpr (by norm_num)]
    norm_num
  have endcut : 0 ≤ threshold x 2 := by
    rw [threshold, pre, post, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [x]
    positivity
  have maxi : IsGreatest {i | threshold x i < x i} 1 := by
    refine ⟨?_, ?_⟩; · change threshold x 1 < x 1; rw [cut]; norm_num [x]
    · intro j hj; fin_cases j <;> first | decide | exact False.elim (endcut.not_gt hj)
  obtain ⟨D, w, hit, all⟩ := sample phased e x hx ord 1 _ _ _ maxi cut ss mm
  have a := w 0
  have b := w 1
  have c := w 2
  norm_num [e, x, Equiv.swap_apply_def] at a b c hit all
  exact ⟨D, b, a, by rw [c]; rfl, hit, all⟩

/-- Three nonzero amplitudes, the largest two tied. -/
private def tied : Ket (Fin 3) := ⟨![⟨2 / 3, 0⟩, ⟨2 / 3, 0⟩, ⟨1 / 3, 0⟩],
  by norm_num [Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]⟩
-- The third basis level is occupied by the input but absent from its unique optimum.
example : ∃ D : ProbDistribution (Fin 3), (D 0 : ℝ) = 1 / 2 ∧ (D 1 : ℝ) = 1 / 2 ∧ D 2 = 0 ∧
    diagonalError tied D = (3 + Real.sqrt 17) / 6 ∧ ∀ d,
      diagonalError tied d = (3 + Real.sqrt 17) / 6 ↔ d = D := by
  let x : I 2 → ℝ := ![2 / 3, 2 / 3, 1 / 3]; let q := (5 + 3 * Real.sqrt 17) / 48
  have sr : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have sq0 := Real.sqrt_nonneg 17
  have low : 1 / 3 < q := by dsimp [q]; nlinarith
  have high : q < 2 / 3 := by dsimp [q]; nlinarith
  have hx : (fun j ↦ ‖tied.vec ((Equiv.refl _) j)‖) = x := by
    funext j
    fin_cases j <;> apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num [x])).mp <;> norm_num [tied, x,
      Complex.sq_norm, Complex.normSq_apply]
  have ord : Antitone x := by intro a b h; fin_cases a <;> fin_cases b <;> norm_num [x] at *
  have ss : ∑ j ∈ Finset.Iic (1 : I 2), x j = 4 / 3 := by rw [pre, Fin.sum_univ_three]; norm_num [x]
  have mm : ∑ j ∈ (Finset.Iic (1 : I 2))ᶜ, x j ^ 2 = 1 / 9 := by
    rw [post, Fin.sum_univ_three]
    norm_num [x]
  have cut : threshold x 1 = q := by
    rw [threshold, ss, mm]
    norm_num [q]
    rw [show Real.sqrt 9 = 3 from (Real.sqrt_eq_iff_mul_self_eq (by norm_num)
      (by norm_num)).mpr (by norm_num)]
    ring
  have endcut : x 2 ≤ threshold x 2 := by
    rw [threshold, pre, post, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [x]
    rw [show Real.sqrt 256 = 16 from (Real.sqrt_eq_iff_mul_self_eq (by norm_num)
      (by norm_num)).mpr (by norm_num),
      show Real.sqrt 81 = 9 from (Real.sqrt_eq_iff_mul_self_eq (by norm_num)
      (by norm_num)).mpr (by norm_num)]
    norm_num
  have maxi : IsGreatest {i | threshold x i < x i} 1 := by
    refine ⟨?_, ?_⟩; · change threshold x 1 < 2 / 3; rw [cut]; exact high
    · intro j hj; fin_cases j <;> first | decide | exact False.elim (endcut.not_gt hj)
  obtain ⟨D, w, hit, all⟩ := sample tied (Equiv.refl _) x hx ord 1 _ _ _ maxi cut ss mm
  have hw : max (2 / 3 - q) 0 / (4 / 3 - 2 * q) = 1 / 2 := by
    rw [max_eq_left (sub_nonneg.mpr high.le)]
    apply (div_eq_iff (by linarith : (4 : ℝ) / 3 - 2 * q ≠ 0)).mpr
    ring
  have a := w 0; have b := w 1; have c := w 2
  norm_num [x, hw] at a b c
  rw [max_eq_right (sub_nonpos.mpr low.le), zero_div] at c
  have val : 2 * (q * (4 / 3) + 1 / 9) = (3 + Real.sqrt 17) / 6 := by dsimp [q]; ring
  rw [val] at all hit; exact ⟨D, a, b, Subtype.ext c, hit, all⟩

-- A basis qutrit has no coherence : the vanishing-threshold branch returns the state itself.
private def basisKet : Ket (Fin 3) := ⟨![1, 0, 0], by norm_num [Fin.sum_univ_three]⟩
example : diagonalError basisKet (ProbDistribution.constant 0) = 0 := by
  rw [diagonalError, Matrix.traceNorm_zero_iff, sub_eq_zero]; ext i j
  change basisKet.vec i * star (basisKet.vec j) = Matrix.diagonal
    (fun l ↦ ((ProbDistribution.constant (0 : Fin 3) l : ℝ) : ℂ)) i j
  fin_cases i <;> fin_cases j <;> norm_num [basisKet, ProbDistribution.constant_eq,
    Matrix.diagonal_apply]

-- The default sorting permutation works without any assumption on the phases or ordering.
example (ψ : Ket (Fin 3)) : ∃ D : ProbDistribution (Fin 3),
    ∀ d, diagonalError ψ D ≤ diagonalError ψ d := by
  obtain ⟨_, _, D, _, hit, all⟩ := closest_diagonal ψ
  exact ⟨D, fun d ↦ hit.trans_le (all d).1⟩

end PhyslibExtTest.QuantumInfo.ClosestIncoherentState
