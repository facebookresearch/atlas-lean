/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.RobustIsothermalTheorem
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universality of Moran fixation on random graphs

For random weighted directed graphs whose edge weights are independent draws from a fixed law `μ`
on `[0, ∞)` with `μ((0, ∞)) > 0` and a stretched-exponential tail, there are constants
`C, ξ, ν > 0` independent of the number `n ≥ 1` of vertices such that, with probability greater
than `1 - exp(-ν (log n)^{1 + ξ})`, the fixation probability of a single mutant of fitness `r`,
placed at a uniformly random vertex, in the Moran process is within `C (log n)^{C + C ξ} / √n` of
the well-mixed value `ρ_n(r) = (1 - r⁻¹) / (1 - r⁻ⁿ)`, with `ρ_n(1) = 1 / n`, for every `r > 0`
(Adlam and Nowak).

## Main definitions

* `normalizedWeights`: the row-normalized weights of the generalized Erdős–Rényi graphs.

## Main results

* `universality_normalized`: the theorem for row-normalized weights (Definition 2.4 of the
  source).
* `universality_unnormalized`: the theorem for unnormalized weights and edge sampling
  (Definition 4.1 of the source).

## Implementation notes

The weights of a graph with `n` vertices are the coordinates of the product measure on
`Fin n × Fin n → ℝ`; the diagonal ones are drawn too, and row normalization does not use them.
On a good event the robust isothermal theorem applies with `ε` of order
`(log n)^{2 C₀ + 1} / √n`: every weight is at most `L = (log n)^{2 C₀}`; Hoeffding's inequality,
applied to the weights clipped to `[0, L]`, puts every row and column sum within `Δ = L log n √n`
of its mean; and, with a union bound over the sizes of the sets, it puts the number of edges of
weight at least `c₀` from `Sᶜ` to `S` above half its mean for every `S`. With row and column sums
nearly equal, `w_O(S) - w_I(S)` is small compared with `min(|S|, n - |S|)` times the typical
weight, while `w_I(S)` is of order `|S| (n - |S|)` times it. For the finitely many `n` below the
point where these estimates take over, the event that every weight off the diagonal lies in a
short interval `[a, a (1 + η)]` has positive probability and gives cut ratios within `3η` of `1`;
`ν` is chosen small enough for these `n`.

## References

* B. Adlam and M. A. Nowak, "Universality of fixation probabilities in randomly structured
  populations", Sci. Rep. 4 (2014) 6692.
-/

@[expose] public section

open Finset

namespace Domains.Biology.Ecology.MoranRandomGraphs

open Domains.Biology.Ecology.RobustIsothermalTheorem
open WantedExt.Biology.Ecology.IsothermalTheoremWanted (IsFixationFunction)
open MathlibExt.Biology.PopulationGenetics.Moran (moranFixation)

variable {n : ℕ}

/-- **Row-normalized random weights.** For raw weights `x : Fin n × Fin n → ℝ`, the matrix with
`w_ij = x_ij / ∑_{k ≠ i} x_ik` for `i ≠ j` and `w_ii = 0`, except that a row with
`∑_{k ≠ i} x_ik = 0` has `w_ii = 1` and `w_ij = 0` for `j ≠ i`; the diagonal raw weights `x_ii`
are not used, and `x / 0` is read as `0`. Its rows sum to `1`, and its entries are nonnegative when
the raw weights are.

Source: B. Adlam and M. A. Nowak, "Universality of fixation probabilities in randomly structured
populations", Sci. Rep. 4 (2014) 6692, Supplementary Information, eqs. (2.11)–(2.12) (the version
read: the Supplementary Information file of the published article). -/
noncomputable def normalizedWeights (x : Fin n × Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then (if ∑ k ∈ univ.erase i, x (i, k) = 0 then 1 else 0)
    else x (i, j) / ∑ k ∈ univ.erase i, x (i, k)

/-! ### Nearly constant weights -/

section Constant

variable {W : Matrix (Fin n) (Fin n) ℝ}

-- Weights between `b` and `b κ` off the diagonal give cut ratios between `1 / κ` and `κ`.
private theorem abs_ratio_sub_one_le_of_bounds {b κ : ℝ} (hb : 0 < b) (hκ : 1 ≤ κ)
    (hW : ∀ i j, i ≠ j → b ≤ W i j ∧ W i j ≤ b * κ) {S : Finset (Fin n)} (hS0 : S ≠ ∅)
    (hSU : S ≠ univ) : |outWeight W S / inWeight W S - 1| ≤ κ - 1 := by
  set m : ℝ := #S * #Sᶜ with hm
  have hk : 0 < #S := card_pos.mpr (nonempty_iff_ne_empty.mpr hS0)
  have hkc : 0 < #Sᶜ := card_pos.mpr (nonempty_iff_ne_empty.mpr
    (fun h => hSU (by simpa using congrArg compl h)))
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast Nat.mul_pos hk hkc
  have hlo : ∀ (A B : Finset (Fin n)), Disjoint A B →
      b * (#A * #B) ≤ ∑ i ∈ A, ∑ j ∈ B, W i j := fun A B hAB => by
    calc b * (#A * #B) = ∑ _i ∈ A, ∑ _j ∈ B, b := by
          simp [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ A, ∑ j ∈ B, W i j := sum_le_sum fun i hi => sum_le_sum fun j hj =>
          (hW i j (fun h => disjoint_left.mp hAB hi (h ▸ hj))).1
  have hhi : ∀ (A B : Finset (Fin n)), Disjoint A B →
      ∑ i ∈ A, ∑ j ∈ B, W i j ≤ b * κ * (#A * #B) := fun A B hAB => by
    calc ∑ i ∈ A, ∑ j ∈ B, W i j ≤ ∑ _i ∈ A, ∑ _j ∈ B, b * κ :=
          sum_le_sum fun i hi => sum_le_sum fun j hj =>
            (hW i j (fun h => disjoint_left.mp hAB hi (h ▸ hj))).2
      _ = b * κ * (#A * #B) := by simp [sum_const, nsmul_eq_mul]; ring
  have hO1 : b * m ≤ outWeight W S := by
    have := hlo S Sᶜ disjoint_compl_right; rw [hm]; simpa [outWeight] using this
  have hO2 : outWeight W S ≤ b * κ * m := by
    have := hhi S Sᶜ disjoint_compl_right; rw [hm]; simpa [outWeight] using this
  have hI1 : b * m ≤ inWeight W S := by
    have := hlo Sᶜ S disjoint_compl_left; rw [hm, mul_comm (#S : ℝ)]; simpa [inWeight] using this
  have hI2 : inWeight W S ≤ b * κ * m := by
    have := hhi Sᶜ S disjoint_compl_left; rw [hm, mul_comm (#S : ℝ)]; simpa [inWeight] using this
  have hIpos : 0 < inWeight W S := lt_of_lt_of_le (mul_pos hb hm0) hI1
  have hbm : 0 < b * m := mul_pos hb hm0
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hIpos]
    rcases le_or_gt κ 2 with h2 | h2
    · have h1 : (2 - κ) * inWeight W S ≤ (2 - κ) * (b * κ * m) :=
        mul_le_mul_of_nonneg_left hI2 (by linarith)
      have h3 : (2 - κ) * (b * κ * m) ≤ b * m := by
        have : (2 - κ) * κ ≤ 1 := by nlinarith [sq_nonneg (κ - 1)]
        nlinarith
      linarith
    · have : (2 - κ) * inWeight W S ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hIpos.le
      linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hIpos]
    have : κ * (b * m) ≤ κ * inWeight W S := mul_le_mul_of_nonneg_left hI1 (by linarith)
    linarith

end Constant

/-! ### Balanced row and column sums -/

section Balanced

variable {W : Matrix (Fin n) (Fin n) ℝ}

-- `w_O(S) - w_I(S)` is the sum over `i ∈ S` of the row sum minus the column sum.
private theorem outWeight_sub_inWeight (S : Finset (Fin n)) :
    outWeight W S - inWeight W S = ∑ i ∈ S, (∑ j, W i j - ∑ j, W j i) := by
  have h1 : outWeight W S = ∑ i ∈ S, (∑ j, W i j - ∑ j ∈ S, W i j) := by
    unfold outWeight
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_sum_compl S (fun j => W i j)]
    ring
  have h2 : inWeight W S = ∑ j ∈ S, (∑ i, W i j - ∑ i ∈ S, W i j) := by
    unfold inWeight
    rw [Finset.sum_comm (s := Sᶜ) (t := S) (f := fun i j => W i j)]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_sum_compl S (fun i => W i j)]
    ring
  rw [h1, h2, ← sum_sub_distrib]
  simp only [sum_sub_distrib]
  rw [Finset.sum_comm (s := S) (t := S) (f := fun i j => W j i)]
  ring

-- The same over the complement, with the opposite sign.
private theorem outWeight_sub_inWeight_compl (S : Finset (Fin n)) :
    outWeight W S - inWeight W S = -∑ i ∈ Sᶜ, (∑ j, W i j - ∑ j, W j i) := by
  have h := outWeight_sub_inWeight (W := W) Sᶜ
  have e1 : outWeight W Sᶜ = inWeight W S := by rw [outWeight_eq_inWeight_compl, compl_compl]
  have e2 : inWeight W Sᶜ = outWeight W S := (outWeight_eq_inWeight_compl W S).symm
  rw [e1, e2] at h
  linarith

-- `min(k, n - k) n ≤ 2 k (n - k)`, in the form used below.
private theorem mul_add_le_of_le_both {d K K' a : ℝ} (hK : 0 ≤ K) (hK' : 0 ≤ K')
    (h1 : |d| ≤ K * a) (h2 : |d| ≤ K' * a) : |d| * (K + K') ≤ 2 * K * K' * a := by
  rcases le_total K K' with h | h
  · have : |d| * (K + K') ≤ |d| * (2 * K') :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg d)
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * K')]
  · have : |d| * (K + K') ≤ |d| * (2 * K) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg d)
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * K)]

-- Raw weights with row and column sums within `Δ` of a common value, and cuts of weight at least
-- `γ |S| (n - |S|)`, have cut ratios within `4 Δ / (γ n)` of `1`.
private theorem abs_ratio_sub_one_le_raw {x : Fin n × Fin n → ℝ} {M Δ γ : ℝ} (hγ : 0 < γ)
    (hrow : ∀ i, |∑ k, x (i, k) - M| ≤ Δ) (hcol : ∀ j, |∑ k, x (k, j) - M| ≤ Δ)
    (hcut : ∀ S : Finset (Fin n), S ≠ ∅ → S ≠ univ →
      γ * (#S * #Sᶜ) ≤ ∑ i ∈ Sᶜ, ∑ j ∈ S, x (i, j))
    {S : Finset (Fin n)} (hS0 : S ≠ ∅) (hSU : S ≠ univ) :
    |outWeight (Matrix.of fun i j => x (i, j)) S / inWeight (Matrix.of fun i j => x (i, j)) S - 1|
      ≤ 4 * Δ / (γ * n) := by
  set W : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => x (i, j) with hWdef
  have hk : 0 < #S := card_pos.mpr (nonempty_iff_ne_empty.mpr hS0)
  have hkc : 0 < #Sᶜ := card_pos.mpr (nonempty_iff_ne_empty.mpr
    (fun h => hSU (by simpa using congrArg compl h)))
  set K : ℝ := ((#S : ℕ) : ℝ) with hK
  set K' : ℝ := ((#Sᶜ : ℕ) : ℝ) with hK'
  have hKpos : 0 < K := by rw [hK]; exact_mod_cast hk
  have hK'pos : 0 < K' := by rw [hK']; exact_mod_cast hkc
  have hn : (n : ℝ) = K + K' := by
    rw [hK, hK', ← Nat.cast_add, card_add_card_compl, Fintype.card_fin]
  have hdiff : ∀ i, |∑ j, W i j - ∑ j, W j i| ≤ 2 * Δ := fun i => by
    have h1 := hrow i
    have h2 := hcol i
    simp only [hWdef, Matrix.of_apply]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hA : |outWeight W S - inWeight W S| ≤ K * (2 * Δ) := by
    rw [outWeight_sub_inWeight]
    calc |∑ i ∈ S, (∑ j, W i j - ∑ j, W j i)| ≤ ∑ i ∈ S, |∑ j, W i j - ∑ j, W j i| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, 2 * Δ := sum_le_sum fun i _ => hdiff i
      _ = K * (2 * Δ) := by rw [sum_const, nsmul_eq_mul]
  have hB : |outWeight W S - inWeight W S| ≤ K' * (2 * Δ) := by
    rw [outWeight_sub_inWeight_compl, abs_neg]
    calc |∑ i ∈ Sᶜ, (∑ j, W i j - ∑ j, W j i)| ≤ ∑ i ∈ Sᶜ, |∑ j, W i j - ∑ j, W j i| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Sᶜ, 2 * Δ := sum_le_sum fun i _ => hdiff i
      _ = K' * (2 * Δ) := by rw [sum_const, nsmul_eq_mul]
  have hI : γ * (K * K') ≤ inWeight W S := by
    have := hcut S hS0 hSU
    simpa [inWeight, hWdef, hK, hK'] using this
  have hIpos : 0 < inWeight W S := lt_of_lt_of_le (by positivity) hI
  have hmain := mul_add_le_of_le_both hKpos.le hK'pos.le hA hB
  obtain ⟨i₀, -⟩ := nonempty_iff_ne_empty.mpr hS0
  have hΔ0 : 0 ≤ Δ := le_trans (abs_nonneg _) (hrow i₀)
  rw [div_sub_one hIpos.ne', abs_div, abs_of_pos hIpos, div_le_div_iff₀ hIpos (by
    rw [hn]; positivity), hn]
  have h1 := mul_le_mul_of_nonneg_left hmain hγ.le
  have h2 := mul_le_mul_of_nonneg_left hI (by linarith : (0 : ℝ) ≤ 4 * Δ)
  nlinarith

-- Row-normalized weights from raw weights with row and column sums within `Δ ≤ M / 2` of `M`,
-- and cuts of raw weight at least `γ |S| (n - |S|)`, have cut ratios within `12 Δ / (γ n)` of `1`.
private theorem abs_ratio_sub_one_le_normalized {x : Fin n × Fin n → ℝ} (hx : ∀ c, 0 ≤ x c)
    {M Δ γ : ℝ} (hM : 0 < M) (hΔ0 : 0 ≤ Δ) (hΔM : Δ ≤ M / 2) (hγ : 0 < γ)
    (hrow : ∀ i, |∑ k ∈ univ.erase i, x (i, k) - M| ≤ Δ)
    (hcol : ∀ j, |∑ k ∈ univ.erase j, x (k, j) - M| ≤ Δ)
    (hcut : ∀ S : Finset (Fin n), S ≠ ∅ → S ≠ univ →
      γ * (#S * #Sᶜ) ≤ ∑ i ∈ Sᶜ, ∑ j ∈ S, x (i, j))
    {S : Finset (Fin n)} (hS0 : S ≠ ∅) (hSU : S ≠ univ) :
    |outWeight (normalizedWeights x) S / inWeight (normalizedWeights x) S - 1| ≤
      12 * Δ / (γ * n) := by
  set W := normalizedWeights x with hWdef
  have hRlo : ∀ i, M - Δ ≤ ∑ k ∈ univ.erase i, x (i, k) := fun i => by
    have := (abs_le.mp (hrow i)).1
    linarith
  have hRhi : ∀ i, ∑ k ∈ univ.erase i, x (i, k) ≤ M + Δ := fun i => by
    have := (abs_le.mp (hrow i)).2
    linarith
  have hRpos : ∀ i, 0 < ∑ k ∈ univ.erase i, x (i, k) := fun i => by linarith [hRlo i]
  have hWij : ∀ i j, W i j = if i = j then 0 else x (i, j) / ∑ k ∈ univ.erase i, x (i, k) :=
    fun i j => by simp only [hWdef, normalizedWeights, (hRpos i).ne', ↓reduceIte]
  -- rows sum to `1`
  have hrow1 : ∀ i, ∑ j, W i j = 1 := fun i => by
    rw [← add_sum_erase univ _ (mem_univ i)]
    simp only [hWij, ↓reduceIte, zero_add]
    have e : ∀ j ∈ univ.erase i, (if i = j then (0 : ℝ) else
        x (i, j) / ∑ k ∈ univ.erase i, x (i, k)) = x (i, j) / ∑ k ∈ univ.erase i, x (i, k) :=
      fun j hj => by simp only [Ne.symm (ne_of_mem_erase hj), ↓reduceIte]
    rw [sum_congr rfl e, ← sum_div]
    exact div_self (hRpos i).ne'
  -- column sums within `4 Δ / M` of `1`
  have hcolW : ∀ j, |∑ i, W i j - 1| ≤ 4 * Δ / M := fun j => by
    have hsum : ∑ i, W i j = ∑ i ∈ univ.erase j, x (i, j) / ∑ k ∈ univ.erase i, x (i, k) := by
      rw [← add_sum_erase univ _ (mem_univ j)]
      simp only [hWij, ↓reduceIte, zero_add]
      exact sum_congr rfl fun i hi => by simp only [ne_of_mem_erase hi, ↓reduceIte]
    have hK := hcol j
    set Kj := ∑ k ∈ univ.erase j, x (k, j) with hKj
    have hlo : Kj / (M + Δ) ≤ ∑ i ∈ univ.erase j, x (i, j) / ∑ k ∈ univ.erase i, x (i, k) := by
      rw [hKj, sum_div]
      exact sum_le_sum fun i _ => div_le_div_of_nonneg_left (hx _) (hRpos i) (hRhi i)
    have hhi : ∑ i ∈ univ.erase j, x (i, j) / ∑ k ∈ univ.erase i, x (i, k) ≤ Kj / (M - Δ) := by
      rw [hKj, sum_div]
      exact sum_le_sum fun i _ => div_le_div_of_nonneg_left (hx _) (by linarith) (hRlo i)
    have hK1 := (abs_le.mp hK).1
    have hK2 := (abs_le.mp hK).2
    rw [hsum, abs_le]
    have hMΔ : 0 < M - Δ := by linarith
    constructor
    · -- `1 - 4Δ/M ≤ Kj/(M + Δ)`
      have : (M - Δ) / (M + Δ) ≤ Kj / (M + Δ) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      have h2 : 1 - 4 * Δ / M ≤ (M - Δ) / (M + Δ) := by
        rw [show 1 - 4 * Δ / M = (M - 4 * Δ) / M by rw [sub_div, div_self hM.ne'],
          div_le_div_iff₀ hM (by linarith)]
        nlinarith
      linarith
    · have : Kj / (M - Δ) ≤ (M + Δ) / (M - Δ) := div_le_div_of_nonneg_right (by linarith) hMΔ.le
      have h2 : (M + Δ) / (M - Δ) ≤ 1 + 4 * Δ / M := by
        rw [show 1 + 4 * Δ / M = (M + 4 * Δ) / M by rw [add_div, div_self hM.ne'],
          div_le_div_iff₀ hMΔ hM]
        nlinarith
      linarith
  -- the cut estimates
  have hk : 0 < #S := card_pos.mpr (nonempty_iff_ne_empty.mpr hS0)
  have hkc : 0 < #Sᶜ := card_pos.mpr (nonempty_iff_ne_empty.mpr
    (fun h => hSU (by simpa using congrArg compl h)))
  set K : ℝ := ((#S : ℕ) : ℝ) with hK
  set K' : ℝ := ((#Sᶜ : ℕ) : ℝ) with hK'
  have hKpos : 0 < K := by rw [hK]; exact_mod_cast hk
  have hK'pos : 0 < K' := by rw [hK']; exact_mod_cast hkc
  have hn : (n : ℝ) = K + K' := by
    rw [hK, hK', ← Nat.cast_add, card_add_card_compl, Fintype.card_fin]
  have hdiff : ∀ i, |∑ j, W i j - ∑ j, W j i| ≤ 4 * Δ / M := fun i => by
    rw [hrow1 i, abs_sub_comm]
    exact hcolW i
  have hA : |outWeight W S - inWeight W S| ≤ K * (4 * Δ / M) := by
    rw [outWeight_sub_inWeight]
    calc |∑ i ∈ S, (∑ j, W i j - ∑ j, W j i)| ≤ ∑ i ∈ S, |∑ j, W i j - ∑ j, W j i| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, 4 * Δ / M := sum_le_sum fun i _ => hdiff i
      _ = K * (4 * Δ / M) := by rw [sum_const, nsmul_eq_mul]
  have hB : |outWeight W S - inWeight W S| ≤ K' * (4 * Δ / M) := by
    rw [outWeight_sub_inWeight_compl, abs_neg]
    calc |∑ i ∈ Sᶜ, (∑ j, W i j - ∑ j, W j i)| ≤ ∑ i ∈ Sᶜ, |∑ j, W i j - ∑ j, W j i| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Sᶜ, 4 * Δ / M := sum_le_sum fun i _ => hdiff i
      _ = K' * (4 * Δ / M) := by rw [sum_const, nsmul_eq_mul]
  have hI : 2 * γ * (K * K') / (3 * M) ≤ inWeight W S := by
    have hc := hcut S hS0 hSU
    have : (∑ i ∈ Sᶜ, ∑ j ∈ S, x (i, j)) / (M + Δ) ≤ inWeight W S := by
      unfold inWeight
      rw [sum_div]
      refine sum_le_sum fun i hi => ?_
      rw [sum_div]
      refine sum_le_sum fun j hj => ?_
      have hij : i ≠ j := fun h => (mem_compl.mp hi) (h ▸ hj)
      rw [hWij]
      simp only [hij, ↓reduceIte]
      exact div_le_div_of_nonneg_left (hx _) (hRpos i) (hRhi i)
    have h2 : 2 * γ * (K * K') / (3 * M) ≤ (∑ i ∈ Sᶜ, ∑ j ∈ S, x (i, j)) / (M + Δ) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      have hc' : γ * (K * K') ≤ ∑ i ∈ Sᶜ, ∑ j ∈ S, x (i, j) := by simpa [hK, hK'] using hc
      have h3 := mul_le_mul_of_nonneg_left hc' (by linarith : (0 : ℝ) ≤ 3 * M)
      have h4 : 2 * γ * (K * K') * (M + Δ) ≤ 2 * γ * (K * K') * (3 * M / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    linarith
  have hIpos : 0 < inWeight W S := lt_of_lt_of_le (by positivity) hI
  have hmain := mul_add_le_of_le_both hKpos.le hK'pos.le hA hB
  rw [div_sub_one hIpos.ne', abs_div, abs_of_pos hIpos, div_le_div_iff₀ hIpos (by
    rw [hn]; positivity), hn]
  have hI' : 2 * γ * (K * K') ≤ 3 * M * inWeight W S := by
    rw [div_le_iff₀ (by positivity)] at hI
    linarith
  have e : 2 * K * K' * (4 * Δ / M) * M = 8 * K * K' * Δ := by
    rw [show 2 * K * K' * (4 * Δ / M) * M = 2 * K * K' * (4 * Δ / M * M) by ring,
      div_mul_cancel₀ _ hM.ne']
    ring
  have h1 := mul_le_mul_of_nonneg_left hmain hγ.le
  have h2 : M * (γ * (|outWeight W S - inWeight W S| * (K + K'))) ≤ γ * (8 * K * K' * Δ) := by
    have := mul_le_mul_of_nonneg_left h1 hM.le
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left hI' (by linarith : (0 : ℝ) ≤ 4 * Δ)
  have h4 : M * (γ * (|outWeight W S - inWeight W S| * (K + K'))) ≤
      M * (12 * Δ * inWeight W S) := by
    nlinarith
  have h5 := le_of_mul_le_mul_left h4 hM
  nlinarith

end Balanced

/-! ### Concentration for independent weights -/

section Concentration

open MeasureTheory ProbabilityTheory

variable {ι : Type*} [Fintype ι] {μ : Measure ℝ} [IsProbabilityMeasure μ]

-- The integral of a function of one coordinate under the product measure.
private theorem integral_comp_eval {f : ℝ → ℝ} (hf : Measurable f) (c : ι) :
    ∫ ω, f (ω c) ∂(Measure.pi fun _ : ι => μ) = ∫ y, f y ∂μ := by
  have h := measurePreserving_eval (μ := fun _ : ι => μ) c
  have e := integral_map (μ := Measure.pi fun _ : ι => μ) (measurable_pi_apply c).aemeasurable
    (f := f) (by rw [h.map_eq]; exact hf.aestronglyMeasurable)
  rw [h.map_eq] at e
  exact e.symm

-- The law of one coordinate under the product measure.
private theorem measure_preimage_eval {A : Set ℝ} (hA : MeasurableSet A) (c : ι) :
    (Measure.pi fun _ : ι => μ) {ω | ω c ∈ A} = μ A :=
  (measurePreserving_eval (μ := fun _ : ι => μ) c).measure_preimage hA.nullMeasurableSet

-- Hoeffding's inequality for a bounded function of the coordinates of a product measure.
private theorem measure_le_sum_sub_le {f : ℝ → ℝ} (hf : Measurable f) {L : ℝ}
    (hfL : ∀ y, f y ∈ Set.Icc 0 L) (s : Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι => μ) {ω | t ≤ ∑ c ∈ s, (f (ω c) - ∫ y, f y ∂μ)} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / (#s * L ^ 2 / 2))) := by
  set P := Measure.pi fun _ : ι => μ
  set m := ∫ y, f y ∂μ
  have hindep : iIndepFun (fun c (ω : ι → ℝ) => f (ω c) - m) P :=
    iIndepFun_pi (X := fun _ y => f y - m) fun _ => (hf.sub_const m).aemeasurable
  have hsub : ∀ c ∈ s, HasSubgaussianMGF (fun ω : ι → ℝ => f (ω c) - m)
      ((‖L - 0‖₊ / 2) ^ 2) P := by
    intro c _
    have h := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := fun ω : ι → ℝ => f (ω c))
      (hf.comp (measurable_pi_apply c)).aemeasurable (ae_of_all _ fun ω => hfL (ω c))
    have hint : ∫ ω, f (ω c) ∂P = m := integral_comp_eval hf c
    rw [hint] at h
    exact h
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsub ht
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h.trans_eq ?_)
  have hL : 0 ≤ L := (hfL 0).1.trans (hfL 0).2
  congr 1
  rw [sum_const, nsmul_eq_mul]
  push_cast
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hL]
  ring

-- The lower tail.
private theorem measure_le_neg_sum_sub_le {f : ℝ → ℝ} (hf : Measurable f) {L : ℝ}
    (hfL : ∀ y, f y ∈ Set.Icc 0 L) (s : Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι => μ) {ω | t ≤ -∑ c ∈ s, (f (ω c) - ∫ y, f y ∂μ)} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / (#s * L ^ 2 / 2))) := by
  have hL : 0 ≤ L := (hfL 0).1.trans (hfL 0).2
  have hg : ∀ y, L - f y ∈ Set.Icc 0 L := fun y =>
    ⟨by linarith [(hfL y).2], by linarith [(hfL y).1]⟩
  have hint : ∫ y, (L - f y) ∂μ = L - ∫ y, f y ∂μ := by
    have hfi : Integrable f μ := by
      refine Integrable.of_bound (C := L) hf.aestronglyMeasurable (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hfL y).1]
      exact (hfL y).2
    rw [integral_sub (integrable_const L) hfi, integral_const, probReal_univ, one_smul]
  have h := measure_le_sum_sub_le (μ := μ) (f := fun y => L - f y)
    (measurable_const.sub hf : Measurable fun y => L - f y) hg s ht
  rw [hint] at h
  refine le_trans (measure_mono fun ω hω => ?_) h
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have : ∑ c ∈ s, (L - f (ω c) - (L - ∫ y, f y ∂μ)) = -∑ c ∈ s, (f (ω c) - ∫ y, f y ∂μ) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun c _ => by ring
  rw [this]
  exact hω

-- Both tails.
private theorem measure_le_abs_sum_sub_le {f : ℝ → ℝ} (hf : Measurable f) {L : ℝ}
    (hfL : ∀ y, f y ∈ Set.Icc 0 L) (s : Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι => μ) {ω | t ≤ |∑ c ∈ s, (f (ω c) - ∫ y, f y ∂μ)|} ≤
      2 * ENNReal.ofReal (Real.exp (-t ^ 2 / (#s * L ^ 2 / 2))) := by
  have hsub : {ω : ι → ℝ | t ≤ |∑ c ∈ s, (f (ω c) - ∫ y, f y ∂μ)|} ⊆
      {ω | t ≤ ∑ c ∈ s, (f (ω c) - ∫ y, f y ∂μ)} ∪
        {ω | t ≤ -∑ c ∈ s, (f (ω c) - ∫ y, f y ∂μ)} := fun ω hω => by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs'.mp hω with h | h
    · right
      linarith
    · left
      exact h
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add (measure_le_sum_sub_le hf hfL s ht) (measure_le_neg_sum_sub_le hf hfL s ht)

end Concentration

/-! ### Counting the cuts -/

section Cuts

-- `∑_{0 < k < n} C(n, k) e^{-a k (n - k)} ≤ 4 n e^{-a n / 2}` when `n e^{-a n / 2} ≤ 1 / 2`.
private theorem sum_choose_mul_exp_le {a : ℝ} (ha : 0 ≤ a) (n : ℕ)
    (hρ : (n : ℝ) * Real.exp (-(a * n / 2)) ≤ 1 / 2) :
    ∑ k ∈ Ioo 0 n, (n.choose k : ℝ) * Real.exp (-(a * k * (n - k))) ≤
      4 * ((n : ℝ) * Real.exp (-(a * n / 2))) := by
  set ρ := (n : ℝ) * Real.exp (-(a * n / 2)) with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  have hterm : ∀ k ∈ Ioo 0 n,
      (n.choose k : ℝ) * Real.exp (-(a * k * (n - k))) ≤ ρ ^ k + ρ ^ (n - k) := by
    intro k hk
    rw [mem_Ioo] at hk
    have hkn : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hk.2.le
    rcases le_total k (n - k) with h | h
    · have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow n k
      have hk' : (k : ℝ) ≤ n - k := by rw [← hkn]; exact_mod_cast h
      have h2 : Real.exp (-(a * k * (n - k))) ≤ Real.exp (-(a * n / 2)) ^ k := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have : (k : ℝ) * (n / 2) ≤ k * (n - k) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
          linarith
        nlinarith
      calc (n.choose k : ℝ) * Real.exp (-(a * k * (n - k)))
          ≤ (n : ℝ) ^ k * Real.exp (-(a * n / 2)) ^ k :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ = ρ ^ k := by rw [hρdef, mul_pow]
        _ ≤ ρ ^ k + ρ ^ (n - k) := le_add_of_nonneg_right (pow_nonneg hρ0 _)
    · have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ (n - k) := by
        rw [← Nat.choose_symm hk.2.le]
        exact_mod_cast Nat.choose_le_pow n (n - k)
      have hk' : (n : ℝ) - k ≤ k := by rw [← hkn]; exact_mod_cast h
      have h2 : Real.exp (-(a * k * (n - k))) ≤ Real.exp (-(a * n / 2)) ^ (n - k) := by
        rw [← Real.exp_nat_mul, hkn]
        apply Real.exp_le_exp.mpr
        have : ((n : ℝ) - k) * (n / 2) ≤ (n - k) * k := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          linarith
        nlinarith
      calc (n.choose k : ℝ) * Real.exp (-(a * k * (n - k)))
          ≤ (n : ℝ) ^ (n - k) * Real.exp (-(a * n / 2)) ^ (n - k) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ = ρ ^ (n - k) := by rw [hρdef, mul_pow]
        _ ≤ ρ ^ k + ρ ^ (n - k) := le_add_of_nonneg_left (pow_nonneg hρ0 _)
  have hrefl : ∑ k ∈ Ioo 0 n, ρ ^ (n - k) = ∑ k ∈ Ioo 0 n, ρ ^ k := by
    refine Finset.sum_nbij' (fun k => n - k) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_Ioo] at hk ⊢
      omega
    · intro k hk
      simp only [mem_Ioo] at hk ⊢
      omega
    · intro k hk
      simp only [mem_Ioo] at hk
      omega
    · intro k hk
      simp only [mem_Ioo] at hk
      omega
    · intro k _
      rfl
  have hgeom : ∑ k ∈ Ioo 0 n, ρ ^ k ≤ ρ / (1 - ρ) := by
    have e : Ioo 0 n = Ico 1 n := by
      ext k
      simp only [mem_Ioo, mem_Ico]
      omega
    rw [e]
    simpa using geom_sum_Ico_le_of_lt_one (m := 1) (n := n) hρ0 (by linarith)
  calc ∑ k ∈ Ioo 0 n, (n.choose k : ℝ) * Real.exp (-(a * k * (n - k)))
      ≤ ∑ k ∈ Ioo 0 n, (ρ ^ k + ρ ^ (n - k)) := sum_le_sum hterm
    _ = 2 * ∑ k ∈ Ioo 0 n, ρ ^ k := by rw [sum_add_distrib, hrefl]; ring
    _ ≤ 2 * (ρ / (1 - ρ)) := by linarith
    _ ≤ 4 * ρ := by
        have h1 : 0 < 1 - ρ := by linarith
        rw [mul_div_assoc', div_le_iff₀ h1]
        nlinarith

end Cuts

/-! ### Events of positive probability -/

section Positive

open MeasureTheory

-- A measure with positive mass on `(0, ∞)` gives positive mass to some `[a, a κ]` with `a > 0`.
private theorem exists_pos_measure_Icc {μ : Measure ℝ} (hμ : 0 < μ (Set.Ioi 0)) {κ : ℝ}
    (hκ : 1 < κ) : ∃ a > 0, 0 < μ (Set.Icc a (a * κ)) := by
  by_contra h
  push Not at h
  have hsub : Set.Ioi (0 : ℝ) ⊆ ⋃ k : ℤ, Set.Icc (κ ^ k) (κ ^ k * κ) := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_mem_Ico_zpow hx hκ
    refine Set.mem_iUnion.mpr ⟨k, hk.1, ?_⟩
    rw [← zpow_add_one₀ (by linarith)]
    exact hk.2.le
  have h0 : μ (Set.Ioi 0) = 0 :=
    measure_mono_null hsub (measure_iUnion_null fun k =>
      le_antisymm (h _ (zpow_pos (by linarith) k)) zero_le)
  exact hμ.ne' h0

end Positive

/-! ### The good event -/

section Good

open MeasureTheory

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

-- Weights clipped to `[0, L]`.
private noncomputable def clip (L y : ℝ) : ℝ := max 0 (min y L)

private theorem clip_mem {L : ℝ} (hL : 0 ≤ L) (y : ℝ) : clip L y ∈ Set.Icc 0 L :=
  ⟨le_max_left _ _, max_le hL (min_le_right _ _)⟩

private theorem measurable_clip (L : ℝ) : Measurable (clip L) :=
  measurable_const.max (measurable_id.min measurable_const)

private theorem clip_eq {L y : ℝ} (h0 : 0 ≤ y) (hL : y ≤ L) : clip L y = y := by
  simp [clip, min_eq_left hL, max_eq_right h0]

-- The indicator of `[c₀, ∞)`.
private theorem indicator_mem (c₀ y : ℝ) : (Set.Ici c₀).indicator (1 : ℝ → ℝ) y ∈ Set.Icc 0 1 := by
  by_cases h : y ∈ Set.Ici c₀
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

omit [IsProbabilityMeasure μ] in
private theorem integral_indicator_Ici (c₀ : ℝ) :
    ∫ y, (Set.Ici c₀).indicator (1 : ℝ → ℝ) y ∂μ = (μ (Set.Ici c₀)).toReal := by
  rw [integral_indicator_one measurableSet_Ici]
  rfl

-- The conditions on the weights that the proof uses.
private def Good (n : ℕ) (L Δ m q c₀ : ℝ) (rows cols : Fin n → Finset (Fin n × Fin n)) (r : ℕ)
    (x : Fin n × Fin n → ℝ) : Prop :=
  (∀ c, 0 ≤ x c ∧ x c ≤ L) ∧ (∀ i, |∑ c ∈ rows i, x c - r * m| < Δ) ∧
    (∀ j, |∑ c ∈ cols j, x c - r * m| < Δ) ∧
    ∀ S : Finset (Fin n), S ≠ ∅ → S ≠ univ →
      q * (#Sᶜ * #S) / 2 < ∑ c ∈ Sᶜ ×ˢ S, (Set.Ici c₀).indicator (1 : ℝ → ℝ) (x c)

-- The probability that the good event fails.
private theorem measure_not_good_le (hμ0 : μ (Set.Iio 0) = 0) {n : ℕ} {L Δ c₀ B : ℝ}
    (hL : 0 ≤ L) (hΔ : 0 ≤ Δ) (hB : 0 ≤ B) (htail : μ (Set.Ioi L) ≤ ENNReal.ofReal B)
    (rows cols : Fin n → Finset (Fin n × Fin n)) {r : ℕ}
    (hrows : ∀ i, #(rows i) = r) (hcols : ∀ j, #(cols j) = r) :
    (Measure.pi fun _ : Fin n × Fin n => μ)
      {x | ¬ Good n L Δ (∫ y, clip L y ∂μ) (μ (Set.Ici c₀)).toReal c₀ rows cols r x} ≤
      ENNReal.ofReal ((n : ℝ) ^ 2 * B + 4 * n * Real.exp (-Δ ^ 2 / (r * L ^ 2 / 2)) +
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S ≠ ∅ ∧ S ≠ univ),
          Real.exp (-((μ (Set.Ici c₀)).toReal ^ 2 * (#Sᶜ * #S) / 2))) := by
  classical
  set P := Measure.pi fun _ : Fin n × Fin n => μ
  set m := ∫ y, clip L y ∂μ
  set q := (μ (Set.Ici c₀)).toReal
  set g : ℝ → ℝ := (Set.Ici c₀).indicator (1 : ℝ → ℝ)
  set T := univ.filter (fun S : Finset (Fin n) => S ≠ ∅ ∧ S ≠ univ)
  -- the bad events
  set B0 := ⋃ c : Fin n × Fin n, {x : Fin n × Fin n → ℝ | x c ∈ Set.Iio 0}
  set B1 := ⋃ c : Fin n × Fin n, {x : Fin n × Fin n → ℝ | x c ∈ Set.Ioi L}
  set B2 := ⋃ i : Fin n, {x : Fin n × Fin n → ℝ | Δ ≤ |∑ c ∈ rows i, (clip L (x c) - m)|}
  set B3 := ⋃ j : Fin n, {x : Fin n × Fin n → ℝ | Δ ≤ |∑ c ∈ cols j, (clip L (x c) - m)|}
  set B4 := ⋃ S ∈ T, {x : Fin n × Fin n → ℝ |
    q * #(Sᶜ ×ˢ S) / 2 ≤ -∑ c ∈ Sᶜ ×ˢ S, (g (x c) - ∫ y, g y ∂μ)}
  have hsub : {x | ¬ Good n L Δ m q c₀ rows cols r x} ⊆ B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4 := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hnot
    simp only [B0, B1, B2, B3, B4, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Iio, Set.mem_Ioi,
      not_exists, not_lt, not_le] at h0 h1 h2 h3 h4
    apply hx
    have hclip : ∀ c, clip L (x c) = x c := fun c => clip_eq (h0 c) (h1 c)
    refine ⟨fun c => ⟨h0 c, h1 c⟩, fun i => ?_, fun j => ?_, fun S hS0 hSU => ?_⟩
    · have := h2 i
      simp only [hclip, sum_sub_distrib, sum_const, hrows i, nsmul_eq_mul] at this
      exact this
    · have := h3 j
      simp only [hclip, sum_sub_distrib, sum_const, hcols j, nsmul_eq_mul] at this
      exact this
    · have hS : S ∈ T := by simp [T, hS0, hSU]
      have := h4 S hS
      rw [integral_indicator_Ici, sum_sub_distrib, sum_const, card_product, nsmul_eq_mul] at this
      push_cast at this
      linarith
  -- their probabilities
  have hP0 : P B0 = 0 := measure_iUnion_null fun c => by
    rw [measure_preimage_eval measurableSet_Iio c]
    exact hμ0
  have hP1 : P B1 ≤ ENNReal.ofReal ((n : ℝ) ^ 2 * B) := by
    refine (measure_iUnion_fintype_le P _).trans ?_
    calc ∑ c : Fin n × Fin n, P {x : Fin n × Fin n → ℝ | x c ∈ Set.Ioi L}
        ≤ ∑ _c : Fin n × Fin n, ENNReal.ofReal B := sum_le_sum fun c _ => by
          rw [measure_preimage_eval measurableSet_Ioi c]
          exact htail
      _ = ENNReal.ofReal ((n : ℝ) ^ 2 * B) := by
          rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (by positivity)]
          push_cast
          rw [ENNReal.ofReal_pow (Nat.cast_nonneg n), ENNReal.ofReal_natCast, sq]
  have hrow_bound : ∀ (F : Fin n → Finset (Fin n × Fin n)), (∀ i, #(F i) = r) →
      P (⋃ i : Fin n, {x : Fin n × Fin n → ℝ | Δ ≤ |∑ c ∈ F i, (clip L (x c) - m)|}) ≤
        ENNReal.ofReal (2 * n * Real.exp (-Δ ^ 2 / (r * L ^ 2 / 2))) := fun F hF => by
    refine (measure_iUnion_fintype_le P _).trans ?_
    calc ∑ i : Fin n, P {x : Fin n × Fin n → ℝ | Δ ≤ |∑ c ∈ F i, (clip L (x c) - m)|}
        ≤ ∑ _i : Fin n, 2 * ENNReal.ofReal (Real.exp (-Δ ^ 2 / (r * L ^ 2 / 2))) :=
          sum_le_sum fun i _ => by
            have := measure_le_abs_sum_sub_le (μ := μ) (measurable_clip L) (clip_mem hL) (F i) hΔ
            rwa [hF i] at this
      _ = ENNReal.ofReal (2 * n * Real.exp (-Δ ^ 2 / (r * L ^ 2 / 2))) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul
            (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
          norm_num
          ring
  have hP4 : P B4 ≤ ENNReal.ofReal (∑ S ∈ T, Real.exp (-(q ^ 2 * (#Sᶜ * #S) / 2))) := by
    refine (measure_biUnion_finset_le T _).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun S _ => (Real.exp_pos _).le]
    refine sum_le_sum fun S hS => ?_
    simp only [T, mem_filter, mem_univ, true_and] at hS
    have hq : 0 ≤ q := ENNReal.toReal_nonneg
    have hcard : 0 < #(Sᶜ ×ˢ S) := by
      rw [card_product]
      exact Nat.mul_pos (card_pos.mpr (nonempty_iff_ne_empty.mpr
        (fun h => hS.2 (by simpa using congrArg compl h))))
        (card_pos.mpr (nonempty_iff_ne_empty.mpr hS.1))
    have := measure_le_neg_sum_sub_le (μ := μ) (L := 1) (f := g)
      (measurable_one.indicator measurableSet_Ici) (indicator_mem c₀) (Sᶜ ×ˢ S)
      (t := q * #(Sᶜ ×ˢ S) / 2) (by positivity)
    refine this.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    congr 1
    rw [card_product] at hcard ⊢
    have hc : (0 : ℝ) < #Sᶜ * #S := by exact_mod_cast hcard
    push_cast
    field_simp
  -- together
  calc P {x | ¬ Good n L Δ m q c₀ rows cols r x} ≤ P (B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4) := measure_mono hsub
    _ ≤ P B0 + P B1 + P B2 + P B3 + P B4 := by
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        exact measure_union_le _ _
    _ ≤ 0 + ENNReal.ofReal ((n : ℝ) ^ 2 * B) +
          ENNReal.ofReal (2 * n * Real.exp (-Δ ^ 2 / (r * L ^ 2 / 2))) +
          ENNReal.ofReal (2 * n * Real.exp (-Δ ^ 2 / (r * L ^ 2 / 2))) +
          ENNReal.ofReal (∑ S ∈ T, Real.exp (-(q ^ 2 * (#Sᶜ * #S) / 2))) := by
        exact add_le_add (add_le_add (add_le_add (add_le_add hP0.le hP1)
          (hrow_bound rows hrows)) (hrow_bound cols hcols)) hP4
    _ = ENNReal.ofReal ((n : ℝ) ^ 2 * B + 4 * n * Real.exp (-Δ ^ 2 / (r * L ^ 2 / 2)) +
          ∑ S ∈ T, Real.exp (-(q ^ 2 * (#Sᶜ * #S) / 2))) := by
        rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (sum_nonneg fun S _ => (Real.exp_pos _).le)]
        congr 1
        ring

end Good

/-! ### Large `n` -/

section Asymptotics

open Filter Topology

-- `x e^{-b x} → 0`.
private theorem tendsto_mul_exp_neg {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => x * Real.exp (-(b * x))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hb)
  have h2 := h.const_mul b⁻¹
  rw [mul_zero] at h2
  refine h2.congr fun x => ?_
  simp only [Function.comp_apply, id_eq, pow_one]
  field_simp

-- `log n → ∞` along the natural numbers.
private theorem tendsto_log_nat : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

-- The conditions on `n` that the proof of the universality theorems uses.
private theorem eventually_large {C₀ c₀ q γ : ℝ} (hC₀ : 0 < C₀) (hq : 0 < q) (hγ : 0 < γ)
    (hc₀q : 0 < c₀ * q) :
    ∀ᶠ n : ℕ in atTop, 3 ≤ n ∧ 4 ≤ Real.log n ∧ c₀ ≤ Real.log n ^ (2 * C₀) ∧
      Real.log n ^ (2 * C₀) * Real.log n * Real.sqrt n ≤ (n - 1) * (c₀ * q) / 2 ∧
      12 * (Real.log n ^ (2 * C₀) * Real.log n * Real.sqrt n) / (γ * n) < 1 ∧
      (n : ℝ) * Real.exp (-(q ^ 2 / 2 * n / 2)) ≤ 1 / 2 ∧
      (n : ℝ) ^ 2 * (C₀ * Real.exp (-Real.log n ^ 2)) +
          4 * n * Real.exp (-(2 * Real.log n ^ 2)) +
          4 * ((n : ℝ) * Real.exp (-(q ^ 2 / 2 * n / 2))) <
        Real.exp (-(Real.log n ^ 2 / 4)) := by
  set b : ℝ := q ^ 2 / 4 with hb
  have hb0 : 0 < b := by positivity
  have hbn : ∀ n : ℝ, q ^ 2 / 2 * n / 2 = b * n := fun n => by rw [hb]; ring
  -- the logarithmic factors against `√n`
  set ε : ℝ := min (c₀ * q / 4) (γ / 24) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hlo := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop (2 * C₀ + 1) (by norm_num : (0 : ℝ) < 1 / 2)).bound hε0)
  have hlo2 := tendsto_natCast_atTop_atTop.eventually
    ((Real.isLittleO_pow_log_id_atTop (n := 2)).bound (by positivity : (0 : ℝ) < 2 * b))
  have hexp1 := (tendsto_order.1 ((tendsto_mul_exp_neg hb0).comp tendsto_natCast_atTop_atTop)).2
    (1 / 2) (by norm_num)
  have hexp2 := (tendsto_order.1
    ((tendsto_mul_exp_neg (by positivity : (0 : ℝ) < b / 2)).comp tendsto_natCast_atTop_atTop)).2
    (1 / 12) (by norm_num)
  have hrpow := ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 2 * C₀)).comp
    tendsto_log_nat).eventually_ge_atTop c₀
  have hlog := tendsto_log_nat.eventually_ge_atTop (max 4 (Real.log C₀ + Real.log 3 + 1))
  filter_upwards [eventually_ge_atTop 3, hrpow, hlo, hlo2, hexp1, hexp2, hlog] with n hn3 hr hl
    hl2 he1 he2 hlg
  simp only [Function.comp_apply] at hr he1 he2
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hnpos : (0 : ℝ) < n := by linarith
  set u := Real.log n with hu
  have hu4 : 4 ≤ u := le_trans (le_max_left _ _) hlg
  have hupos : 0 < u := by linarith
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
  have hsqpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  -- `u^{2C₀} u ≤ ε √n`
  have hpow : u ^ (2 * C₀) * u ≤ ε * Real.sqrt n := by
    have h1 : u ^ (2 * C₀) * u = u ^ (2 * C₀ + 1) := (Real.rpow_add_one hupos.ne' _).symm
    rw [h1]
    have h2 := hl
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hupos _),
      abs_of_pos (Real.rpow_pos_of_pos hnpos _), ← Real.sqrt_eq_rpow] at h2
    exact h2
  refine ⟨hn3, hu4, hr, ?_, ?_, ?_, ?_⟩
  · -- `u^{2C₀} u √n ≤ ε n ≤ (n - 1) c₀ q / 2`
    have h1 : u ^ (2 * C₀) * u * Real.sqrt n ≤ ε * n := by
      calc u ^ (2 * C₀) * u * Real.sqrt n ≤ ε * Real.sqrt n * Real.sqrt n :=
            mul_le_mul_of_nonneg_right hpow hsqpos.le
        _ = ε * n := by rw [mul_assoc, hsq]
    have h2 : ε ≤ c₀ * q / 4 := min_le_left _ _
    nlinarith
  · rw [div_lt_one (by positivity)]
    have h1 : u ^ (2 * C₀) * u * Real.sqrt n ≤ ε * n := by
      calc u ^ (2 * C₀) * u * Real.sqrt n ≤ ε * Real.sqrt n * Real.sqrt n :=
            mul_le_mul_of_nonneg_right hpow hsqpos.le
        _ = ε * n := by rw [mul_assoc, hsq]
    have h2 : ε ≤ γ / 24 := min_le_right _ _
    nlinarith
  · rw [hbn]
    exact he1.le
  · -- the three terms
    have hn2 : (n : ℝ) = Real.exp u := (Real.exp_log hnpos).symm
    have hT1 : (n : ℝ) ^ 2 * (C₀ * Real.exp (-u ^ 2)) < Real.exp (-(u ^ 2 / 4)) / 3 := by
      have e1 : 3 * ((n : ℝ) ^ 2 * (C₀ * Real.exp (-u ^ 2))) =
          Real.exp (Real.log 3 + 2 * u + Real.log C₀ + -u ^ 2) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3),
          Real.exp_log hC₀, two_mul, Real.exp_add, ← hn2]
        ring
      have hK : Real.log C₀ + Real.log 3 + 1 ≤ u := le_trans (le_max_right _ _) hlg
      have h1 : Real.log 3 + 2 * u + Real.log C₀ + -u ^ 2 < -(u ^ 2 / 4) := by
        nlinarith [mul_nonneg hupos.le (by linarith : (0 : ℝ) ≤ u - 4)]
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 3), mul_comm, e1]
      exact Real.exp_lt_exp.mpr h1
    have hT2 : 4 * (n : ℝ) * Real.exp (-(2 * u ^ 2)) < Real.exp (-(u ^ 2 / 4)) / 3 := by
      have e2 : 3 * (4 * (n : ℝ) * Real.exp (-(2 * u ^ 2))) =
          Real.exp (Real.log 12 + u + -(2 * u ^ 2)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 12), ← hn2]
        ring
      have h12 : Real.log 12 < 12 - 1 := Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
      have h1 : Real.log 12 + u + -(2 * u ^ 2) < -(u ^ 2 / 4) := by
        nlinarith [mul_nonneg hupos.le (by linarith : (0 : ℝ) ≤ u - 4)]
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 3), mul_comm, e2]
      exact Real.exp_lt_exp.mpr h1
    have hT3 : 4 * ((n : ℝ) * Real.exp (-(q ^ 2 / 2 * n / 2))) ≤ Real.exp (-(u ^ 2 / 4)) / 3 := by
      rw [hbn]
      have hl2' : u ^ 2 ≤ 2 * b * n := by
        have := hl2
        simp only [Real.norm_eq_abs, id_eq, abs_of_pos hnpos] at this
        rwa [abs_of_nonneg (sq_nonneg (Real.log n))] at this
      have h1 : Real.exp (-(b * n)) ≤ Real.exp (-(b / 2 * n)) * Real.exp (-(u ^ 2 / 4)) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith
      have h2 : (n : ℝ) * Real.exp (-(b / 2 * n)) < 1 / 12 := he2
      have h3 := mul_le_mul_of_nonneg_left h1 hnpos.le
      have h4 : 0 < Real.exp (-(u ^ 2 / 4)) := Real.exp_pos _
      nlinarith
    have hneg : -Real.log n ^ 2 = -u ^ 2 := rfl
    rw [hneg]
    linarith

end Asymptotics

/-! ### Assembling the universality theorems -/

section Assembly

open MeasureTheory

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

-- A lower bound on the probability of `E` from an upper bound on the failure of `G ⊆ E`.
private theorem lt_measure_of_compl_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G E : Set Ω} (hGE : G ⊆ E) {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (h : P Gᶜ < ENNReal.ofReal y) : ENNReal.ofReal (1 - y) < P E := by
  have h1 : (1 : ENNReal) ≤ P G + P Gᶜ := by
    have := measure_univ_le_add_compl (μ := P) G
    rwa [measure_univ] at this
  have h2 : P G + P Gᶜ < P G + ENNReal.ofReal y := ENNReal.add_lt_add_left (measure_ne_top _ _) h
  have h3 : ENNReal.ofReal (1 - y) + ENNReal.ofReal y = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hy, sub_add_cancel, ENNReal.ofReal_one]
  have h4 : ENNReal.ofReal (1 - y) + ENNReal.ofReal y < P G + ENNReal.ofReal y := by
    rw [h3]
    exact lt_of_le_of_lt h1 h2
  exact lt_of_lt_of_le ((ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp h4)
    (measure_mono hGE)

-- Row-normalized weights from nonnegative raw weights are nonnegative.
theorem normalizedWeights_nonneg {x : Fin n × Fin n → ℝ} (hx : ∀ c, 0 ≤ x c) (i j : Fin n) :
    0 ≤ normalizedWeights x i j := by
  unfold normalizedWeights
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg (hx _) (sum_nonneg fun k _ => hx _)

-- Their rows sum to `1`.
theorem sum_normalizedWeights (x : Fin n × Fin n → ℝ) (i : Fin n) :
    ∑ j, normalizedWeights x i j = 1 := by
  rw [← add_sum_erase univ _ (mem_univ i)]
  have hoff : ∀ j ∈ univ.erase i, normalizedWeights x i j =
      x (i, j) / ∑ k ∈ univ.erase i, x (i, k) := fun j hj => by
    simp [normalizedWeights, Ne.symm (ne_of_mem_erase hj)]
  have hdiag : normalizedWeights x i i = if ∑ k ∈ univ.erase i, x (i, k) = 0 then 1 else 0 := by
    simp only [normalizedWeights, ↓reduceIte]
  rw [sum_congr rfl hoff, ← sum_div, hdiag]
  by_cases h0 : ∑ k ∈ univ.erase i, x (i, k) = 0
  · simp only [h0, ↓reduceIte, div_zero, add_zero]
  · simp only [h0, ↓reduceIte, div_self h0, zero_add]

-- Raw weights between `a` and `a κ` off the diagonal give row-normalized weights between
-- `1 / ((n - 1) κ)` and `κ / (n - 1)` off the diagonal.
private theorem normalizedWeights_bounds {x : Fin n × Fin n → ℝ} (hn : 2 ≤ n) {a κ : ℝ} (ha : 0 < a)
    (hκ : 1 ≤ κ) (hx : ∀ c : Fin n × Fin n, c.1 ≠ c.2 → a ≤ x c ∧ x c ≤ a * κ) (i j : Fin n)
    (hij : i ≠ j) :
    1 / ((n - 1) * κ) ≤ normalizedWeights x i j ∧
      normalizedWeights x i j ≤ 1 / ((n - 1) * κ) * κ ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcard : ((univ.erase i).card : ℝ) = n - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.cast_sub (by omega)]
    simp
  have hlo : (n - 1) * a ≤ ∑ k ∈ univ.erase i, x (i, k) := by
    calc (n - 1) * a = ∑ _k ∈ univ.erase i, a := by rw [sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ k ∈ univ.erase i, x (i, k) :=
          sum_le_sum fun k hk => (hx (i, k) (Ne.symm (ne_of_mem_erase hk))).1
  have hhi : ∑ k ∈ univ.erase i, x (i, k) ≤ (n - 1) * (a * κ) := by
    calc ∑ k ∈ univ.erase i, x (i, k) ≤ ∑ _k ∈ univ.erase i, a * κ :=
          sum_le_sum fun k hk => (hx (i, k) (Ne.symm (ne_of_mem_erase hk))).2
      _ = (n - 1) * (a * κ) := by rw [sum_const, nsmul_eq_mul, hcard]
  have hR : 0 < ∑ k ∈ univ.erase i, x (i, k) := lt_of_lt_of_le (by positivity) hlo
  have hW : normalizedWeights x i j = x (i, j) / ∑ k ∈ univ.erase i, x (i, k) := by
    simp [normalizedWeights, hij]
  obtain ⟨h1, h2⟩ := hx (i, j) hij
  rw [hW]
  constructor
  · rw [div_le_div_iff₀ (by positivity) hR]
    nlinarith
  · rw [div_le_iff₀ hR]
    have e : 1 / ((n - 1) * κ) * κ ^ 2 * ∑ k ∈ univ.erase i, x (i, k) =
        κ / (n - 1) * ∑ k ∈ univ.erase i, x (i, k) := by
      field_simp
    rw [e]
    have : a ≤ (∑ k ∈ univ.erase i, x (i, k)) / (n - 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    calc x (i, j) ≤ a * κ := h2
      _ ≤ (∑ k ∈ univ.erase i, x (i, k)) / (n - 1) * κ := by nlinarith
      _ = κ / (n - 1) * ∑ k ∈ univ.erase i, x (i, k) := by ring

-- The event that the weights off the diagonal lie in `A` and those on it in `D` has
-- probability at least `μ(A)^{n²}` when `μ(A) ≤ μ(D)`.
private theorem measure_pi_box_ge {A D : Set ℝ} (hAD : μ A ≤ μ D) (n : ℕ) :
    μ A ^ (n * n) ≤ (Measure.pi fun _ : Fin n × Fin n => μ)
      {x | ∀ c : Fin n × Fin n, (c.1 ≠ c.2 → x c ∈ A) ∧ (c.1 = c.2 → x c ∈ D)} := by
  classical
  have e : {x : Fin n × Fin n → ℝ | ∀ c : Fin n × Fin n, (c.1 ≠ c.2 → x c ∈ A) ∧
      (c.1 = c.2 → x c ∈ D)} =
      Set.pi Set.univ (fun c : Fin n × Fin n => if c.1 ≠ c.2 then A else D) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    refine ⟨fun h c => ?_, fun h c => ⟨fun hc => ?_, fun hc => ?_⟩⟩
    · split_ifs with hc
      · exact (h c).1 hc
      · exact (h c).2 (not_not.mp hc)
    · simpa [hc] using h c
    · simpa [hc] using h c
  rw [e, Measure.pi_pi]
  have := Finset.pow_card_le_prod univ (fun c : Fin n × Fin n => μ (if c.1 ≠ c.2 then A else D))
    (μ A) (fun c _ => by split_ifs <;> simp [hAD])
  rwa [card_univ, Fintype.card_prod, Fintype.card_fin] at this

-- The clipped weights have mean at least `c₀ μ([c₀, ∞))` when `c₀ ≤ L`.
private theorem integral_clip_ge {L c₀ : ℝ} (hc₀ : 0 < c₀) (hL : c₀ ≤ L) :
    c₀ * (μ (Set.Ici c₀)).toReal ≤ ∫ y, clip L y ∂μ := by
  have hle : ∀ y, c₀ * (Set.Ici c₀).indicator (1 : ℝ → ℝ) y ≤ clip L y := fun y => by
    by_cases h : y ∈ Set.Ici c₀
    · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
      exact le_trans (le_min (Set.mem_Ici.mp h) hL) (le_max_right _ _)
    · rw [Set.indicator_of_notMem h, mul_zero]
      exact le_max_left _ _
  have hint1 : Integrable (fun y => c₀ * (Set.Ici c₀).indicator (1 : ℝ → ℝ) y) μ :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul c₀
  have hint2 : Integrable (clip L) μ := by
    refine Integrable.of_bound (C := L) (measurable_clip L).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (clip_mem (hc₀.le.trans hL) y).1]
    exact (clip_mem (hc₀.le.trans hL) y).2
  calc c₀ * (μ (Set.Ici c₀)).toReal = ∫ y, c₀ * (Set.Ici c₀).indicator (1 : ℝ → ℝ) y ∂μ := by
        rw [integral_const_mul, integral_indicator_Ici]
    _ ≤ ∫ y, clip L y ∂μ := integral_mono hint1 hint2 hle

-- The cut condition of the good event bounds the weight of every cut.
private theorem cut_of_good {c₀ q : ℝ} (hc₀ : 0 < c₀) {x : Fin n × Fin n → ℝ}
    (hx : ∀ c, 0 ≤ x c) {S : Finset (Fin n)}
    (h : q * (#Sᶜ * #S) / 2 < ∑ c ∈ Sᶜ ×ˢ S, (Set.Ici c₀).indicator (1 : ℝ → ℝ) (x c)) :
    c₀ * q / 2 * (#S * #Sᶜ) ≤ ∑ i ∈ Sᶜ, ∑ j ∈ S, x (i, j) := by
  have h1 : ∀ c, c₀ * (Set.Ici c₀).indicator (1 : ℝ → ℝ) (x c) ≤ x c := fun c => by
    by_cases hc : x c ∈ Set.Ici c₀
    · rw [Set.indicator_of_mem hc, Pi.one_apply, mul_one]
      exact hc
    · rw [Set.indicator_of_notMem hc, mul_zero]
      exact hx c
  have h2 : c₀ * ∑ c ∈ Sᶜ ×ˢ S, (Set.Ici c₀).indicator (1 : ℝ → ℝ) (x c) ≤
      ∑ c ∈ Sᶜ ×ˢ S, x c := by
    rw [mul_sum]
    exact sum_le_sum fun c _ => h1 c
  have h4 : ∑ c ∈ Sᶜ ×ˢ S, x c = ∑ i ∈ Sᶜ, ∑ j ∈ S, x (i, j) := sum_product _ _ _
  have h3 := mul_lt_mul_of_pos_left h hc₀
  nlinarith [h3, h2, h4]

-- The sum over the sets `S` other than `∅` and `V` as a sum over their sizes.
private theorem sum_cuts_eq (n : ℕ) (f : ℝ → ℝ) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S ≠ ∅ ∧ S ≠ univ), f (#Sᶜ * #S) =
      ∑ k ∈ Ioo 0 n, (n.choose k : ℝ) * f (k * (n - k)) := by
  classical
  rw [sum_filter]
  have h1 : ∀ S : Finset (Fin n), (if S ≠ ∅ ∧ S ≠ univ then f (#Sᶜ * #S) else 0) =
      (fun k : ℕ => if 0 < k ∧ k < n then f (k * (n - k)) else 0) #S := fun S => by
    have hS0 : S ≠ ∅ ↔ 0 < #S := by rw [card_pos, nonempty_iff_ne_empty]
    have hSU : S ≠ univ ↔ #S < n := by
      rw [← card_lt_iff_ne_univ, Fintype.card_fin]
    simp only [hS0, hSU]
    split_ifs with h
    · rw [card_compl, Fintype.card_fin, Nat.cast_sub h.2.le]
      ring_nf
    · rfl
  rw [sum_congr rfl fun S _ => h1 S, ← powerset_univ,
    sum_powerset_apply_card (f := fun k : ℕ => if 0 < k ∧ k < n then f (k * (n - k)) else 0)
      (x := (univ : Finset (Fin n))), card_univ, Fintype.card_fin]
  rw [sum_range_succ, ← sum_filter_add_sum_filter_not (range n) (fun k => 0 < k)]
  have h2 : (range n).filter (fun k => 0 < k) = Ioo 0 n := by
    ext k
    simp only [mem_filter, mem_range, mem_Ioo]
    omega
  rw [h2]
  have h3 : ∑ k ∈ (range n).filter (fun k => ¬ 0 < k),
      n.choose k • (if 0 < k ∧ k < n then f (k * (n - k)) else 0) = 0 :=
    sum_eq_zero fun k hk => by
      simp only [mem_filter] at hk
      simp [hk.2]
  rw [h3, add_zero]
  simp only [lt_irrefl, and_false, ↓reduceIte, smul_zero, add_zero]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_Ioo] at hk
  simp [hk.1, hk.2, nsmul_eq_mul]

-- The rows and columns of index pairs, without and with the diagonal.
private def rowOff (i : Fin n) : Finset (Fin n × Fin n) :=
  (univ.erase i).map ⟨fun k => (i, k), fun a b h => by simpa using h⟩

private def colOff (j : Fin n) : Finset (Fin n × Fin n) :=
  (univ.erase j).map ⟨fun k => (k, j), fun a b h => by simpa using h⟩

private def rowAll (i : Fin n) : Finset (Fin n × Fin n) :=
  univ.map ⟨fun k => (i, k), fun a b h => by simpa using h⟩

private def colAll (j : Fin n) : Finset (Fin n × Fin n) :=
  univ.map ⟨fun k => (k, j), fun a b h => by simpa using h⟩

private theorem card_rowOff (i : Fin n) : #(rowOff i) = n - 1 := by
  simp [rowOff, card_erase_of_mem]

private theorem card_colOff (j : Fin n) : #(colOff j) = n - 1 := by
  simp [colOff, card_erase_of_mem]

private theorem card_rowAll (i : Fin n) : #(rowAll i) = n := by simp [rowAll]

private theorem card_colAll (j : Fin n) : #(colAll j) = n := by simp [colAll]

-- The bound `12 Δ / (γ n)` with `Δ = L log n √n` and `L = (log n)^{2 C₀}` against
-- `C (log n)^{2C} / √n`.
private theorem ratio_le_bound {n : ℕ} (hl1 : 1 ≤ Real.log n) {C₀ γ C : ℝ} (hγ : 0 < γ)
    (hC1 : 12 / γ ≤ C) (hC2 : 2 * C₀ + 1 ≤ C + C * 1) :
    12 * (Real.log n ^ (2 * C₀) * Real.log n * Real.sqrt n) / (γ * n) ≤
      C * Real.log n ^ (C + C * 1) / Real.sqrt n := by
  have hlpos : 0 < Real.log n := by linarith
  have hnpos : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      norm_num at hl1
    · exact_mod_cast h
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
  have hsqpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hpow : Real.log n ^ (2 * C₀) * Real.log n ≤ Real.log n ^ (C + C * 1) := by
    rw [← Real.rpow_add_one hlpos.ne']
    exact Real.rpow_le_rpow_of_exponent_le hl1 hC2
  have e : 12 * (Real.log n ^ (2 * C₀) * Real.log n * Real.sqrt n) / (γ * n) =
      12 / γ * (Real.log n ^ (2 * C₀) * Real.log n) / Real.sqrt n := by
    set A := Real.log n ^ (2 * C₀) * Real.log n
    set t := Real.sqrt n
    have hn' : (n : ℝ) = t * t := hsq.symm
    rw [hn']
    field_simp
  rw [e]
  apply div_le_div_of_nonneg_right _ hsqpos.le
  exact mul_le_mul hC1 hpow (by positivity) hC.le |>.trans_eq rfl
where hC : 0 < C := lt_of_lt_of_le (by positivity) hC1

-- For large `n`, the good event fails with probability below `exp(-(log n)² / 4)`.
private theorem measure_not_good_lt (hμ0 : μ (Set.Iio 0) = 0) {C₀ c₀ : ℝ} (hC₀ : 0 < C₀)
    (htail : ∀ x > 0, μ (Set.Ioi x) ≤ ENNReal.ofReal (C₀ * Real.exp (-x ^ (1 / C₀))))
    {n : ℕ} (hl4 : 4 ≤ Real.log n)
    (h5 : (n : ℝ) * Real.exp (-((μ (Set.Ici c₀)).toReal ^ 2 / 2 * n / 2)) ≤ 1 / 2)
    (h6 : (n : ℝ) ^ 2 * (C₀ * Real.exp (-Real.log n ^ 2)) +
        4 * n * Real.exp (-(2 * Real.log n ^ 2)) +
        4 * ((n : ℝ) * Real.exp (-((μ (Set.Ici c₀)).toReal ^ 2 / 2 * n / 2))) <
      Real.exp (-(Real.log n ^ 2 / 4)))
    (rows cols : Fin n → Finset (Fin n × Fin n)) {r : ℕ} (hr : 0 < r) (hrn : r ≤ n)
    (hrows : ∀ i, #(rows i) = r) (hcols : ∀ j, #(cols j) = r) :
    (Measure.pi fun _ : Fin n × Fin n => μ)
      {x | ¬ Good n (Real.log n ^ (2 * C₀)) (Real.log n ^ (2 * C₀) * Real.log n * Real.sqrt n)
        (∫ y, clip (Real.log n ^ (2 * C₀)) y ∂μ) (μ (Set.Ici c₀)).toReal c₀ rows cols r x} <
      ENNReal.ofReal (Real.exp (-(Real.log n ^ 2 / 4))) := by
  set ℓ := Real.log n with hℓ
  set L := ℓ ^ (2 * C₀) with hLdef
  set Δ := L * ℓ * Real.sqrt n with hΔdef
  set q := (μ (Set.Ici c₀)).toReal with hq
  have hℓ0 : 0 < ℓ := by linarith
  have hnpos : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      norm_num [hℓ] at hl4
    · exact_mod_cast h
  have hL : 0 < L := Real.rpow_pos_of_pos hℓ0 _
  have hΔ0 : 0 ≤ Δ := by positivity
  have hLpow : L ^ (1 / C₀) = ℓ ^ 2 := by
    rw [hLdef, ← Real.rpow_mul hℓ0.le, show 2 * C₀ * (1 / C₀) = (2 : ℕ) by field_simp; norm_num,
      Real.rpow_natCast]
  have htail' : μ (Set.Ioi L) ≤ ENNReal.ofReal (C₀ * Real.exp (-ℓ ^ 2)) := by
    have := htail L hL
    rwa [hLpow] at this
  have hbad := measure_not_good_le (μ := μ) (c₀ := c₀) hμ0 hL.le hΔ0 (by positivity) htail' rows
    cols hrows hcols
  refine lt_of_le_of_lt hbad (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨lt_of_le_of_lt ?_ h6,
    Real.exp_pos _⟩)
  -- the row and column terms
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hrn' : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hi : Real.exp (-Δ ^ 2 / (r * L ^ 2 / 2)) ≤ Real.exp (-(2 * ℓ ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have hΔ2 : Δ ^ 2 = L ^ 2 * ℓ ^ 2 * n := by
      rw [hΔdef, mul_pow, mul_pow, Real.sq_sqrt hnpos.le]
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity), hΔ2]
    have : ℓ ^ 2 * L ^ 2 * r ≤ ℓ ^ 2 * L ^ 2 * n :=
      mul_le_mul_of_nonneg_left hrn' (by positivity)
    nlinarith
  -- the cut terms
  have hii : ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S ≠ ∅ ∧ S ≠ univ),
      Real.exp (-(q ^ 2 * (#Sᶜ * #S) / 2)) ≤ 4 * ((n : ℝ) * Real.exp (-(q ^ 2 / 2 * n / 2))) := by
    rw [sum_cuts_eq n (fun t => Real.exp (-(q ^ 2 * t / 2)))]
    have e : ∀ k ∈ Ioo 0 n, (n.choose k : ℝ) * Real.exp (-(q ^ 2 * (k * (n - k)) / 2)) =
        (n.choose k : ℝ) * Real.exp (-(q ^ 2 / 2 * k * (n - k))) := fun k _ => by ring_nf
    rw [sum_congr rfl e]
    exact sum_choose_mul_exp_le (by positivity) n h5
  have h4n : (0 : ℝ) ≤ 4 * n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hi h4n]

-- For `n = 1` every vertex set is `∅` or `V`, so the bound `ε = 0` holds.
private theorem not_transient_one {S : Finset (Fin 1)} (hS0 : S ≠ ∅) : S = univ := by
  obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr hS0
  ext w
  simp only [mem_univ, iff_true]
  rwa [Subsingleton.elim w v]

/-- **Universality of Moran fixation on random graphs, row-normalized weights.** Let `μ` be a
probability measure on `ℝ` with `μ((-∞, 0)) = 0` and `μ((0, ∞)) > 0`, whose tail satisfies
`μ((x, ∞)) ≤ C₀ e^{-x^{1/C₀}}` for every `x > 0`, for some `C₀ > 0`. For each `n ≥ 1` let the raw
weights `x_ij`, for `i, j ∈ {0, …, n - 1}`, be independent with law `μ` (the diagonal ones are not
used), and let `W` be their row-normalized matrix (`normalizedWeights`). Then there are
`C, ξ, ν > 0`, independent of `n`, such that for every `n ≥ 1`, with probability greater than
`1 - exp(-ν (log n)^{1 + ξ})`, for every mutant fitness `r > 0` the absorption equations of the
Moran process on `W` (`IsFixationFunction r W`) have a solution, and every solution `φ` satisfies
`|(1 / n) ∑_v φ {v} - ρ_n(r)| ≤ C (log n)^{C + C ξ} / √n`, where `ρ_n(r) = (1 - r⁻¹) / (1 - r⁻ⁿ)`,
with `ρ_n(1) = 1 / n`, is the fixation probability of a single mutant in a well-mixed population
(`moranFixation r n 1`).

Source's version: Adlam and Nowak state the bound, with probability greater than
`1 - exp(-ν (log n)^{1 + ξ})`, for a mutant placed at a uniformly random vertex (Theorem 2.1); its
proof works with events of high probability, which Remark 2.3 defines for `n ≥ n₀(ν, ξ)`. The
statement for every `n ≥ 1` and the existence of a solution are derived here.

Source: B. Adlam and M. A. Nowak, "Universality of fixation probabilities in randomly structured
populations", Sci. Rep. 4 (2014) 6692, Supplementary Information, Section 2, Theorem 2.1 (the
version read: the Supplementary Information file of the published article). -/
theorem universality_normalized (hμ0 : μ (Set.Iio 0) = 0) (hμp : 0 < μ (Set.Ioi 0)) {C₀ : ℝ}
    (hC₀ : 0 < C₀)
    (htail : ∀ x > 0, μ (Set.Ioi x) ≤ ENNReal.ofReal (C₀ * Real.exp (-x ^ (1 / C₀)))) :
    ∃ C ξ ν : ℝ, 0 < C ∧ 0 < ξ ∧ 0 < ν ∧ ∀ n : ℕ, 0 < n →
      ENNReal.ofReal (1 - Real.exp (-ν * Real.log n ^ (1 + ξ))) <
        (Measure.pi fun _ : Fin n × Fin n => μ)
          {x | ∀ r > 0, (∃ φ, IsFixationFunction r (normalizedWeights x) φ) ∧
            ∀ φ, IsFixationFunction r (normalizedWeights x) φ →
              |(∑ v, φ {v}) / n - moranFixation r n 1| ≤
                C * Real.log n ^ (C + C * ξ) / Real.sqrt n} := by
  classical
  -- the constants
  obtain ⟨c₀, hc₀, hc₀pos⟩ := exists_pos_measure_Icc hμp (κ := 2) (by norm_num)
  set q := (μ (Set.Ici c₀)).toReal with hqdef
  have hq : 0 < q := ENNReal.toReal_pos
    (lt_of_lt_of_le hc₀pos (measure_mono Set.Icc_subset_Ici_self)).ne' (measure_ne_top _ _)
  set γ := c₀ * q / 2 with hγdef
  have hγ : 0 < γ := by positivity
  set C := max (12 / γ) (C₀ + 1 / 2) with hCdef
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hC1 : 12 / γ ≤ C := le_max_left _ _
  have hC2 : 2 * C₀ + 1 ≤ C + C * 1 := by linarith [le_max_right (12 / γ) (C₀ + 1 / 2)]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (eventually_large hC₀ hq hγ (by positivity : 0 < c₀ * q))
  set N₁ := max N 3 with hN₁
  have hN₁3 : 3 ≤ N₁ := le_max_right _ _
  have hN₁R : (3 : ℝ) ≤ N₁ := by exact_mod_cast hN₁3
  have hlogN₁ : 0 < Real.log N₁ := Real.log_pos (by linarith)
  -- the event for small `n`
  set τ := C * Real.log 2 ^ (C + C * 1) / Real.sqrt N₁ with hτ
  have hτ0 : 0 < τ := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 < Real.sqrt N₁ := Real.sqrt_pos.mpr (by linarith)
    positivity
  set η := min (1 / 4) (τ / 3) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη14 : η ≤ 1 / 4 := min_le_left _ _
  have hητ : η ≤ τ / 3 := min_le_right _ _
  obtain ⟨a, ha, hapos⟩ := exists_pos_measure_Icc hμp (κ := 1 + η) (by linarith)
  set m := (μ (Set.Icc a (a * (1 + η)))).toReal with hm
  have hm0 : 0 < m := ENNReal.toReal_pos hapos.ne' (measure_ne_top _ _)
  have hm1 : m ≤ 1 := by
    have := prob_le_one (μ := μ) (s := Set.Icc a (a * (1 + η)))
    rw [hm]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
  set ν := min (1 / 4) (m ^ (N₁ * N₁) / (2 * Real.log N₁ ^ 2)) with hν
  have hν0 : 0 < ν := lt_min (by norm_num) (by positivity)
  have hν14 : ν ≤ 1 / 4 := min_le_left _ _
  have hνm : ν ≤ m ^ (N₁ * N₁) / (2 * Real.log N₁ ^ 2) := min_le_right _ _
  refine ⟨C, 1, ν, hC, one_pos, hν0, fun n hn => ?_⟩
  set P := Measure.pi fun _ : Fin n × Fin n => μ
  have hpow : Real.log n ^ ((1 : ℝ) + 1) = Real.log n ^ 2 := by
    rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [hpow]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · -- `n = 1`: the event contains every weight matrix
    obtain rfl : n = 1 := by omega
    have hall : ∀ x : Fin 1 × Fin 1 → ℝ, x ∈ {x : Fin 1 × Fin 1 → ℝ | ∀ r > 0,
        (∃ φ, IsFixationFunction r (normalizedWeights x) φ) ∧
          ∀ φ, IsFixationFunction r (normalizedWeights x) φ →
            |(∑ v, φ {v}) / (1 : ℕ) - moranFixation r (1 : ℕ) 1| ≤
              C * Real.log (1 : ℕ) ^ (C + C * 1) / Real.sqrt (1 : ℕ)} := by
      intro x r hr
      have hW : ∀ i j, 0 ≤ normalizedWeights x i j := fun i j => by
        rw [Subsingleton.elim i j]
        simp only [normalizedWeights, ↓reduceIte]
        split_ifs <;> norm_num
      obtain ⟨hex, h⟩ := robust_isothermal_theorem (N := 1) one_pos hW (sum_normalizedWeights x)
        le_rfl one_pos (fun S hS0 hSU => absurd (not_transient_one hS0) hSU) hr
      refine ⟨hex, fun φ hφ => ?_⟩
      have := (h φ hφ).2
      rw [Nat.cast_one, Real.log_one, Real.zero_rpow (by linarith), mul_zero, zero_div]
      simpa using this
    rw [show {x : Fin 1 × Fin 1 → ℝ | _} = Set.univ from Set.eq_univ_of_forall hall,
      measure_univ, Nat.cast_one, Real.log_one, show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero,
      Real.exp_zero, sub_self, ENNReal.ofReal_zero]
    exact one_pos
  rcases Nat.lt_or_ge n N₁ with hnN | hnN
  · -- small `n`: weights off the diagonal between `a` and `a (1 + η)`
    set E := {x : Fin n × Fin n → ℝ | ∀ c : Fin n × Fin n,
      (c.1 ≠ c.2 → x c ∈ Set.Icc a (a * (1 + η))) ∧ (c.1 = c.2 → x c ∈ Set.Ici 0)}
    have hPE : μ (Set.Icc a (a * (1 + η))) ^ (n * n) ≤ P E :=
      measure_pi_box_ge (μ := μ) (prob_le_one.trans (by
        rw [← Set.compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, hμ0, tsub_zero])) n
    have hEsub : E ⊆ {x | ∀ r > 0, (∃ φ, IsFixationFunction r (normalizedWeights x) φ) ∧
        ∀ φ, IsFixationFunction r (normalizedWeights x) φ →
          |(∑ v, φ {v}) / n - moranFixation r n 1| ≤
            C * Real.log n ^ (C + C * 1) / Real.sqrt n} := by
      intro x hx r hr
      have hx0 : ∀ c, 0 ≤ x c := fun c => by
        by_cases hc : c.1 = c.2
        · exact (hx c).2 hc
        · exact ha.le.trans ((hx c).1 hc).1
      have hbd : ∀ c : Fin n × Fin n, c.1 ≠ c.2 → a ≤ x c ∧ x c ≤ a * (1 + η) :=
        fun c hc => (hx c).1 hc
      have hratio : ∀ S : Finset (Fin n), S ≠ ∅ → S ≠ univ →
          |outWeight (normalizedWeights x) S / inWeight (normalizedWeights x) S - 1| ≤
            (1 + η) ^ 2 - 1 := fun S hS0 hSU =>
        abs_ratio_sub_one_le_of_bounds (b := 1 / ((n - 1) * (1 + η))) (κ := (1 + η) ^ 2)
          (by have : (1 : ℝ) ≤ n - 1 := by
                have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
                linarith
              positivity) (by nlinarith)
          (fun i j hij => normalizedWeights_bounds hn2 ha (by linarith) hbd i j hij) hS0 hSU
      have hε1 : (1 + η) ^ 2 - 1 < 1 := by nlinarith
      obtain ⟨hex, h⟩ := robust_isothermal_theorem (N := n) (by omega)
        (normalizedWeights_nonneg hx0) (sum_normalizedWeights x) (by nlinarith) hε1 hratio hr
      refine ⟨hex, fun φ hφ => (h φ hφ).2.trans ?_⟩
      -- `(1 + η)² - 1 ≤ τ ≤ C (log n)^{2C} / √n`
      have h1 : (1 + η) ^ 2 - 1 ≤ τ := by nlinarith
      refine h1.trans ?_
      have hl2 : Real.log 2 ≤ Real.log n :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
      have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hsq : Real.sqrt n ≤ Real.sqrt N₁ :=
        Real.sqrt_le_sqrt (by exact_mod_cast hnN.le)
      have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
      rw [hτ]
      apply div_le_div₀ (by positivity) _ hsqn hsq
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hl20.le hl2 (by positivity)) hC.le
    refine lt_of_lt_of_le ?_ (hPE.trans (measure_mono hEsub))
    -- `1 - exp(-ν (log n)²) < m^{N₁²} ≤ m^{n²}`
    have hlog : Real.log n ≤ Real.log N₁ := Real.log_le_log hnpos (by exact_mod_cast hnN.le)
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hnR
    have h1 : 1 - Real.exp (-ν * Real.log n ^ 2) ≤ ν * Real.log n ^ 2 := by
      have := Real.add_one_le_exp (-ν * Real.log n ^ 2)
      linarith
    have h2 : ν * Real.log n ^ 2 ≤ m ^ (N₁ * N₁) / 2 := by
      calc ν * Real.log n ^ 2 ≤ m ^ (N₁ * N₁) / (2 * Real.log N₁ ^ 2) * Real.log N₁ ^ 2 :=
            mul_le_mul hνm (by nlinarith) (by positivity) (by positivity)
        _ = m ^ (N₁ * N₁) / 2 := by field_simp
    have h3 : m ^ (N₁ * N₁) ≤ m ^ (n * n) :=
      pow_le_pow_of_le_one hm0.le hm1 (Nat.mul_le_mul hnN.le hnN.le)
    have h4 : 1 - Real.exp (-ν * Real.log n ^ 2) < m ^ (n * n) := by
      have : 0 < m ^ (N₁ * N₁) := by positivity
      linarith
    rw [show μ (Set.Icc a (a * (1 + η))) = ENNReal.ofReal m from
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm, ← ENNReal.ofReal_pow hm0.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h4
  · -- large `n`: the good event
    obtain ⟨hn3, hl4, hrL, hE3, hE4, hE5, hE6⟩ := hN n (le_trans (le_max_left _ _) hnN)
    set ℓ := Real.log n with hℓ
    set L := ℓ ^ (2 * C₀) with hLdef
    set Δ := L * ℓ * Real.sqrt n with hΔdef
    set mL := ∫ y, clip L y ∂μ with hmL
    have hmL : c₀ * q ≤ mL := integral_clip_ge hc₀ hrL
    have hℓ0 : 0 < ℓ := by linarith
    have hΔ0 : 0 ≤ Δ := mul_nonneg (mul_nonneg (Real.rpow_nonneg hℓ0.le _) hℓ0.le)
      (Real.sqrt_nonneg _)
    have hbad := measure_not_good_lt (μ := μ) (c₀ := c₀) hμ0 hC₀ htail hl4 hE5 hE6 rowOff colOff
      (r := n - 1) (by omega) (by omega) card_rowOff card_colOff
    have hGsub : {x | Good n L Δ mL q c₀ rowOff colOff (n - 1) x} ⊆
        {x | ∀ r > 0, (∃ φ, IsFixationFunction r (normalizedWeights x) φ) ∧
          ∀ φ, IsFixationFunction r (normalizedWeights x) φ →
            |(∑ v, φ {v}) / n - moranFixation r n 1| ≤
              C * Real.log n ^ (C + C * 1) / Real.sqrt n} := by
      intro x hx r hr
      obtain ⟨hx01, hrows, hcols, hcuts⟩ := hx
      have hx0 : ∀ c, 0 ≤ x c := fun c => (hx01 c).1
      have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by
        rw [Nat.cast_sub (by omega)]
        simp
      have hrow' : ∀ i, |∑ k ∈ univ.erase i, x (i, k) - (n - 1) * mL| ≤ Δ := fun i => by
        have := hrows i
        rw [rowOff, sum_map, hn1] at this
        exact this.le
      have hcol' : ∀ j, |∑ k ∈ univ.erase j, x (k, j) - (n - 1) * mL| ≤ Δ := fun j => by
        have := hcols j
        rw [colOff, sum_map, hn1] at this
        exact this.le
      have hcut' : ∀ S : Finset (Fin n), S ≠ ∅ → S ≠ univ →
          γ * (#S * #Sᶜ) ≤ ∑ i ∈ Sᶜ, ∑ j ∈ S, x (i, j) := fun S hS0 hSU =>
        cut_of_good hc₀ hx0 (hcuts S hS0 hSU)
      have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      have hM : 0 < (n - 1) * mL :=
        mul_pos (by linarith) (lt_of_lt_of_le (mul_pos hc₀ hq) hmL)
      have hΔM : Δ ≤ (n - 1) * mL / 2 := by
        have : (n - 1) * (c₀ * q) ≤ (n - 1) * mL := mul_le_mul_of_nonneg_left hmL (by linarith)
        linarith
      have hratio : ∀ S : Finset (Fin n), S ≠ ∅ → S ≠ univ →
          |outWeight (normalizedWeights x) S / inWeight (normalizedWeights x) S - 1| ≤
            12 * Δ / (γ * n) := fun S hS0 hSU =>
        abs_ratio_sub_one_le_normalized hx0 hM hΔ0 hΔM hγ hrow' hcol' hcut' hS0 hSU
      have hε0 : 0 ≤ 12 * Δ / (γ * n) := div_nonneg (mul_nonneg (by norm_num) hΔ0)
        (mul_nonneg hγ.le hnpos.le)
      obtain ⟨hex, h⟩ := robust_isothermal_theorem (N := n) (by omega)
        (normalizedWeights_nonneg hx0) (sum_normalizedWeights x) hε0 hE4 hratio hr
      exact ⟨hex, fun φ hφ => (h φ hφ).2.trans (ratio_le_bound (by linarith) hγ hC1 hC2)⟩
    have hνℓ : 0 ≤ ν * ℓ ^ 2 := mul_nonneg hν0.le (sq_nonneg ℓ)
    refine lt_measure_of_compl_lt hGsub (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by linarith)) ?_
    refine lt_of_lt_of_le hbad (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have := mul_le_mul_of_nonneg_right hν14 (sq_nonneg ℓ)
    linarith

/-- **Universality of Moran fixation on random graphs, unnormalized weights.** Let `μ` be a
probability measure on `ℝ` with `μ((-∞, 0)) = 0` and `μ((0, ∞)) > 0`, whose tail satisfies
`μ((x, ∞)) ≤ C₀ e^{-x^{1/C₀}}` for every `x > 0`, for some `C₀ > 0`. For each `n ≥ 1` let the
weights `w_ij = x_ij`, for `i, j ∈ {0, …, n - 1}`, be independent with law `μ`, unnormalized, and
let the Moran process choose the edge `(i, j)` with probability `w_ij r_i / ∑_{k,l} w_kl r_k`, where
`r_i` is the fitness of `i` (`IsEdgeFixationFunction`). Then there are `C, ξ, ν > 0`, independent of
`n`, such that for every `n ≥ 1`, with probability greater than `1 - exp(-ν (log n)^{1 + ξ})`, for
every mutant fitness `r > 0` the absorption equations have a solution, and every solution `φ`
satisfies `|(1 / n) ∑_v φ {v} - ρ_n(r)| ≤ C (log n)^{C + C ξ} / √n`, where
`ρ_n(r) = (1 - r⁻¹) / (1 - r⁻ⁿ)`, with `ρ_n(1) = 1 / n`, is the fixation probability of a single
mutant in a well-mixed population (`moranFixation r n 1`).

Source's version: Adlam and Nowak state the bound for these graphs, with probability greater than
`1 - exp(-ν (log n)^{1 + ξ})`, for a mutant placed at a uniformly random vertex (Theorem 4.2); its
proof, like that of Theorem 2.1, works with events of high probability, which Remark 2.3 defines
for `n ≥ n₀(ν, ξ)`. The statement for every `n ≥ 1` and the existence of a solution are derived
here.

Source: B. Adlam and M. A. Nowak, "Universality of fixation probabilities in randomly structured
populations", Sci. Rep. 4 (2014) 6692, Supplementary Information, Section 4, Definition 4.1 and
Theorem 4.2 (the version read: the Supplementary Information file of the published article). -/
theorem universality_unnormalized (hμ0 : μ (Set.Iio 0) = 0) (hμp : 0 < μ (Set.Ioi 0)) {C₀ : ℝ}
    (hC₀ : 0 < C₀)
    (htail : ∀ x > 0, μ (Set.Ioi x) ≤ ENNReal.ofReal (C₀ * Real.exp (-x ^ (1 / C₀)))) :
    ∃ C ξ ν : ℝ, 0 < C ∧ 0 < ξ ∧ 0 < ν ∧ ∀ n : ℕ, 0 < n →
      ENNReal.ofReal (1 - Real.exp (-ν * Real.log n ^ (1 + ξ))) <
        (Measure.pi fun _ : Fin n × Fin n => μ)
          {x | ∀ r > 0, (∃ φ, IsEdgeFixationFunction r (Matrix.of fun i j => x (i, j)) φ) ∧
            ∀ φ, IsEdgeFixationFunction r (Matrix.of fun i j => x (i, j)) φ →
              |(∑ v, φ {v}) / n - moranFixation r n 1| ≤
                C * Real.log n ^ (C + C * ξ) / Real.sqrt n} := by
  classical
  -- the constants
  obtain ⟨c₀, hc₀, hc₀pos⟩ := exists_pos_measure_Icc hμp (κ := 2) (by norm_num)
  set q := (μ (Set.Ici c₀)).toReal with hqdef
  have hq : 0 < q := ENNReal.toReal_pos
    (lt_of_lt_of_le hc₀pos (measure_mono Set.Icc_subset_Ici_self)).ne' (measure_ne_top _ _)
  set γ := c₀ * q / 2 with hγdef
  have hγ : 0 < γ := by positivity
  set C := max (12 / γ) (C₀ + 1 / 2) with hCdef
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hC1 : 12 / γ ≤ C := le_max_left _ _
  have hC2 : 2 * C₀ + 1 ≤ C + C * 1 := by linarith [le_max_right (12 / γ) (C₀ + 1 / 2)]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (eventually_large hC₀ hq hγ (by positivity : 0 < c₀ * q))
  set N₁ := max N 3 with hN₁
  have hN₁3 : 3 ≤ N₁ := le_max_right _ _
  have hN₁R : (3 : ℝ) ≤ N₁ := by exact_mod_cast hN₁3
  have hlogN₁ : 0 < Real.log N₁ := Real.log_pos (by linarith)
  -- the event for small `n`
  set τ := C * Real.log 2 ^ (C + C * 1) / Real.sqrt N₁ with hτ
  have hτ0 : 0 < τ := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 < Real.sqrt N₁ := Real.sqrt_pos.mpr (by linarith)
    positivity
  set η := min (1 / 4) (τ / 3) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη14 : η ≤ 1 / 4 := min_le_left _ _
  have hητ : η ≤ τ / 3 := min_le_right _ _
  obtain ⟨a, ha, hapos⟩ := exists_pos_measure_Icc hμp (κ := 1 + η) (by linarith)
  set m := (μ (Set.Icc a (a * (1 + η)))).toReal with hm
  have hm0 : 0 < m := ENNReal.toReal_pos hapos.ne' (measure_ne_top _ _)
  have hm1 : m ≤ 1 := by
    have := prob_le_one (μ := μ) (s := Set.Icc a (a * (1 + η)))
    rw [hm]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
  set ν := min (1 / 4) (m ^ (N₁ * N₁) / (2 * Real.log N₁ ^ 2)) with hν
  have hν0 : 0 < ν := lt_min (by norm_num) (by positivity)
  have hν14 : ν ≤ 1 / 4 := min_le_left _ _
  have hνm : ν ≤ m ^ (N₁ * N₁) / (2 * Real.log N₁ ^ 2) := min_le_right _ _
  have hD : μ (Set.Icc a (a * (1 + η))) ≤ μ (Set.Ici 0) := prob_le_one.trans (by
    rw [← Set.compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, hμ0, tsub_zero])
  refine ⟨C, 1, ν, hC, one_pos, hν0, fun n hn => ?_⟩
  set P := Measure.pi fun _ : Fin n × Fin n => μ
  have hpow : Real.log n ^ ((1 : ℝ) + 1) = Real.log n ^ 2 := by
    rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [hpow]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · -- `n = 1`: nonnegative weights, an event of probability `1`
    obtain rfl : n = 1 := by omega
    set G := {x : Fin 1 × Fin 1 → ℝ | ∀ c, 0 ≤ x c}
    have hG : P Gᶜ = 0 := by
      have : Gᶜ ⊆ ⋃ c : Fin 1 × Fin 1, {x : Fin 1 × Fin 1 → ℝ | x c ∈ Set.Iio 0} := by
        intro x hx
        simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hx
        obtain ⟨c, hc⟩ := hx
        exact Set.mem_iUnion.mpr ⟨c, hc⟩
      exact measure_mono_null this (measure_iUnion_null fun c => by
        rw [measure_preimage_eval measurableSet_Iio c]
        exact hμ0)
    have hGsub : G ⊆ {x : Fin 1 × Fin 1 → ℝ | ∀ r > 0,
        (∃ φ, IsEdgeFixationFunction r (Matrix.of fun i j => x (i, j)) φ) ∧
          ∀ φ, IsEdgeFixationFunction r (Matrix.of fun i j => x (i, j)) φ →
            |(∑ v, φ {v}) / (1 : ℕ) - moranFixation r (1 : ℕ) 1| ≤
              C * Real.log (1 : ℕ) ^ (C + C * 1) / Real.sqrt (1 : ℕ)} := by
      intro x hx r hr
      obtain ⟨hex, h⟩ := robust_isothermal_theorem_edge (N := 1) one_pos
        (fun i j => hx (i, j)) le_rfl one_pos
        (fun S hS0 hSU => absurd (not_transient_one hS0) hSU) hr
      refine ⟨hex, fun φ hφ => ?_⟩
      have := (h φ hφ).2
      rw [Nat.cast_one, Real.log_one, Real.zero_rpow (by linarith), mul_zero, zero_div]
      simpa using this
    have := lt_measure_of_compl_lt (P := P) hGsub (y := 1 / 2) (by norm_num) (by norm_num)
      (by rw [hG]; norm_num)
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) this
    rw [Nat.cast_one, Real.log_one, show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero, Real.exp_zero]
    norm_num
  rcases Nat.lt_or_ge n N₁ with hnN | hnN
  · -- small `n`: weights off the diagonal between `a` and `a (1 + η)`
    set E := {x : Fin n × Fin n → ℝ | ∀ c : Fin n × Fin n,
      (c.1 ≠ c.2 → x c ∈ Set.Icc a (a * (1 + η))) ∧ (c.1 = c.2 → x c ∈ Set.Ici 0)}
    have hPE : μ (Set.Icc a (a * (1 + η))) ^ (n * n) ≤ P E := measure_pi_box_ge (μ := μ) hD n
    have hEsub : E ⊆ {x | ∀ r > 0,
        (∃ φ, IsEdgeFixationFunction r (Matrix.of fun i j => x (i, j)) φ) ∧
        ∀ φ, IsEdgeFixationFunction r (Matrix.of fun i j => x (i, j)) φ →
          |(∑ v, φ {v}) / n - moranFixation r n 1| ≤
            C * Real.log n ^ (C + C * 1) / Real.sqrt n} := by
      intro x hx r hr
      have hx0 : ∀ c, 0 ≤ x c := fun c => by
        by_cases hc : c.1 = c.2
        · exact (hx c).2 hc
        · exact ha.le.trans ((hx c).1 hc).1
      have hratio : ∀ S : Finset (Fin n), S ≠ ∅ → S ≠ univ →
          |outWeight (Matrix.of fun i j => x (i, j)) S /
            inWeight (Matrix.of fun i j => x (i, j)) S - 1| ≤ (1 + η) - 1 := fun S hS0 hSU =>
        abs_ratio_sub_one_le_of_bounds (b := a) (κ := 1 + η) ha (by linarith)
          (fun i j hij => (hx (i, j)).1 hij) hS0 hSU
      obtain ⟨hex, h⟩ := robust_isothermal_theorem_edge (N := n) (by omega)
        (fun i j => hx0 (i, j)) (by linarith) (by linarith) hratio hr
      refine ⟨hex, fun φ hφ => (h φ hφ).2.trans ?_⟩
      have h1 : (1 + η) - 1 ≤ τ := by linarith
      refine h1.trans ?_
      have hl2 : Real.log 2 ≤ Real.log n :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
      have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hsq : Real.sqrt n ≤ Real.sqrt N₁ :=
        Real.sqrt_le_sqrt (by exact_mod_cast hnN.le)
      have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
      rw [hτ]
      apply div_le_div₀ (by positivity) _ hsqn hsq
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hl20.le hl2 (by positivity)) hC.le
    refine lt_of_lt_of_le ?_ (hPE.trans (measure_mono hEsub))
    have hlog : Real.log n ≤ Real.log N₁ := Real.log_le_log hnpos (by exact_mod_cast hnN.le)
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hnR
    have h1 : 1 - Real.exp (-ν * Real.log n ^ 2) ≤ ν * Real.log n ^ 2 := by
      have := Real.add_one_le_exp (-ν * Real.log n ^ 2)
      linarith
    have h2 : ν * Real.log n ^ 2 ≤ m ^ (N₁ * N₁) / 2 := by
      calc ν * Real.log n ^ 2 ≤ m ^ (N₁ * N₁) / (2 * Real.log N₁ ^ 2) * Real.log N₁ ^ 2 :=
            mul_le_mul hνm (by nlinarith) (by positivity) (by positivity)
        _ = m ^ (N₁ * N₁) / 2 := by field_simp
    have h3 : m ^ (N₁ * N₁) ≤ m ^ (n * n) :=
      pow_le_pow_of_le_one hm0.le hm1 (Nat.mul_le_mul hnN.le hnN.le)
    have h4 : 1 - Real.exp (-ν * Real.log n ^ 2) < m ^ (n * n) := by
      have : 0 < m ^ (N₁ * N₁) := by positivity
      linarith
    rw [show μ (Set.Icc a (a * (1 + η))) = ENNReal.ofReal m from
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm, ← ENNReal.ofReal_pow hm0.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h4
  · -- large `n`: the good event
    obtain ⟨hn3, hl4, hrL, hE3, hE4, hE5, hE6⟩ := hN n (le_trans (le_max_left _ _) hnN)
    set ℓ := Real.log n with hℓ
    set L := ℓ ^ (2 * C₀) with hLdef
    set Δ := L * ℓ * Real.sqrt n with hΔdef
    set mL := ∫ y, clip L y ∂μ with hmL
    have hℓ0 : 0 < ℓ := by linarith
    have hΔ0 : 0 ≤ Δ := mul_nonneg (mul_nonneg (Real.rpow_nonneg hℓ0.le _) hℓ0.le)
      (Real.sqrt_nonneg _)
    have hbad := measure_not_good_lt (μ := μ) (c₀ := c₀) hμ0 hC₀ htail hl4 hE5 hE6 rowAll colAll
      (r := n) (by omega) le_rfl card_rowAll card_colAll
    have hGsub : {x | Good n L Δ mL q c₀ rowAll colAll n x} ⊆
        {x | ∀ r > 0, (∃ φ, IsEdgeFixationFunction r (Matrix.of fun i j => x (i, j)) φ) ∧
          ∀ φ, IsEdgeFixationFunction r (Matrix.of fun i j => x (i, j)) φ →
            |(∑ v, φ {v}) / n - moranFixation r n 1| ≤
              C * Real.log n ^ (C + C * 1) / Real.sqrt n} := by
      intro x hx r hr
      obtain ⟨hx01, hrows, hcols, hcuts⟩ := hx
      have hx0 : ∀ c, 0 ≤ x c := fun c => (hx01 c).1
      have hrow' : ∀ i, |∑ k, x (i, k) - n * mL| ≤ Δ := fun i => by
        have := hrows i
        rw [rowAll, sum_map] at this
        exact this.le
      have hcol' : ∀ j, |∑ k, x (k, j) - n * mL| ≤ Δ := fun j => by
        have := hcols j
        rw [colAll, sum_map] at this
        exact this.le
      have hcut' : ∀ S : Finset (Fin n), S ≠ ∅ → S ≠ univ →
          γ * (#S * #Sᶜ) ≤ ∑ i ∈ Sᶜ, ∑ j ∈ S, x (i, j) := fun S hS0 hSU =>
        cut_of_good hc₀ hx0 (hcuts S hS0 hSU)
      have hratio : ∀ S : Finset (Fin n), S ≠ ∅ → S ≠ univ →
          |outWeight (Matrix.of fun i j => x (i, j)) S /
            inWeight (Matrix.of fun i j => x (i, j)) S - 1| ≤ 12 * Δ / (γ * n) :=
        fun S hS0 hSU => (abs_ratio_sub_one_le_raw hγ hrow' hcol' hcut' hS0 hSU).trans
          (div_le_div_of_nonneg_right (by linarith) (mul_nonneg hγ.le hnpos.le))
      have hε0 : 0 ≤ 12 * Δ / (γ * n) := div_nonneg (mul_nonneg (by norm_num) hΔ0)
        (mul_nonneg hγ.le hnpos.le)
      obtain ⟨hex, h⟩ := robust_isothermal_theorem_edge (N := n) (by omega)
        (fun i j => hx0 (i, j)) hε0 hE4 hratio hr
      exact ⟨hex, fun φ hφ => (h φ hφ).2.trans (ratio_le_bound (by linarith) hγ hC1 hC2)⟩
    have hνℓ : 0 ≤ ν * ℓ ^ 2 := mul_nonneg hν0.le (sq_nonneg ℓ)
    refine lt_measure_of_compl_lt hGsub (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by linarith)) ?_
    refine lt_of_lt_of_le hbad (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have := mul_le_mul_of_nonneg_right hν14 (sq_nonneg ℓ)
    linarith

end Assembly

end Domains.Biology.Ecology.MoranRandomGraphs
