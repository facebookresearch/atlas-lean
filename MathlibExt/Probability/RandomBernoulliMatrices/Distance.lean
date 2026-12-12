/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomBernoulliMatrices.Basic
import Mathlib.Algebra.Order.Group.Indicator

/-!
# Invertibility via distance

Formula (3.2) of the paper (M. Rudelson and R. Vershynin, Adv. Math. 218 (2008), formula (3.2)
and Lemma 3.5) on the finite model. For a unit `x` with `‖A x‖ ≤ t / √n` and a unit vector `Y`
orthogonal to every column of `A` except column `k`, `|x k| * |⟪col_k A, Y⟫| = |⟪A x, Y⟫| ≤ t / √n`;
an incompressible `x` has at least `δ n` coordinates with `|x k| ≥ ν / √n`
(`le_ncard_of_mem_incomp`). Markov's inequality over `k` and the invariance of `bernProb`
under permutations of the columns (`wProb_comp_embedding`) give the bound.

## References

* K. Tikhomirov, *Singularity of random Bernoulli matrices*, Ann. of Math. 191 (2020),
  arXiv:1812.09016.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomBernoulliMatrices

/-- The shifted Bernoulli matrix `B + s J` of a Boolean matrix: `boolMat b + constMat s`. -/
def shiftedMat {α β : Type*} (s : ℝ) (b : α × β → Bool) : Matrix α β ℝ :=
  boolMat b + constMat s

/-- Permuting the Boolean entries of a matrix along its columns permutes the columns of the
shifted matrix. -/
private theorem shiftedMat_comp_prodCongr {n : ℕ} (s : ℝ) (b : Fin n × Fin n → Bool)
    (σ : Equiv.Perm (Fin n)) :
    shiftedMat s (b ∘ Equiv.prodCongr (Equiv.refl (Fin n)) σ) =
      (shiftedMat s b).submatrix id σ := by
  ext i j
  simp [shiftedMat, boolMat, constMat]

/-- The columns of a matrix with relabeled columns. -/
private theorem colVec_submatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n))
    (j : Fin n) : colVec (M.submatrix id σ) j = colVec M (σ j) :=
  rfl

/-- The normal to all but one column is unchanged when the columns are relabeled. -/
private theorem normalExcept_submatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    normalExcept (M.submatrix id σ) k = normalExcept M (σ k) := by
  unfold normalExcept
  congr 1
  ext v
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨σ j, σ.injective.ne hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨σ.symm j, fun h => hj ?_, ?_⟩
    · rw [← h, Equiv.apply_symm_apply]
    · ext i
      simp [colVec]

/-- A matrix applied to `x` is the combination of its columns with coefficients `x j`. -/
private theorem toEuclideanLin_eq_sum_colVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : M.toEuclideanLin x = ∑ j, x j • colVec M j := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, colVec, mul_comm]

/-- If `Y` is orthogonal to every column of `M` except column `k`, then
`⟪M x, Y⟫ = x k * ⟪col_k M, Y⟫`. -/
private theorem inner_toEuclideanLin_normalExcept {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    inner ℝ (M.toEuclideanLin x) (normalExcept M k) =
      x k * inner ℝ (colVec M k) (normalExcept M k) := by
  rw [toEuclideanLin_eq_sum_colVec, sum_inner, Finset.sum_eq_single k]
  · exact real_inner_smul_left _ _ _
  · intro j _ hj
    rw [real_inner_smul_left, (normalExcept_spec M k).2 j hj, mul_zero]
  · simp

/-- **Invertibility via distance** (formula (3.2) of the paper). For `p ∈ [0, 1]`, `δ, ν > 0`,
every shift `s` and every `t`, with `n = m + 1`, the probability that `‖(B + s J) x‖ ≤ t / √n` for
some `(δ, ν)`-incompressible unit vector `x` is at most `1 / δ` times the probability that the
last column of `B + s J` has inner product at most `t / ν` in absolute value with the unit normal
to the other columns. -/
theorem bernProb_incomp_small_image_le {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (m : ℕ) {δ ν : ℝ}
    (hδ : 0 < δ) (hν : 0 < ν) (s t : ℝ) :
    bernProb p {b : Fin (m + 1) × Fin (m + 1) → Bool |
        HasSmallImage (shiftedMat s b) (Incomp (m + 1) δ ν) (t / Real.sqrt (m + 1))} ≤
      1 / δ * bernProb p {b | |inner ℝ (colVec (shiftedMat s b) (Fin.last m))
        (normalExcept (shiftedMat s b) (Fin.last m))| ≤ t / ν} := by
  classical
  -- `E k`: the column `k` is close to the span of the other columns.
  set E : Fin (m + 1) → Set (Fin (m + 1) × Fin (m + 1) → Bool) := fun k =>
    {b | |inner ℝ (colVec (shiftedMat s b) k) (normalExcept (shiftedMat s b) k)| ≤ t / ν}
    with hE
  have hq : IsCoinVec (fun _ : Fin (m + 1) × Fin (m + 1) => p) := isCoinVec_const hp₀ hp₁
  -- Exchangeability of the columns: every `E k` has the probability of `E (Fin.last m)`.
  have hexch : ∀ k, bernProb p (E k) = bernProb p (E (Fin.last m)) := by
    intro k
    set σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap k (Fin.last m)
    set e : Fin (m + 1) × Fin (m + 1) ≃ Fin (m + 1) × Fin (m + 1) :=
      Equiv.prodCongr (Equiv.refl _) σ
    have hset : E k = {b | b ∘ e.toEmbedding ∈ E (Fin.last m)} := by
      ext b
      have hσ : σ (Fin.last m) = k := Equiv.swap_apply_right _ _
      change _ ↔ |inner ℝ (colVec (shiftedMat s (b ∘ e)) (Fin.last m))
        (normalExcept (shiftedMat s (b ∘ e)) (Fin.last m))| ≤ t / ν
      rw [shiftedMat_comp_prodCongr, normalExcept_submatrix, colVec_submatrix, hσ]
      exact Iff.rfl
    rw [hset]
    exact wProb_comp_embedding _ e.toEmbedding _
  -- `f b` counts the columns `k` with `b ∈ E k`.
  set f : (Fin (m + 1) × Fin (m + 1) → Bool) → ℝ := fun b => ∑ k, (E k).indicator 1 b with hf
  have hf0 : ∀ b, 0 ≤ f b := fun b =>
    Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => zero_le_one) b
  have hn : (0 : ℝ) < δ * (m + 1) := by positivity
  -- On the event, at least `δ n` columns are good.
  have hsub : {b : Fin (m + 1) × Fin (m + 1) → Bool |
      HasSmallImage (shiftedMat s b) (Incomp (m + 1) δ ν) (t / Real.sqrt (m + 1))} ⊆
      {b | δ * (m + 1) ≤ f b} := by
    rintro b ⟨x, hx, hxn⟩
    have hsqrt : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hgood : ∀ k, ν / Real.sqrt ((m : ℝ) + 1) ≤ |x k| → b ∈ E k := by
      intro k hk
      set M := shiftedMat s b
      have hY := (normalExcept_spec M k).1
      have h1 : |x k| * |inner ℝ (colVec M k) (normalExcept M k)| ≤ t / Real.sqrt (m + 1) := by
        rw [← abs_mul, ← inner_toEuclideanLin_normalExcept]
        calc _ ≤ ‖M.toEuclideanLin x‖ * ‖normalExcept M k‖ := abs_real_inner_le_norm _ _
          _ ≤ t / Real.sqrt (m + 1) := by rw [hY, mul_one]; exact hxn
      have h2 : ν / Real.sqrt ((m : ℝ) + 1) * |inner ℝ (colVec M k) (normalExcept M k)| ≤
          t / Real.sqrt (m + 1) :=
        le_trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _)) h1
      change |inner ℝ (colVec M k) (normalExcept M k)| ≤ t / ν
      rw [le_div_iff₀ hν]
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hsqrt] at h2
      linarith
    have hcard := le_ncard_of_mem_incomp hν.le hx
    push_cast at hcard
    calc δ * (m + 1) ≤ ({i | ν / Real.sqrt ((m : ℝ) + 1) ≤ |x i|}.ncard : ℝ) := hcard
      _ = ∑ k, if ν / Real.sqrt ((m : ℝ) + 1) ≤ |x k| then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole, ← Set.ncard_coe_finset]
        congr 2
        ext i
        simp
      _ ≤ f b := by
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs with hk
        · simp [Set.indicator_of_mem (hgood k hk)]
        · exact Set.indicator_nonneg (fun _ _ => zero_le_one) b
  -- The expectation of the count is the sum of the probabilities.
  have hexp : bernExp p f = ∑ k, bernProb p (E k) := by
    simp only [bernExp, bernProb, wExp, wProb, hf, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b ∈ E k <;> simp [hb]
  calc _ ≤ bernProb p {b | δ * (m + 1) ≤ f b} := wProb_mono hq hsub
    _ ≤ bernExp p f / (δ * (m + 1)) := wProb_le_wExp_div hq hf0 hn
    _ = (m + 1) * bernProb p (E (Fin.last m)) / (δ * (m + 1)) := by
      rw [hexp, Finset.sum_congr rfl fun k _ => hexch k]
      simp
    _ = 1 / δ * bernProb p (E (Fin.last m)) := by
      have : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp

/-- The normal to the first `m` columns depends only on those columns. -/
theorem normalExcept_last_eq {m : ℕ} (s : ℝ) {b b' : Fin (m + 1) × Fin (m + 1) → Bool}
    (h : ∀ i (j : Fin m), b (i, j.castSucc) = b' (i, j.castSucc)) :
    normalExcept (shiftedMat s b) (Fin.last m) = normalExcept (shiftedMat s b') (Fin.last m) := by
  have hcol : ∀ j, j ≠ Fin.last m → colVec (shiftedMat s b) j = colVec (shiftedMat s b') j := by
    intro j hj
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hj
    ext i
    simp [colVec, shiftedMat, boolMat, constMat, h i j']
  unfold normalExcept
  congr 1
  ext v
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, hcol j hj⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, (hcol j hj).symm⟩

end MathlibExt.Probability.RandomBernoulliMatrices
