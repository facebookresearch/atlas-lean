/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import MathlibExt.Probability.Statistics.GaussianGraphicalModel
public import Domains.Biology.StatisticalGenetics.LDScore
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Effective numbers of genes and of experiments coincide

For a doubly standardized gene-by-experiment expression matrix, the mean squared
off-diagonal entries of the gene-gene and experiment-experiment sample correlation
matrices satisfy Eq. (6) of Cosgrove-Gardner-Kolaczyk, so the effective number of
genes equals the effective number of experiments.

This module defines `DoublyStandardized`, the mean squared off-diagonal entries
`alphahatSq` and `chatSq`, and the effective numbers `pEff` and `nEff`, and proves
`effectiveNumbers_coincide`: both Eq. (6) and the coincidence of the effective numbers.

Sources: E. J. Cosgrove, T. S. Gardner and E. D. Kolaczyk, "On the choice and
number of microarrays for transcriptional regulatory network inference", BMC
Bioinformatics 11 (2010), 454, Eq. (6),
https://doi.org/10.1186/1471-2105-11-454; B. Efron, "Are a set of microarrays
independent of each other?", Annals of Applied Statistics 3(3) (2009), 922-942,
Theorem 1, https://doi.org/10.1214/09-AOAS236.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.EffectiveNumbersCoincideWanted

open MathlibExt.Probability.Statistics.GaussianGraphicalModel (sampleCov)
open MathlibExt.Biology.StatisticalGenetics.LDScore (IsStandardized)

/-- A `p × n` gene-by-experiment expression matrix is doubly standardized when every
row (gene) has mean `0` and variance `1` with divisor `n`, and every column
(experiment) has mean `0` and variance `1` with divisor `p`: both `X` and `Xᵀ` are
standardized (`IsStandardized`). The variance conditions are unfolded:
`(1 / p) * ∑ i, (X i j) ^ 2 = 1` is stated as `∑ i, (X i j) ^ 2 = p`, and likewise for
rows. -/
def DoublyStandardized {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ) : Prop :=
  IsStandardized X ∧ IsStandardized X.transpose

/-- `α̂²`, the mean of the squared off-diagonal entries of the gene-gene matrix
`Σ̂ = (1 / n) X Xᵀ`, over the `p * (p - 1)` off-diagonal index pairs. `Σ̂` is the sample
second-moment matrix (`sampleCov`) of the `n` experiment vectors: the sample gene-gene
correlation matrix when `X` is doubly standardized, and only the uncentred second-moment
matrix otherwise. -/
noncomputable def alphahatSq {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ) : ℝ :=
  ((p : ℝ) * ((p : ℝ) - 1))⁻¹ *
    ∑ x ∈ (Finset.univ : Finset (Fin p)).offDiag, (sampleCov (fun j i => X i j) x.1 x.2) ^ 2

/-- `ĉ²`, the mean of the squared off-diagonal entries of the experiment-experiment matrix
`Δ̂ = (1 / p) Xᵀ X`, over the `n * (n - 1)` off-diagonal index pairs. `Δ̂` is the sample
second-moment matrix (`sampleCov`) of the `p` gene vectors: the sample
experiment-experiment correlation matrix when `X` is doubly standardized, and only the
uncentred second-moment matrix otherwise. -/
noncomputable def chatSq {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ) : ℝ :=
  ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
    ∑ x ∈ (Finset.univ : Finset (Fin n)).offDiag, (sampleCov (fun i j => X i j) x.1 x.2) ^ 2

/-- The effective number of genes `p̂_eff = p / (1 + (p - 1) α̂²)`. -/
noncomputable def pEff {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ) : ℝ :=
  (p : ℝ) / (1 + ((p : ℝ) - 1) * alphahatSq X)

/-- The effective number of experiments `n̂_eff = n / (1 + (n - 1) ĉ²)`. -/
noncomputable def nEff {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ) : ℝ :=
  (n : ℝ) / (1 + ((n : ℝ) - 1) * chatSq X)

/-- Entries of the sample second-moment matrix. -/
private theorem sampleCov_apply {ι : Type*} {m : ℕ} (x : Fin m → ι → ℝ)
    (a b : ι) : sampleCov x a b = (m : ℝ)⁻¹ * ∑ s, x s a * x s b := by
  simp only [sampleCov, Matrix.smul_apply, smul_eq_mul]
  have h1 : ((∑ s, Matrix.vecMulVec (x s) (x s)) a)
      = (∑ s, Matrix.vecMulVec (x s) (x s) a) := Finset.sum_apply a Finset.univ _
  rw [h1]
  have h2 : ((∑ s, Matrix.vecMulVec (x s) (x s) a) b)
      = (∑ s, Matrix.vecMulVec (x s) (x s) a b) := Finset.sum_apply b Finset.univ _
  rw [h2]
  simp only [Matrix.vecMulVec_apply]

/-- The gene-gene matrix has unit diagonal for doubly standardized data. -/
private theorem diag_gene {p n : ℕ} (hn : 2 ≤ n) (X : Matrix (Fin p) (Fin n) ℝ)
    (hX : DoublyStandardized X) (a : Fin p) :
    sampleCov (fun j i => X i j) a a = 1 := by
  have hn0 : n ≠ 0 := by omega
  have h := hX.2.ldCorr_self hn0 a
  rw [sampleCov_apply]
  unfold MathlibExt.Biology.StatisticalGenetics.LDScore.ldCorr at h
  simp only [Matrix.transpose_apply, div_eq_inv_mul] at h
  exact h

/-- The experiment-experiment matrix has unit diagonal for doubly standardized data. -/
private theorem diag_exp {p n : ℕ} (hp : 2 ≤ p) (X : Matrix (Fin p) (Fin n) ℝ)
    (hX : DoublyStandardized X) (j : Fin n) :
    sampleCov (fun i j => X i j) j j = 1 := by
  have hp0 : p ≠ 0 := by omega
  have h := hX.1.ldCorr_self hp0 j
  rw [sampleCov_apply]
  unfold MathlibExt.Biology.StatisticalGenetics.LDScore.ldCorr at h
  rw [div_eq_inv_mul] at h
  exact h

/-- Both double sums of squared unnormalized covariances expand to the same quadruple sum. -/
private theorem key_identity {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ) :
    (∑ a, ∑ b, (∑ j, X a j * X b j) ^ 2)
      = (∑ j, ∑ j', (∑ i, X i j * X i j') ^ 2) := by
  have expand : ∀ a b : Fin p, (∑ j, X a j * X b j) ^ 2
      = ∑ j, ∑ j', X a j * X b j * X a j' * X b j' := by
    intro a b
    rw [pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
  have expand' : ∀ j j' : Fin n, (∑ i, X i j * X i j') ^ 2
      = ∑ a, ∑ b, X a j * X b j * X a j' * X b j' := by
    intro j j'
    rw [pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hexpandL : (∑ a, ∑ b, (∑ j, X a j * X b j) ^ 2)
      = (∑ a, ∑ b, ∑ j, ∑ j', X a j * X b j * X a j' * X b j') :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => expand a b
  have hexpandR : (∑ j, ∑ j', (∑ i, X i j * X i j') ^ 2)
      = (∑ j, ∑ j', ∑ a, ∑ b, X a j * X b j * X a j' * X b j') :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => expand' j j'
  rw [hexpandL, hexpandR]
  calc (∑ a : Fin p, ∑ b : Fin p, ∑ j : Fin n, ∑ j' : Fin n,
          X a j * X b j * X a j' * X b j')
      = (∑ a : Fin p, ∑ j : Fin n, ∑ b : Fin p, ∑ j' : Fin n,
          X a j * X b j * X a j' * X b j') :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = (∑ a : Fin p, ∑ j : Fin n, ∑ j' : Fin n, ∑ b : Fin p,
          X a j * X b j * X a j' * X b j') :=
        Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = (∑ j : Fin n, ∑ a : Fin p, ∑ j' : Fin n, ∑ b : Fin p,
          X a j * X b j * X a j' * X b j') := Finset.sum_comm
    _ = (∑ j : Fin n, ∑ j' : Fin n, ∑ a : Fin p, ∑ b : Fin p,
          X a j * X b j * X a j' * X b j') :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm

/-- The gene-gene sum of squares, scaled by the number of experiments. -/
private theorem scale_gene {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ) :
    (∑ a, ∑ b, (sampleCov (fun j i => X i j) a b) ^ 2)
      = ((n : ℝ)⁻¹) ^ 2 * (∑ a, ∑ b, (∑ j, X a j * X b j) ^ 2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [sampleCov_apply]
  have hsame : (∑ s, X a s * X b s) = (∑ j, X a j * X b j) := rfl
  rw [hsame]
  ring

/-- The experiment-experiment sum of squares, scaled by the number of genes. -/
private theorem scale_exp {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ) :
    (∑ j, ∑ j', (sampleCov (fun i j => X i j) j j') ^ 2)
      = ((p : ℝ)⁻¹) ^ 2 * (∑ j, ∑ j', (∑ i, X i j * X i j') ^ 2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  simp only [sampleCov_apply]
  have hsame : (∑ s, X s j * X s j') = (∑ i, X i j * X i j') := rfl
  rw [hsame]
  ring

/-- The sum of squared entries of a matrix with unit diagonal splits into the off-diagonal
sum plus the dimension. -/
private theorem diag_add_offDiag {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hdiag : ∀ a, M a a = 1) :
    (∑ a, ∑ b, M a b ^ 2)
      = (∑ x ∈ (Finset.univ : Finset (Fin m)).offDiag, M x.1 x.2 ^ 2) + (m : ℝ) := by
  have hdecomp : (∑ a, ∑ b, M a b ^ 2)
      = (∑ x ∈ (Finset.univ : Finset (Fin m)).diag, M x.1 x.2 ^ 2)
        + (∑ x ∈ (Finset.univ : Finset (Fin m)).offDiag, M x.1 x.2 ^ 2) := by
    have h : (∑ x ∈ (Finset.univ : Finset (Fin m)).diag
          ∪ (Finset.univ : Finset (Fin m)).offDiag, M x.1 x.2 ^ 2)
        = (∑ x ∈ (Finset.univ : Finset (Fin m)).diag, M x.1 x.2 ^ 2)
          + (∑ x ∈ (Finset.univ : Finset (Fin m)).offDiag, M x.1 x.2 ^ 2) :=
      Finset.sum_union (Finset.disjoint_diag_offDiag _)
    rw [Finset.diag_union_offDiag] at h
    rw [Finset.sum_product] at h
    exact h
  have hdiag_sum : (∑ x ∈ (Finset.univ : Finset (Fin m)).diag, M x.1 x.2 ^ 2)
      = (m : ℝ) := by
    simp only [Finset.diag, Finset.sum_map]
    trans ∑ _x : Fin m, (1 : ℝ)
    · refine Finset.sum_congr rfl fun x _ => ?_
      change M x x ^ 2 = 1
      rw [hdiag]
      simp
    · simp
  rw [hdecomp, hdiag_sum]
  exact add_comm _ _

/-- **Effective numbers of genes and of experiments coincide (Eq. (6)).**
For a doubly standardized `p × n` expression matrix with `p, n ≥ 2`, the mean
squared off-diagonal entries satisfy
`α̂² = (p * (1 + ĉ² * (n - 1)) - n) / (n * (p - 1))`, hence the effective number
of genes equals the effective number of experiments, `p̂_eff = n̂_eff`.
The variance conditions of `DoublyStandardized` give both correlation matrices
unit diagonal, as the source notes. The source's matrix-normal-model remarks on
`Var Δ̂ⱼⱼ'` and `Var Σ̂ᵢᵢ'` are context and are not stated here.

Sources: E. J. Cosgrove, T. S. Gardner and E. D. Kolaczyk, "On the choice and
number of microarrays for transcriptional regulatory network inference", BMC
Bioinformatics 11 (2010), 454, Eq. (6),
https://doi.org/10.1186/1471-2105-11-454; B. Efron, "Are a set of microarrays
independent of each other?", Annals of Applied Statistics 3(3) (2009), 922-942,
Theorem 1, https://doi.org/10.1214/09-AOAS236. -/
public theorem effectiveNumbers_coincide (p n : ℕ) (hp : 2 ≤ p) (hn : 2 ≤ n)
    (X : Matrix (Fin p) (Fin n) ℝ) (hX : DoublyStandardized X) :
    alphahatSq X = ((p : ℝ) * (1 + chatSq X * ((n : ℝ) - 1)) - (n : ℝ)) /
        ((n : ℝ) * ((p : ℝ) - 1)) ∧
      pEff X = nEff X
    := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < (p : ℝ) := by
      have h' : ((1 : ℕ) : ℝ) < ((p : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
      simpa using h'
    have h' : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    exact ne_of_gt h'
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < (n : ℝ) := by
      have h' : ((1 : ℕ) : ℝ) < ((n : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
      simpa using h'
    have h' : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    exact ne_of_gt h'
  have hpp1 : (p : ℝ) * ((p : ℝ) - 1) ≠ 0 := mul_ne_zero hp0 hp1
  have hnn1 : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := mul_ne_zero hn0 hn1
  have hS := diag_add_offDiag (sampleCov (fun j i => X i j)) (diag_gene hn X hX)
  have hD := diag_add_offDiag (sampleCov (fun i j => X i j)) (diag_exp hp X hX)
  have hoffS : (∑ x ∈ (Finset.univ : Finset (Fin p)).offDiag,
        (sampleCov (fun j i => X i j) x.1 x.2) ^ 2)
      = (∑ a, ∑ b, (sampleCov (fun j i => X i j) a b) ^ 2) - (p : ℝ) := by
    linarith [hS]
  have hoffD : (∑ x ∈ (Finset.univ : Finset (Fin n)).offDiag,
        (sampleCov (fun i j => X i j) x.1 x.2) ^ 2)
      = (∑ j, ∑ j', (sampleCov (fun i j => X i j) j j') ^ 2) - (n : ℝ) := by
    linarith [hD]
  have hα : alphahatSq X = ((p : ℝ) * ((p : ℝ) - 1))⁻¹
      * ((∑ a, ∑ b, (sampleCov (fun j i => X i j) a b) ^ 2) - (p : ℝ)) := by
    unfold alphahatSq
    rw [hoffS]
  have hc : chatSq X = ((n : ℝ) * ((n : ℝ) - 1))⁻¹
      * ((∑ j, ∑ j', (sampleCov (fun i j => X i j) j j') ^ 2) - (n : ℝ)) := by
    unfold chatSq
    rw [hoffD]
  have e1 : (n : ℝ) ^ 2 * ((n : ℝ)⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hn0, one_pow]
  have e2 : (p : ℝ) ^ 2 * ((p : ℝ)⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hp0, one_pow]
  have key : (n : ℝ) ^ 2 * (∑ a, ∑ b, (sampleCov (fun j i => X i j) a b) ^ 2)
      = (p : ℝ) ^ 2 * (∑ j, ∑ j', (sampleCov (fun i j => X i j) j j') ^ 2) := by
    calc (n : ℝ) ^ 2 * (∑ a, ∑ b, (sampleCov (fun j i => X i j) a b) ^ 2)
        = (∑ a, ∑ b, (∑ j, X a j * X b j) ^ 2) := by
          rw [scale_gene, ← mul_assoc, e1, one_mul]
      _ = (p : ℝ) ^ 2 * (∑ j, ∑ j', (sampleCov (fun i j => X i j) j j') ^ 2) := by
          rw [key_identity, scale_exp, ← mul_assoc, e2, one_mul]
  constructor
  · have hden : (n : ℝ) * ((p : ℝ) - 1) ≠ 0 := mul_ne_zero hn0 hp1
    have hL : ((p : ℝ) * ((p : ℝ) - 1))⁻¹
          * ((∑ a, ∑ b, (sampleCov (fun j i => X i j) a b) ^ 2) - (p : ℝ))
          * ((n : ℝ) * ((p : ℝ) - 1))
        = (n : ℝ) * ((∑ a, ∑ b, (sampleCov (fun j i => X i j) a b) ^ 2) - (p : ℝ))
          / (p : ℝ) := by
      field_simp
    have hR : (p : ℝ) * (1 + ((n : ℝ) * ((n : ℝ) - 1))⁻¹
            * ((∑ j, ∑ j', (sampleCov (fun i j => X i j) j j') ^ 2) - (n : ℝ))
            * ((n : ℝ) - 1)) - (n : ℝ)
        = (p : ℝ) + (p : ℝ)
          * ((∑ j, ∑ j', (sampleCov (fun i j => X i j) j j') ^ 2) - (n : ℝ))
          / (n : ℝ) - (n : ℝ) := by
      field_simp
    rw [hα, hc, eq_div_iff hden, hL, hR]
    field_simp
    linear_combination key
  · have hoffS_nonneg : 0 ≤ (∑ x ∈ (Finset.univ : Finset (Fin p)).offDiag,
        (sampleCov (fun j i => X i j) x.1 x.2) ^ 2) :=
      Finset.sum_nonneg fun x _ => sq_nonneg _
    have hoffD_nonneg : 0 ≤ (∑ x ∈ (Finset.univ : Finset (Fin n)).offDiag,
        (sampleCov (fun i j => X i j) x.1 x.2) ^ 2) :=
      Finset.sum_nonneg fun x _ => sq_nonneg _
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hu0 : (∑ a, ∑ b, (sampleCov (fun j i => X i j) a b) ^ 2) ≠ 0 := by
      apply ne_of_gt
      linarith [hS, hoffS_nonneg, hp_pos]
    have hv0 : (∑ j, ∑ j', (sampleCov (fun i j => X i j) j j') ^ 2) ≠ 0 := by
      apply ne_of_gt
      linarith [hD, hoffD_nonneg, hn_pos]
    have d1 : 1 + ((p : ℝ) - 1) * alphahatSq X
        = (∑ a, ∑ b, (sampleCov (fun j i => X i j) a b) ^ 2) / (p : ℝ) := by
      rw [hα]
      field_simp
      ring
    have d2 : 1 + ((n : ℝ) - 1) * chatSq X
        = (∑ j, ∑ j', (sampleCov (fun i j => X i j) j j') ^ 2) / (n : ℝ) := by
      rw [hc]
      field_simp
      ring
    have e1' : (p : ℝ) / ((∑ a, ∑ b, (sampleCov (fun j i => X i j) a b) ^ 2) / (p : ℝ))
        = (p : ℝ) ^ 2 / (∑ a, ∑ b, (sampleCov (fun j i => X i j) a b) ^ 2) := by
      field_simp
    have e2' : (n : ℝ) / ((∑ j, ∑ j', (sampleCov (fun i j => X i j) j j') ^ 2) / (n : ℝ))
        = (n : ℝ) ^ 2 / (∑ j, ∑ j', (sampleCov (fun i j => X i j) j j') ^ 2) := by
      field_simp
    unfold pEff nEff
    rw [d1, d2, e1', e2', div_eq_div_iff hu0 hv0]
    exact key.symm

end WantedExt.Biology.StatisticalGenetics.EffectiveNumbersCoincideWanted
