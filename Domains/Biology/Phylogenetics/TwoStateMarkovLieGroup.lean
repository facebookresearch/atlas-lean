/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Complex.Exponential
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The Lie group structure of the two-state general Markov model

In the two-state general Markov model of sequence evolution, a transition matrix acts on column
vectors of state probabilities: `markov a b` has first column `(1 - a, a)` and second column
`(b, 1 - b)`, so each of its columns sums to `1` (`hasUnitColumns_markov`), its determinant is
`1 - a - b` (`det_markov`), and it is stochastic exactly when `a` and `b` lie in `[0, 1]`. The
binary-symmetric model is the case `a = b`. The invertible matrices whose columns sum to `1` form a
matrix group (`markovGroup`), whose elements are the matrices `markov a b` with `a + b ≠ 1`
(`mem_markovGroup_iff` and `det_markov`); those of positive determinant form the subgroup
`posMarkovGroup`, written `𝒢⁰` below. The rate matrices are `generator α β`, whose columns sum to
`0` (`generator_columns_zero`), and `perturb s` is the matrix `h_s`, of determinant `1`
(`det_perturb`).

Following Sumner:

* `connectedComponentIn_markovMatrices`: `𝒢⁰` is the connected component of the identity, and
  the group is the disjoint union of `𝒢⁰` and its image under left multiplication by the swap
  matrix, a homeomorphism;
* `markovMatricesPos_eq_range_exp`: the elements of `𝒢⁰` are exactly the exponentials of rate
  matrices;
* `lieAlgebra_two_state`: the span of the two elementary rate matrices is the space of matrices
  with zero column sums, with `[L₁, L₂] = L₁ - L₂`, and the line spanned by `L₁ - L₂` is an ideal
  of it, neither `0` nor the whole span, and its only such ideal;
* `perturb_oneParameter_subgroup`: the `h_s` form a one-parameter subgroup `ℋ` of `𝒢⁰`, normal
  in it and the kernel of the determinant, with `𝒢⁰ / ℋ` isomorphic to the positive reals;
* `factorization_two_state`: every element of `𝒢⁰` factors uniquely as a binary-symmetric
  evolution `e^{Qt}` followed by a perturbation `h_s`, and is stochastic exactly when
  `|s| ≤ (e^t - 1) / 2`.

## Implementation notes

The model's transition matrices act on the left of column vectors, so their columns sum to `1`;
`ProbabilityTheory.IsRateMatrix` uses the row convention, and
`isRateMatrix_transpose_generator` relates the two: the transpose of `generator α β` is a rate
matrix in that sense for nonnegative `α` and `β`.

The exponential is Mathlib's `NormedSpace.exp`, whose series converges here because
`generator α β` squares to a multiple of itself, which gives the closed form `exp_generator`. The
matrix norms it needs are local to that proof, so no normed structure on matrices is assumed in
any statement; for the same reason the derivative of `s ↦ h_s` at `0` is stated entrywise.

Sumner obtains the Lie algebra as the tangent space at the identity of the matrix group, from
smooth paths through the identity; here it is stated directly as the span of `L₁` and `L₂`, and no
tangent space is formed. Its ideals are stated with the bracket written out as `X * Y - Y * X`,
rather than through Mathlib's `LieRing.ofAssociativeRing` instance, which would need that instance
in every statement.

`𝒢⁰` is connected, being a connected component, and so is its image under left multiplication by
the swap matrix, a homeomorphism; `connectedComponentIn_markovMatrices` states the component and the
homeomorphism, not these two consequences.

## References

* J. G. Sumner, *Lie geometry of 2×2 Markov matrices*, Journal of Theoretical Biology 327 (2013),
  88–90, doi:10.1016/j.jtbi.2013.01.026 (not read).
* J. G. Sumner, *Lie geometry of 2x2 Markov matrices*, arXiv:1212.5311v1 (2012), Section 1; the
  version read, whose numbering the docstrings cite.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.TwoStateMarkovLieGroup

open Finset Matrix

/-- **Two-state general Markov model: a transition matrix.** For real numbers `a` and `b`, the 2×2
real matrix with first column `(1 - a, a)` and second column `(b, 1 - b)`. In the model, where `a`
and `b` lie in `[0, 1]`, its entry in row `i` and column `j` is the probability of a change from
state `j` to state `i`, so `a` is that of a change from state `0` to state `1` and `b` that of a
change from `1` to `0`.

Source: J. G. Sumner, "Lie geometry of 2×2 Markov matrices", Journal of Theoretical Biology 327
(2013), 88–90, numbering of arXiv:1212.5311v1 (the version read): Section 1, the real 2×2 Markov
matrices. -/
def markov (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 - a, b; a, 1 - b]

/-- **Two-state general Markov model: a rate matrix.** For real numbers `α` and `β`, the 2×2 real
matrix with first column `(-α, α)` and second column `(β, -β)`. In the model, for nonnegative `α`
and `β`, its entry in row `i` and column `j`, for `i ≠ j`, is the rate of a change from state `j` to
state `i`, so `α` is that of a change from state `0` to state `1` and `β` that of a change from `1`
to `0`.

Source: J. G. Sumner, "Lie geometry of 2×2 Markov matrices", Journal of Theoretical Biology 327
(2013), 88–90, numbering of arXiv:1212.5311v1 (the version read): Section 1, the matrix `Q` in the
proof of Result 1 and in Corollary 1, with `α` and `β` real. -/
def generator (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-α, β; α, -β]

/-- **Two-state general Markov model: the perturbations of the binary-symmetric model.** For a real
number `s`, the matrix `h_s`: the two-state Markov matrix with parameters `s` and `-s`, whose first
column is `(1 - s, s)` and second column `(-s, 1 + s)`.

Source: J. G. Sumner, "Lie geometry of 2×2 Markov matrices", Journal of Theoretical Biology 327
(2013), 88–90, numbering of arXiv:1212.5311v1 (the version read): Section 1, the matrix `h_s` after
Result 4. -/
def perturb (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := markov s (-s)

-- `M` has unit columns when the all-ones row vector is fixed: every column sums to `1`.
def HasUnitColumns (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop := (1 : Fin 2 → ℝ) ᵥ* M = 1

private theorem hasUnitColumns_iff {M : Matrix (Fin 2) (Fin 2) ℝ} :
    HasUnitColumns M ↔ ∀ j, ∑ i, M i j = 1 := by
  constructor
  · intro h j
    have := congrFun h j
    simpa [Matrix.vecMul, dotProduct] using this
  · intro h
    funext j
    simpa [Matrix.vecMul, dotProduct] using h j

theorem hasUnitColumns_markov (a b : ℝ) : HasUnitColumns (markov a b) := by
  rw [hasUnitColumns_iff]
  intro j
  fin_cases j <;> simp [markov]

private theorem markov_eq_of_hasUnitColumns {M : Matrix (Fin 2) (Fin 2) ℝ} (h : HasUnitColumns M) :
    M = markov (M 1 0) (M 0 1) := by
  rw [hasUnitColumns_iff] at h
  have h0 := h 0
  have h1 := h 1
  simp only [Fin.sum_univ_two] at h0 h1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [markov] <;> linarith

theorem det_markov (a b : ℝ) : (markov a b).det = 1 - a - b := by
  rw [Matrix.det_fin_two]
  simp [markov]
  ring

/-- **Two-state general Markov model: the group of its invertible transition matrices.** The
subgroup of the general linear group of real 2×2 matrices formed by those whose columns each sum to
`1`.

Source: introduced here, for the matrix group `𝒢` of J. G. Sumner, "Lie geometry of 2×2 Markov
matrices", Journal of Theoretical Biology 327 (2013), 88–90, numbering of arXiv:1212.5311v1 (the
version read): Section 1, which is defined there as the set of the two-state Markov matrices with
parameters `a` and `b` such that `a + b ≠ 1`. -/
def markovGroup : Subgroup (GL (Fin 2) ℝ) where
  carrier := {M | HasUnitColumns (M : Matrix (Fin 2) (Fin 2) ℝ)}
  one_mem' := by
    change (1 : Fin 2 → ℝ) ᵥ* ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1
    rw [Matrix.GeneralLinearGroup.coe_one, Matrix.vecMul_one]
  mul_mem' := by
    intro M N hM hN
    change (1 : Fin 2 → ℝ) ᵥ* ((M * N : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1
    rw [Matrix.GeneralLinearGroup.coe_mul, ← Matrix.vecMul_vecMul, hM, hN]
  inv_mem' := by
    intro M hM
    change (1 : Fin 2 → ℝ) ᵥ* ((M⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1
    have h : ((M * M⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      rw [mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
    calc (1 : Fin 2 → ℝ) ᵥ* ((M⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
        = ((1 : Fin 2 → ℝ) ᵥ* (M : Matrix (Fin 2) (Fin 2) ℝ)) ᵥ*
            ((M⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := by rw [hM]
      _ = (1 : Fin 2 → ℝ) ᵥ* ((M * M⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := by
          rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.vecMul_vecMul]
      _ = 1 := by rw [h, Matrix.vecMul_one]

theorem mem_markovGroup_iff {M : GL (Fin 2) ℝ} :
    M ∈ markovGroup ↔ ∃ a b, (M : Matrix (Fin 2) (Fin 2) ℝ) = markov a b := by
  constructor
  · intro h
    exact ⟨_, _, markov_eq_of_hasUnitColumns h⟩
  · rintro ⟨a, b, h⟩
    change HasUnitColumns _
    rw [h]
    exact hasUnitColumns_markov a b

private theorem HasUnitColumns.mul {M N : Matrix (Fin 2) (Fin 2) ℝ} (hM : HasUnitColumns M)
    (hN : HasUnitColumns N) : HasUnitColumns (M * N) := by
  change (1 : Fin 2 → ℝ) ᵥ* (M * N) = 1
  rw [← Matrix.vecMul_vecMul, hM, hN]

-- The swap matrix `P`, with `P * P = 1` and `det P = -1`.
def swapMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem swapMatrix_mul_self : swapMatrix * swapMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private theorem det_swapMatrix : swapMatrix.det = -1 := by
  rw [Matrix.det_fin_two]
  simp [swapMatrix]

private theorem hasUnitColumns_swapMatrix : HasUnitColumns swapMatrix := by
  rw [hasUnitColumns_iff]
  intro j
  fin_cases j <;> simp [swapMatrix]

-- The invertible two-state Markov matrices, as a set of matrices.
def markovMatrices : Set (Matrix (Fin 2) (Fin 2) ℝ) := {M | HasUnitColumns M ∧ M.det ≠ 0}

-- Those of positive determinant.
def markovMatricesPos : Set (Matrix (Fin 2) (Fin 2) ℝ) := {M | HasUnitColumns M ∧ 0 < M.det}

-- Left multiplication by the swap matrix, a homeomorphism of the space of matrices.
def swapMul : Matrix (Fin 2) (Fin 2) ℝ ≃ₜ Matrix (Fin 2) (Fin 2) ℝ where
  toFun M := swapMatrix * M
  invFun M := swapMatrix * M
  left_inv M := by change swapMatrix * (swapMatrix * M) = M
                   rw [← mul_assoc, swapMatrix_mul_self, one_mul]
  right_inv M := by change swapMatrix * (swapMatrix * M) = M
                    rw [← mul_assoc, swapMatrix_mul_self, one_mul]
  continuous_toFun := continuous_const.matrix_mul continuous_id
  continuous_invFun := continuous_const.matrix_mul continuous_id

private theorem markovMatricesPos_eq_image :
    markovMatricesPos = (fun p : ℝ × ℝ => markov p.1 p.2) '' {p : ℝ × ℝ | p.1 + p.2 < 1} := by
  ext M
  constructor
  · rintro ⟨hc, hd⟩
    refine ⟨(M 1 0, M 0 1), ?_, (markov_eq_of_hasUnitColumns hc).symm⟩
    have := markov_eq_of_hasUnitColumns hc
    rw [this, det_markov] at hd
    simp only [Set.mem_ofPred_eq]
    linarith
  · rintro ⟨p, hp, rfl⟩
    refine ⟨hasUnitColumns_markov _ _, ?_⟩
    rw [det_markov]
    simp only [Set.mem_ofPred_eq] at hp
    linarith

private theorem isPreconnected_markovMatricesPos : IsPreconnected markovMatricesPos := by
  rw [markovMatricesPos_eq_image]
  refine IsPreconnected.image ?_ _ ?_
  · refine (convex_halfSpace_lt (f := fun p : ℝ × ℝ => p.1 + p.2) ⟨?_, ?_⟩ 1).isPreconnected
    · intro x y; simp; ring
    · intro c x; simp; ring
  · exact (Continuous.matrixOf (by fun_prop)).continuousOn

private theorem markovMatricesPos_subset : markovMatricesPos ⊆ markovMatrices :=
  fun _ h => ⟨h.1, ne_of_gt h.2⟩

private theorem one_mem_markovMatricesPos : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ markovMatricesPos := by
  refine ⟨?_, ?_⟩
  · rw [hasUnitColumns_iff]
    intro j
    simp [Matrix.one_apply, Finset.sum_ite_eq']
  · simp

theorem swapMul_image_markovMatricesPos :
    swapMul '' markovMatricesPos = {M | HasUnitColumns M ∧ M.det < 0} := by
  ext M
  constructor
  · rintro ⟨N, ⟨hc, hd⟩, rfl⟩
    refine ⟨hasUnitColumns_swapMatrix.mul hc, ?_⟩
    change (swapMatrix * N).det < 0
    rw [Matrix.det_mul, det_swapMatrix]
    linarith
  · rintro ⟨hc, hd⟩
    refine ⟨swapMatrix * M, ⟨hasUnitColumns_swapMatrix.mul hc, ?_⟩, ?_⟩
    · rw [Matrix.det_mul, det_swapMatrix]
      linarith
    · change swapMatrix * (swapMatrix * M) = M
      rw [← mul_assoc, swapMatrix_mul_self, one_mul]

/-- **Two-state general Markov model: the identity component of its matrix group.** The connected
component of the identity in the group `𝒢` of invertible two-state Markov matrices is the set `𝒢⁰`
of those of positive determinant; `𝒢` is the disjoint union of `𝒢⁰` and the image of `𝒢⁰` under left
multiplication by the swap matrix `P`, whose first column is `(0, 1)` and second column `(1, 0)`;
this left multiplication is a homeomorphism of the space of matrices.

Source's version: Result 2 there states that `𝒢⁰` and `P𝒢⁰` are diffeomorphic as manifolds; here
left multiplication by `P` is a homeomorphism of the space of 2×2 real matrices carrying one onto
the other.

Source: J. G. Sumner, "Lie geometry of 2×2 Markov matrices", Journal of Theoretical Biology 327
(2013), 88–90, numbering of arXiv:1212.5311v1 (the version read): Section 1, Results 1, 2 and 3. -/
theorem connectedComponentIn_markovMatrices :
    connectedComponentIn markovMatrices 1 = markovMatricesPos ∧
      markovMatrices = markovMatricesPos ∪ swapMul '' markovMatricesPos ∧
      Disjoint markovMatricesPos (swapMul '' markovMatricesPos) := by
  have hpos : markovMatricesPos ⊆ connectedComponentIn markovMatrices 1 :=
    isPreconnected_markovMatricesPos.subset_connectedComponentIn one_mem_markovMatricesPos
      markovMatricesPos_subset
  refine ⟨Set.Subset.antisymm (fun M hM => ?_) hpos, ?_, ?_⟩
  · -- the component cannot meet the matrices of negative determinant
    have hsub : connectedComponentIn markovMatrices 1 ⊆ markovMatrices :=
      connectedComponentIn_subset _ _
    have hMm := hsub hM
    refine ⟨hMm.1, ?_⟩
    rcases lt_trichotomy M.det 0 with hneg | hzero | hpos'
    · exfalso
      have hconn : IsPreconnected (connectedComponentIn markovMatrices 1) :=
        isPreconnected_connectedComponentIn
      have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ connectedComponentIn markovMatrices 1 :=
        mem_connectedComponentIn (markovMatricesPos_subset one_mem_markovMatricesPos)
      have hcont : ContinuousOn Matrix.det (connectedComponentIn markovMatrices 1) :=
        Continuous.continuousOn (by fun_prop)
      have := hconn.intermediate_value hM hone hcont
      have h0 : (0 : ℝ) ∈ Set.Icc M.det (1 : Matrix (Fin 2) (Fin 2) ℝ).det := by
        constructor
        · exact le_of_lt hneg
        · simp
      obtain ⟨N, hN, hNdet⟩ := this h0
      exact (hsub hN).2 hNdet
    · exact absurd hzero hMm.2
    · exact hpos'
  · rw [swapMul_image_markovMatricesPos]
    ext M
    constructor
    · rintro ⟨hc, hd⟩
      rcases lt_or_gt_of_ne hd with h | h
      · exact Or.inr ⟨hc, h⟩
      · exact Or.inl ⟨hc, h⟩
    · rintro (⟨hc, hd⟩ | ⟨hc, hd⟩)
      · exact ⟨hc, ne_of_gt hd⟩
      · exact ⟨hc, ne_of_lt hd⟩
  · rw [swapMul_image_markovMatricesPos, Set.disjoint_left]
    rintro M ⟨-, hpos'⟩ ⟨-, hneg⟩
    linarith

/-! ### Exponentials of rate matrices -/

-- The scalar `(1 - e^{-σ})/σ`, extended by `1` at `σ = 0`: the coefficient of the generator in
-- its exponential.
noncomputable def expCoeff (σ : ℝ) : ℝ := if σ = 0 then 1 else (1 - Real.exp (-σ)) / σ

private theorem expCoeff_pos (σ : ℝ) : 0 < expCoeff σ := by
  rw [expCoeff]
  split_ifs with h
  · norm_num
  · rcases lt_or_gt_of_ne h with hneg | hpos
    · have : 1 < Real.exp (-σ) := by
        rw [Real.one_lt_exp_iff]
        linarith
      exact div_pos_of_neg_of_neg (by linarith) hneg
    · have : Real.exp (-σ) < 1 := by
        rw [Real.exp_lt_one_iff]
        linarith
      exact div_pos (by linarith) hpos

private theorem generator_pow_succ (α β : ℝ) (n : ℕ) :
    generator α β ^ (n + 1) = (-(α + β)) ^ n • generator α β := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsq : generator α β * generator α β = (-(α + β)) • generator α β := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [generator, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    calc generator α β ^ (n + 1 + 1) = generator α β ^ (n + 1) * generator α β := by
          rw [pow_succ]
      _ = ((-(α + β)) ^ n • generator α β) * generator α β := by rw [ih]
      _ = (-(α + β)) ^ n • (generator α β * generator α β) := by rw [smul_mul_assoc]
      _ = (-(α + β)) ^ (n + 1) • generator α β := by
          rw [hsq, smul_smul, ← pow_succ]

private theorem hasSum_expCoeff (σ : ℝ) :
    HasSum (fun n : ℕ => ((n + 1).factorial : ℝ)⁻¹ * (-σ) ^ n) (expCoeff σ) := by
  have hx : HasSum (fun n : ℕ => ((n).factorial : ℝ)⁻¹ * (-σ) ^ n) (Real.exp (-σ)) := by
    have := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-σ)
    rw [← Real.exp_eq_exp_ℝ] at this
    simpa [smul_eq_mul] using this
  have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ => ((n).factorial : ℝ)⁻¹ * (-σ) ^ n) 1).2 hx
  simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
    pow_zero, mul_one] at h1
  have h2 : HasSum (fun n : ℕ => (-σ) * (((n + 1).factorial : ℝ)⁻¹ * (-σ) ^ n))
      (Real.exp (-σ) - 1) := by
    refine h1.congr_fun fun n => ?_
    ring
  rw [expCoeff]
  split_ifs with h
  · subst h
    have : (fun n : ℕ => ((n + 1).factorial : ℝ)⁻¹ * (-(0 : ℝ)) ^ n) =
        fun n : ℕ => if n = 0 then 1 else 0 := by
      funext n
      cases n with
      | zero => simp
      | succ k => simp
    rw [this]
    simpa using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  · have hσ : (-σ) ≠ 0 := neg_ne_zero.2 h
    have h3 := h2.mul_left (-σ)⁻¹
    have h4 : (fun n : ℕ => (-σ)⁻¹ * ((-σ) * (((n + 1).factorial : ℝ)⁻¹ * (-σ) ^ n))) =
        fun n : ℕ => ((n + 1).factorial : ℝ)⁻¹ * (-σ) ^ n := by
      funext n
      rw [← mul_assoc, inv_mul_cancel₀ hσ, one_mul]
    rw [h4] at h3
    have h5 : (-σ)⁻¹ * (Real.exp (-σ) - 1) = (1 - Real.exp (-σ)) / σ := by
      field_simp
      ring
    rwa [h5] at h3

theorem exp_generator (α β : ℝ) :
    NormedSpace.exp (generator α β) =
      markov (expCoeff (α + β) * α) (expCoeff (α + β) * β) := by
  let _ : SeminormedRing (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.linftyOpSemiNormedRing
  let _ : NormedRing (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.linftyOpNormedAlgebra
  have hser := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (generator α β)
  have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ =>
    ((n).factorial : ℝ)⁻¹ • generator α β ^ n) 1).2 hser
  simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
    pow_zero, one_smul] at h1
  have h2 : HasSum (fun n : ℕ => (((n + 1).factorial : ℝ)⁻¹ * (-(α + β)) ^ n) • generator α β)
      (NormedSpace.exp (generator α β) - 1) := by
    refine h1.congr_fun fun n => ?_
    rw [generator_pow_succ, smul_smul]
  have h3 := (hasSum_expCoeff (α + β)).smul_const (generator α β)
  have h4 : NormedSpace.exp (generator α β) - 1 = expCoeff (α + β) • generator α β :=
    h2.unique h3
  have h5 : NormedSpace.exp (generator α β) = 1 + expCoeff (α + β) • generator α β := by
    rw [← h4]
    abel
  rw [h5]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [markov, generator] <;> ring

theorem det_exp_generator (α β : ℝ) :
    (NormedSpace.exp (generator α β)).det = Real.exp (-(α + β)) := by
  rw [exp_generator, det_markov]
  rcases eq_or_ne (α + β) 0 with h | h
  · have hβ : β = -α := by linarith
    rw [h, hβ, expCoeff]
    norm_num
  · have hc : expCoeff (α + β) = (1 - Real.exp (-(α + β))) / (α + β) := by
      rw [expCoeff, ite_eq_right h]
    rw [hc]
    field_simp
    ring

/-- **Two-state general Markov model: exponentials of rate matrices.** A two-state Markov matrix
has positive determinant exactly when it is the exponential `e^Q` of a rate matrix `Q` whose first
column is `(-α, α)` and second column `(β, -β)`, for real `α` and `β`.

Source: J. G. Sumner, "Lie geometry of 2×2 Markov matrices", Journal of Theoretical Biology 327
(2013), 88–90, numbering of arXiv:1212.5311v1 (the version read): Section 1, Corollary 1. -/
theorem markovMatricesPos_eq_range_exp :
    markovMatricesPos = Set.range fun p : ℝ × ℝ => NormedSpace.exp (generator p.1 p.2) := by
  ext M
  constructor
  · rintro ⟨hc, hd⟩
    set a := M 1 0 with ha
    set b := M 0 1 with hb
    have hM : M = markov a b := markov_eq_of_hasUnitColumns hc
    have hdet : (0 : ℝ) < 1 - a - b := by rw [hM, det_markov] at hd; exact hd
    rcases eq_or_ne (a + b) 0 with hab | hab
    · refine ⟨(a, b), ?_⟩
      have hsum : a + b = 0 := hab
      change NormedSpace.exp (generator a b) = M
      rw [exp_generator, hM, hsum, expCoeff]
      norm_num
    · set lam := 1 - a - b with hlam
      set σ := -Real.log lam with hσdef
      have hlam1 : lam ≠ 1 := by
        intro h
        apply hab
        rw [hlam] at h
        linarith
      have hσ : σ ≠ 0 := by
        rw [hσdef, neg_ne_zero]
        exact Real.log_ne_zero_of_pos_of_ne_one hdet hlam1
      have hexp : Real.exp (-σ) = lam := by
        rw [hσdef, neg_neg, Real.exp_log hdet]
      have hc : expCoeff σ = (a + b) / σ := by
        rw [expCoeff, ite_eq_right hσ, hexp, hlam]
        ring_nf
      have hcpos : 0 < expCoeff σ := expCoeff_pos σ
      have hcne : expCoeff σ ≠ 0 := ne_of_gt hcpos
      refine ⟨(a / expCoeff σ, b / expCoeff σ), ?_⟩
      have hsum : a / expCoeff σ + b / expCoeff σ = σ := by
        rw [hc]
        field_simp
      change NormedSpace.exp (generator (a / expCoeff σ) (b / expCoeff σ)) = M
      rw [exp_generator, hsum, hM]
      congr 1 <;> field_simp
  · rintro ⟨p, rfl⟩
    change HasUnitColumns (NormedSpace.exp (generator p.1 p.2)) ∧
      0 < (NormedSpace.exp (generator p.1 p.2)).det
    refine ⟨?_, ?_⟩
    · rw [exp_generator]
      exact hasUnitColumns_markov _ _
    · rw [det_exp_generator]
      exact Real.exp_pos _

/-! ### The factorization -/

private theorem markov_injective {a b c d : ℝ} (h : markov a b = markov c d) : a = c ∧ b = d := by
  constructor
  · have := congrFun (congrFun h 1) 0
    simpa [markov] using this
  · have := congrFun (congrFun h 0) 1
    simpa [markov] using this

private theorem markov_mul_perturb (c s : ℝ) :
    markov c c * perturb s = markov (c + s * (1 - 2 * c)) (c - s * (1 - 2 * c)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [markov, perturb, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem exp_symmetric_generator (t : ℝ) :
    NormedSpace.exp (generator (t / 2) (t / 2)) =
      markov ((1 - Real.exp (-t)) / 2) ((1 - Real.exp (-t)) / 2) := by
  rw [exp_generator]
  have hsum : t / 2 + t / 2 = t := by ring
  rw [hsum]
  rcases eq_or_ne t 0 with h | h
  · rw [h, expCoeff]
    norm_num
  · rw [expCoeff, ite_eq_right h]
    congr 1 <;> field_simp

-- The symmetric factor of the decomposition, as an exponential of the binary-symmetric generator.
private theorem exp_symmetric_generator_log {lam : ℝ} (h : 0 < lam) :
    NormedSpace.exp (generator (-Real.log lam / 2) (-Real.log lam / 2)) =
      markov ((1 - lam) / 2) ((1 - lam) / 2) := by
  rw [exp_symmetric_generator, neg_neg, Real.exp_log h]

-- The parameter `s` of the decomposition of `markov a b`.
private theorem markov_eq_mul_perturb_iff {a b s : ℝ} (h : 1 - a - b ≠ 0) :
    markov a b = markov ((1 - (1 - a - b)) / 2) ((1 - (1 - a - b)) / 2) * perturb s ↔
      s = (a - b) / (2 * (1 - a - b)) := by
  rw [markov_mul_perturb]
  have h2 : (1 : ℝ) - 2 * ((1 - (1 - a - b)) / 2) = 1 - a - b := by ring
  rw [h2]
  constructor
  · intro heq
    obtain ⟨h1, -⟩ := markov_injective heq
    field_simp
    linarith
  · rintro rfl
    congr 1 <;> field_simp <;> ring

-- The parameter `s` of the decomposition of a matrix of positive determinant.
private theorem factorization_core {a b s : ℝ} (h : (0 : ℝ) < 1 - a - b) :
    markov a b = NormedSpace.exp (generator (-Real.log (1 - a - b) / 2)
        (-Real.log (1 - a - b) / 2)) * perturb s ↔ s = (a - b) / (2 * (1 - a - b)) := by
  rw [exp_symmetric_generator_log h, markov_eq_mul_perturb_iff (ne_of_gt h)]

theorem markov_apply_one_zero (a b : ℝ) : markov a b 1 0 = a := by simp [markov]

theorem markov_apply_zero_one (a b : ℝ) : markov a b 0 1 = b := by simp [markov]

/-- **Two-state general Markov model: a binary-symmetric evolution and a perturbation.** Let $M$ be
a two-state Markov matrix of positive determinant $\lambda$, and let $t = -\log \lambda$. Then
$M = e^{Qt} h_s$ for exactly one real $s$, where $Q$ is the binary-symmetric rate matrix with both
rates $1/2$, whose first column is $(-1/2, 1/2)$ and second column $(1/2, -1/2)$, and that $s$ is
$(a - b)/(2\lambda)$ for the off-diagonal entries $a = M_{10}$ and $b = M_{01}$. The matrix $M$ is
stochastic, that is $a$ and $b$ are nonnegative, exactly when $|s| \le (e^t - 1)/2$.

Source: J. G. Sumner, "Lie geometry of 2×2 Markov matrices", Journal of Theoretical Biology 327
(2013), 88–90, numbering of arXiv:1212.5311v1 (the version read): Section 1, Result 6 and the
inequality after it. -/
theorem factorization_two_state {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M ∈ markovMatricesPos) :
    (∃! s : ℝ, M = NormedSpace.exp
        (generator (-Real.log M.det / 2) (-Real.log M.det / 2)) * perturb s) ∧
      M = NormedSpace.exp (generator (-Real.log M.det / 2) (-Real.log M.det / 2)) *
        perturb ((M 1 0 - M 0 1) / (2 * M.det)) ∧
      ((0 ≤ M 1 0 ∧ 0 ≤ M 0 1) ↔
        |(M 1 0 - M 0 1) / (2 * M.det)| ≤ (Real.exp (-Real.log M.det) - 1) / 2) := by
  obtain ⟨hc, hd⟩ := hM
  obtain ⟨a, b, rfl⟩ : ∃ a b, M = markov a b := ⟨_, _, markov_eq_of_hasUnitColumns hc⟩
  rw [det_markov] at hd ⊢
  rw [markov_apply_one_zero, markov_apply_zero_one]
  refine ⟨⟨(a - b) / (2 * (1 - a - b)), (factorization_core hd).2 rfl, fun s hs =>
    (factorization_core hd).1 hs⟩, (factorization_core hd).2 rfl, ?_⟩
  have hexp : Real.exp (-Real.log (1 - a - b)) = (1 - a - b)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hd]
  have hpos : (0 : ℝ) < 2 * (1 - a - b) := by positivity
  have hkey : ((1 - a - b)⁻¹ - 1) / 2 = (a + b) / (2 * (1 - a - b)) := by
    field_simp
    ring
  rw [hexp, hkey, abs_div, abs_of_pos hpos, div_le_div_iff_of_pos_right hpos, abs_le]
  constructor
  · rintro ⟨hA, hB⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-! ### The Lie algebra and the perturbation subgroup -/

-- With nonnegative rates, the transpose of `generator α β` is a rate matrix in the row
-- convention of `ProbabilityTheory.IsRateMatrix`.
theorem isRateMatrix_transpose_generator {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ProbabilityTheory.IsRateMatrix (generator α β)ᵀ where
  nonneg_of_ne := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [generator]
  sum_row := by
    intro i
    fin_cases i <;> simp [generator]

theorem generator_eq_zero_iff {x y : ℝ} : generator x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    constructor
    · have := congrFun (congrFun h 1) 0
      simpa [generator] using this
    · have := congrFun (congrFun h 0) 1
      simpa [generator] using this
  · rintro ⟨rfl, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [generator]

theorem generator_add (x y u v : ℝ) :
    generator x y + generator u v = generator (x + u) (y + v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [generator] <;> ring

theorem generator_smul (c x y : ℝ) : c • generator x y = generator (c * x) (c * y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [generator]

theorem generator_bracket (x y u v : ℝ) :
    generator x y * generator u v - generator u v * generator x y =
      (x * v - y * u) • (generator 1 0 - generator 0 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [generator] <;> ring

private theorem span_generators :
    (Submodule.span ℝ {generator 1 0, generator 0 1} : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) =
      Submodule.span ℝ (Set.range fun p : ℝ × ℝ => generator p.1 p.2) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro M (rfl | rfl)
    · exact Submodule.subset_span ⟨(1, 0), rfl⟩
    · exact Submodule.subset_span ⟨(0, 1), rfl⟩
  · rw [Submodule.span_le]
    rintro M ⟨p, rfl⟩
    change generator p.1 p.2 ∈ _
    have h : generator p.1 p.2 = p.1 • generator 1 0 + p.2 • generator 0 1 := by
      rw [generator_smul, generator_smul, generator_add]
      norm_num
    rw [h]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem mem_span_generators {M : Matrix (Fin 2) (Fin 2) ℝ} :
    M ∈ (Submodule.span ℝ {generator 1 0, generator 0 1} :
        Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) ↔ ∃ x y, M = generator x y := by
  rw [span_generators]
  constructor
  · intro hM
    induction hM using Submodule.span_induction with
    | mem N h => obtain ⟨p, rfl⟩ := h; exact ⟨p.1, p.2, rfl⟩
    | zero => exact ⟨0, 0, (generator_eq_zero_iff.2 ⟨rfl, rfl⟩).symm⟩
    | add N P _ _ hN hP =>
        obtain ⟨x, y, rfl⟩ := hN
        obtain ⟨u, v, rfl⟩ := hP
        exact ⟨x + u, y + v, generator_add x y u v⟩
    | smul c N _ hN =>
        obtain ⟨x, y, rfl⟩ := hN
        exact ⟨c * x, c * y, generator_smul c x y⟩
  · rintro ⟨x, y, rfl⟩
    exact Submodule.subset_span ⟨(x, y), rfl⟩

theorem generator_columns_zero (x y : ℝ) (j : Fin 2) : ∑ i, generator x y i j = 0 := by
  fin_cases j <;> simp [generator]

/-- **Two-state general Markov model: the Lie algebra of its rate matrices.** Write `L₁` and `L₂`
for the rate matrices of the single changes `0 → 1` and `1 → 0`. Their real span is the space of 2×2
real matrices whose columns sum to `0`, and the Lie bracket satisfies `[L₁, L₂] = L₁ - L₂`. The line
spanned by `L₁ - L₂` is an ideal of that span, neither `0` nor the whole span, and it is the only
such ideal.

Source's version: the source obtains this Lie algebra as the tangent space `T₁(𝒢)` at the identity,
made of the derivatives at `0` of smooth paths in `𝒢` through the identity, with basis `L₁`, `L₂`;
here the span of `L₁` and `L₂` is stated directly, and no tangent space is formed. Result 4 there
calls the line spanned by `L₁ - L₂` the only proper ideal; the zero ideal is proper as well, so it
is stated here as the only ideal other than the zero ideal and the whole algebra. The Lie bracket is
written here as `X * Y - Y * X`, and an ideal as a subspace closed under brackets with the algebra.

Source: J. G. Sumner, "Lie geometry of 2×2 Markov matrices", Journal of Theoretical Biology 327
(2013), 88–90, numbering of arXiv:1212.5311v1 (the version read): Section 1, the tangent space
`T₁(𝒢)` with its basis `L₁`, `L₂` and bracket, and Result 4. -/
theorem lieAlgebra_two_state :
    (∀ M : Matrix (Fin 2) (Fin 2) ℝ, M ∈ (Submodule.span ℝ
        {generator 1 0, generator 0 1} : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) ↔
          ∀ j, ∑ i, M i j = 0) ∧
      generator 1 0 * generator 0 1 - generator 0 1 * generator 1 0 =
        generator 1 0 - generator 0 1 ∧
      (Submodule.span ℝ {generator 1 0 - generator 0 1} ≤
          Submodule.span ℝ {generator 1 0, generator 0 1} ∧
        (∀ X ∈ (Submodule.span ℝ {generator 1 0 - generator 0 1} :
            Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)),
          ∀ Y ∈ (Submodule.span ℝ {generator 1 0, generator 0 1} :
            Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)),
          X * Y - Y * X ∈ Submodule.span ℝ {generator 1 0 - generator 0 1}) ∧
        Submodule.span ℝ {generator 1 0 - generator 0 1} ≠ ⊥ ∧
        Submodule.span ℝ {generator 1 0 - generator 0 1} ≠
          Submodule.span ℝ {generator 1 0, generator 0 1}) ∧
      ∀ I : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ),
        I ≤ Submodule.span ℝ {generator 1 0, generator 0 1} →
        (∀ X ∈ I, ∀ Y ∈ (Submodule.span ℝ {generator 1 0, generator 0 1} :
          Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)), X * Y - Y * X ∈ I) →
        I ≠ ⊥ → I ≠ Submodule.span ℝ {generator 1 0, generator 0 1} →
        I = Submodule.span ℝ {generator 1 0 - generator 0 1} := by
  have hgen : ∀ x y : ℝ, generator x y ∈ (Submodule.span ℝ
      {generator 1 0, generator 0 1} : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :=
    fun x y => mem_span_generators.2 ⟨x, y, rfl⟩
  have hdiff : generator 1 0 - generator 0 1 = generator 1 (-1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [generator]
  have hdiff_ne : generator 1 0 - generator 0 1 ≠ 0 := by
    rw [hdiff]
    intro h
    have := (generator_eq_zero_iff.1 h).1
    norm_num at this
  refine ⟨fun M => ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [mem_span_generators]
    constructor
    · rintro ⟨x, y, rfl⟩
      exact generator_columns_zero x y
    · intro h
      refine ⟨M 1 0, M 0 1, ?_⟩
      have h0 := h 0
      have h1 := h 1
      simp only [Fin.sum_univ_two] at h0 h1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [generator] <;> linarith
  · rw [generator_bracket]
    simp
  · -- the line lies in the span
    rw [Submodule.span_le, Set.singleton_subset_iff, hdiff]
    exact hgen 1 (-1)
  · -- it is closed under brackets with the span
    simp only [hdiff]
    intro X hX Y hY
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hX
    obtain ⟨u, v, rfl⟩ := mem_span_generators.1 hY
    rw [generator_smul, generator_bracket, hdiff]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · -- it is not the zero ideal
    rw [Ne, Submodule.span_singleton_eq_bot]
    exact hdiff_ne
  · -- it is not the whole span: `L₁` is not a multiple of `L₁ - L₂`
    intro h
    have hL1 : generator 1 0 ∈ (Submodule.span ℝ {generator 1 0 - generator 0 1} :
        Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [h]
      exact hgen 1 0
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hL1
    rw [hdiff, generator_smul] at hc
    have h10 := congrFun (congrFun hc 1) 0
    have h01 := congrFun (congrFun hc 0) 1
    simp [generator] at h10 h01
    linarith
  · intro I hIle hideal hbot htop
    -- `L₁ - L₂` lies in `I`
    obtain ⟨Y, hYI, hY0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨x, y, rfl⟩ := mem_span_generators.1 (hIle hYI)
    have hxy : ¬(x = 0 ∧ y = 0) := fun h => hY0 (generator_eq_zero_iff.2 h)
    have hb1 : (x * 1 - y * 0) • (generator 1 0 - generator 0 1) ∈ I := by
      have := hideal _ hYI _ (hgen 0 1)
      rwa [generator_bracket] at this
    have hb2 : (x * 0 - y * 1) • (generator 1 0 - generator 0 1) ∈ I := by
      have := hideal _ hYI _ (hgen 1 0)
      rwa [generator_bracket] at this
    simp only [mul_one, mul_zero, sub_zero, zero_sub] at hb1 hb2
    have hmem : generator 1 0 - generator 0 1 ∈ I := by
      rcases eq_or_ne x 0 with hx | hx
      · have hyne : y ≠ 0 := fun hy => hxy ⟨hx, hy⟩
        have := I.smul_mem (-y)⁻¹ hb2
        rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 hyne), one_smul] at this
      · have := I.smul_mem x⁻¹ hb1
        rwa [smul_smul, inv_mul_cancel₀ hx, one_smul] at this
    refine le_antisymm (fun Z hZ => ?_) ?_
    · -- every element of `I` is a multiple of `L₁ - L₂`
      obtain ⟨u, v, rfl⟩ := mem_span_generators.1 (hIle hZ)
      have huv : u + v = 0 := by
        by_contra hne
        -- otherwise `I` is the whole algebra
        apply htop
        refine le_antisymm hIle ?_
        rw [Submodule.span_le]
        have hL : ∀ p q : ℝ, generator p q ∈ I := by
          intro p q
          have hcoef : generator p q =
              ((p + q) / (u + v)) • generator u v +
                ((p * v - q * u) / (u + v)) • (generator 1 (-1)) := by
            rw [generator_smul, generator_smul, generator_add]
            congr 1 <;> field_simp <;> ring
          rw [hcoef, ← hdiff]
          exact I.add_mem (I.smul_mem _ hZ) (I.smul_mem _ hmem)
        rintro M (rfl | rfl)
        · exact hL 1 0
        · exact hL 0 1
      have : generator u v = u • (generator 1 0 - generator 0 1) := by
        rw [hdiff, generator_smul]
        congr 1
        · ring
        · linarith
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_le]
      rintro M rfl
      exact hmem

theorem perturb_zero : perturb 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [perturb, markov]

theorem perturb_add (s t : ℝ) : perturb (s + t) = perturb s * perturb t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [perturb, markov, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem det_perturb (s : ℝ) : (perturb s).det = 1 := by
  rw [perturb, det_markov]
  ring

theorem hasUnitColumns_perturb (s : ℝ) : HasUnitColumns (perturb s) :=
  hasUnitColumns_markov _ _

theorem perturb_eq_one_add_smul (s : ℝ) :
    perturb s = 1 + s • (generator 1 0 - generator 0 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [perturb, markov, generator]
  ring

theorem hasDerivAt_perturb_entry (i j : Fin 2) :
    HasDerivAt (fun s : ℝ => perturb s i j) ((generator 1 0 - generator 0 1) i j) 0 := by
  have h : (fun s : ℝ => perturb s i j) =
      fun s : ℝ =>
        (1 : Matrix (Fin 2) (Fin 2) ℝ) i j + s * (generator 1 0 - generator 0 1) i j := by
    funext s
    rw [perturb_eq_one_add_smul]
    simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [h]
  have h1 : HasDerivAt (fun s : ℝ => s * (generator 1 0 - generator 0 1) i j)
      ((generator 1 0 - generator 0 1) i j) 0 :=
    hasDerivAt_mul_const _
  exact h1.const_add ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)

-- The perturbation matrices as elements of the general linear group.
noncomputable def perturbGL (s : ℝ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (perturb s) (by rw [det_perturb]; norm_num)

@[simp]
theorem coe_perturbGL (s : ℝ) : (perturbGL s : Matrix (Fin 2) (Fin 2) ℝ) = perturb s := rfl

-- The one-parameter subgroup `s ↦ h_s`, as a homomorphism from the additive reals.
noncomputable def perturbHom : Multiplicative ℝ →* GL (Fin 2) ℝ where
  toFun s := perturbGL s.toAdd
  map_one' := by
    ext i j
    change (perturb 0) i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    rw [perturb_zero]
  map_mul' s t := by
    ext i j
    change (perturb (s.toAdd + t.toAdd)) i j =
      ((perturb s.toAdd) * (perturb t.toAdd) : Matrix (Fin 2) (Fin 2) ℝ) i j
    rw [perturb_add]

/-- **Two-state general Markov model: the subgroup of positive determinant.** The invertible
two-state Markov matrices of positive determinant, a subgroup of the general linear group.

Source: introduced here, for the subgroup `𝒢⁰` of J. G. Sumner, "Lie geometry of 2×2 Markov
matrices", Journal of Theoretical Biology 327 (2013), 88–90, numbering of arXiv:1212.5311v1 (the
version read): Section 1, which is defined there as the connected component of the identity in `𝒢`
and identified with the matrices of positive determinant (Result 1). -/
noncomputable def posMarkovGroup : Subgroup (GL (Fin 2) ℝ) := markovGroup ⊓ Matrix.GLPos (Fin 2) ℝ

theorem mem_posMarkovGroup_iff {g : GL (Fin 2) ℝ} :
    g ∈ posMarkovGroup ↔ (g : Matrix (Fin 2) (Fin 2) ℝ) ∈ markovMatricesPos := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by simpa using h2⟩

-- The determinant of an element of the identity component, as a positive real unit.
noncomputable def detPosHom : posMarkovGroup →* (Units.posSubgroup ℝ) where
  toFun g := ⟨Matrix.GeneralLinearGroup.det (g : GL (Fin 2) ℝ),
    (Units.mem_posSubgroup _).2 (by simpa using g.2.2)⟩
  map_one' := by
    ext
    simp
  map_mul' g h := by
    ext
    simp

private theorem mem_perturbHom_range_iff {g : GL (Fin 2) ℝ} (hg : g ∈ posMarkovGroup) :
    g ∈ perturbHom.range ↔ (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  constructor
  · rintro ⟨s, rfl⟩
    exact det_perturb s.toAdd
  · intro hdet
    obtain ⟨hc, -⟩ := mem_posMarkovGroup_iff.1 hg
    have hM : (g : Matrix (Fin 2) (Fin 2) ℝ) = markov (g.1 1 0) (g.1 0 1) :=
      markov_eq_of_hasUnitColumns hc
    have hsum : (g.1 1 0) + (g.1 0 1) = 0 := by
      rw [hM, det_markov] at hdet
      linarith
    refine ⟨Multiplicative.ofAdd (g.1 1 0), ?_⟩
    have hb : g.1 0 1 = -(g.1 1 0) := by linarith
    ext i j
    change perturb (g.1 1 0) i j = (g : Matrix (Fin 2) (Fin 2) ℝ) i j
    conv_rhs => rw [hM, hb]
    rfl

private theorem perturbHom_range_le : perturbHom.range ≤ posMarkovGroup := by
  rintro g ⟨s, rfl⟩
  rw [mem_posMarkovGroup_iff]
  refine ⟨hasUnitColumns_perturb _, ?_⟩
  change (0 : ℝ) < (perturb s.toAdd).det
  rw [det_perturb]
  norm_num

private theorem surjective_detPosHom : Function.Surjective detPosHom := by
  rintro ⟨u, hu⟩
  have hupos : (0 : ℝ) < (u : ℝ) := (Units.mem_posSubgroup _).1 hu
  set lam := (u : ℝ) with hlam
  have hdet : (markov ((1 - lam) / 2) ((1 - lam) / 2)).det = lam := by
    rw [det_markov]
    ring
  have hne : (markov ((1 - lam) / 2) ((1 - lam) / 2)).det ≠ 0 := by
    rw [hdet]
    exact ne_of_gt hupos
  refine ⟨⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hne, ⟨hasUnitColumns_markov _ _, ?_⟩⟩, ?_⟩
  · change _ ∈ Matrix.GLPos (Fin 2) ℝ
    rw [Matrix.mem_glpos]
    simpa [Matrix.GeneralLinearGroup.mkOfDetNeZero, hdet] using hupos
  · ext
    simpa [detPosHom, Matrix.GeneralLinearGroup.mkOfDetNeZero] using hdet

private theorem ker_detPosHom : detPosHom.ker = perturbHom.range.subgroupOf posMarkovGroup := by
  ext g
  constructor
  · intro hg
    have hdet : (g : GL (Fin 2) ℝ).val.det = 1 := by
      have := congrArg (fun u : (Units.posSubgroup ℝ) => ((u : ℝˣ) : ℝ)) hg
      simpa [detPosHom] using this
    exact (mem_perturbHom_range_iff g.2).2 hdet
  · intro hg
    have hdet : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
      (mem_perturbHom_range_iff g.2).1 hg
    ext
    simpa [detPosHom] using hdet

instance : (perturbHom.range.subgroupOf posMarkovGroup).Normal := by
  rw [← ker_detPosHom]
  infer_instance

/-- **Two-state general Markov model: the normal one-parameter subgroup of its matrix group.** The
matrices $h_s$ form a one-parameter subgroup, $h_{s + t} = h_s h_t$, whose entrywise derivative at
$s = 0$ is $L_1 - L_2$, the matrix whose two columns are both $(-1, 1)$, where $L_1$ and $L_2$ are
the rate matrices of unit rate of the single changes $0 \to 1$ and $1 \to 0$. Their group
$\mathcal H$ is a normal subgroup of the group $\mathcal G^0$ of two-state Markov matrices of
positive determinant, an element of $\mathcal G^0$ lies in $\mathcal H$ exactly when its
determinant is $1$, so $\mathcal H$ is the kernel of the determinant, and the quotient
$\mathcal G^0 / \mathcal H$ is isomorphic to the multiplicative group of the positive reals.

Source's version: $\mathcal H$ is described there through its tangent space at the identity; here
the one-parameter subgroup and its entrywise derivative at $0$ stand in for that description.

Source: J. G. Sumner, "Lie geometry of 2×2 Markov matrices", Journal of Theoretical Biology 327
(2013), 88–90, numbering of arXiv:1212.5311v1 (the version read): Section 1, the definition of
$\mathcal H$ after Result 4, and Result 5. -/
theorem perturb_oneParameter_subgroup :
    (∀ s t : ℝ, perturb (s + t) = perturb s * perturb t) ∧
      (∀ i j : Fin 2, HasDerivAt (fun s : ℝ => perturb s i j)
        ((generator 1 0 - generator 0 1) i j) 0) ∧
      perturbHom.range ≤ posMarkovGroup ∧
      (∀ g ∈ posMarkovGroup, ∀ h ∈ perturbHom.range, g * h * g⁻¹ ∈ perturbHom.range) ∧
      (∀ g ∈ posMarkovGroup,
        g ∈ perturbHom.range ↔ (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1) ∧
      Nonempty ((posMarkovGroup ⧸ perturbHom.range.subgroupOf posMarkovGroup) ≃*
        (Units.posSubgroup ℝ)) := by
  refine ⟨perturb_add, hasDerivAt_perturb_entry, perturbHom_range_le, ?_,
    fun g hg => mem_perturbHom_range_iff hg, ?_⟩
  · intro g hg h hh
    have hhg : h ∈ posMarkovGroup := perturbHom_range_le hh
    have hmem : g * h * g⁻¹ ∈ posMarkovGroup :=
      posMarkovGroup.mul_mem (posMarkovGroup.mul_mem hg hhg) (posMarkovGroup.inv_mem hg)
    rw [mem_perturbHom_range_iff hmem]
    have hdet : ((g * h * g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det =
        (h : Matrix (Fin 2) (Fin 2) ℝ).det := by
      have hu := congrArg (fun u : ℝˣ => (u : ℝ))
        (map_mul (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ℝ)) (g * h) g⁻¹)
      have hu2 := congrArg (fun u : ℝˣ => (u : ℝ))
        (map_mul (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ℝ)) g h)
      have hu3 := congrArg (fun u : ℝˣ => (u : ℝ))
        (map_inv (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ℝ)) g)
      have hg0 : ((g : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := g.det_ne_zero
      simp only [Matrix.GeneralLinearGroup.val_det_apply, Units.val_mul, Units.val_inv_eq_inv_val]
        at hu hu2 hu3
      rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, hu, hu2, hu3]
      field_simp
    rw [hdet]
    exact (mem_perturbHom_range_iff hhg).1 hh
  · refine ⟨(QuotientGroup.quotientMulEquivOfEq ker_detPosHom).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective detPosHom surjective_detPosHom)⟩

end Domains.Biology.Phylogenetics.TwoStateMarkovLieGroup
