/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Basic.ENNReal.Basic
public import MathlibExt.Analysis.InnerProductSpace.ToeplitzHausdorff
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The classical lower bound for the Crouzeix constant

Crouzeix's example in §1, just after (3), of
[*Numerical range and functional calculus in Hilbert space*](https://perso.univ-rennes1.fr/michel.crouzeix/publis/Final4.pdf),
J. Funct. Anal. 244 (2007), 668–690, uses `p(z) = z` and the two-by-two
nilpotent with upper off-diagonal entry `2`. We use the same witness scaled by
`1/2`: it has operator norm at least `1`, and its numerical range lies in the
closed disk of radius `1/2`. This gives only the lower bound; the argument does
not require a finite universal bound to exist.
-/

@[expose] public section

open scoped ENNReal Matrix.Norms.L2Operator NNReal

namespace MathlibExt.Analysis.CrouzeixConstantWanted

noncomputable section

/-- Complex square matrices of natural dimension `n`. -/
abbrev ComplexSquareMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- The source-oriented numerical range `W(A) = {v† A v | ‖v‖ = 1}`.

The canonical continuous-linear-map numerical range uses `inner (A v) v`.
Applying it to the adjoint gives the source's `inner v (A v)` orientation. -/
def matrixNumericalRange {n : ℕ} (A : ComplexSquareMatrix n) : Set ℂ :=
  MathlibExt.Analysis.InnerProductSpace.ToeplitzHausdorffWanted.numericalRange
    (ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) A))

/-- `M` is the attained maximum of `|p|` on the numerical range of `A`. -/
def IsNumericalRangePolynomialMaximum {n : ℕ}
    (A : ComplexSquareMatrix n) (p : Polynomial ℂ) (M : ℝ≥0) : Prop :=
  (∀ z ∈ matrixNumericalRange A, ‖p.eval z‖ ≤ (M : ℝ)) ∧
    ∃ z ∈ matrixNumericalRange A, ‖p.eval z‖ = (M : ℝ)

/-- A finite nonnegative constant satisfying Crouzeix's inequality in every
positive finite dimension. The matrix norm is the Euclidean operator norm. -/
def IsCrouzeixBound (C : ℝ≥0∞) : Prop :=
  C ≠ ⊤ ∧
    ∀ (n : ℕ), 0 < n →
      ∀ (A : ComplexSquareMatrix n) (p : Polynomial ℂ),
        ∃ M : ℝ≥0,
          IsNumericalRangePolynomialMaximum A p M ∧
            ENNReal.ofReal ‖Polynomial.aeval A p‖ ≤ C * (M : ℝ≥0∞)

/-- The Crouzeix constant, totalized as the infimum of all finite admissible
constants. It is `⊤` if there is no finite admissible constant. -/
def crouzeixConstant : ℝ≥0∞ :=
  sInf {C : ℝ≥0∞ | IsCrouzeixBound C}

/-- The peer-reviewed lower bound from Crouzeix (2007). -/
def Crouzeix2007LowerBound : Prop :=
  (2 : ℝ≥0∞) ≤ crouzeixConstant

private abbrev E₂ := EuclideanSpace ℂ (Fin 2)

private def jordanBlock : ComplexSquareMatrix 2 :=
  fun i j => if i = 0 ∧ j = 1 then 1 else 0

private def jordanOperator : E₂ →L[ℂ] E₂ :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) jordanBlock

private theorem jordanOperator_apply_zero (x : E₂) : (jordanOperator x) 0 = x 1 := by
  rw [jordanOperator, Matrix.ofLp_toEuclideanCLM]
  simp [jordanBlock, Matrix.mulVec, dotProduct]

private theorem jordanOperator_apply_one (x : E₂) : (jordanOperator x) 1 = 0 := by
  rw [jordanOperator, Matrix.ofLp_toEuclideanCLM]
  simp [jordanBlock, Matrix.mulVec, dotProduct]

private theorem one_le_norm_jordanBlock : 1 ≤ ‖jordanBlock‖ := by
  let e₁ : E₂ := WithLp.toLp 2 ![0, 1]
  let e₀ : E₂ := WithLp.toLp 2 ![1, 0]
  have he₁ : ‖e₁‖ = 1 := by norm_num [EuclideanSpace.norm_eq, e₁, Fin.sum_univ_two]
  have he₀ : ‖e₀‖ = 1 := by norm_num [EuclideanSpace.norm_eq, e₀, Fin.sum_univ_two]
  have hJe₁ : jordanOperator e₁ = e₀ := by
    apply (WithLp.equiv 2 ((i : Fin 2) → ℂ)).injective
    funext i
    fin_cases i
    · simp [jordanOperator_apply_zero, e₁, e₀]
    · simp [jordanOperator_apply_one, e₀]
  have h := jordanOperator.le_opNorm e₁
  rw [hJe₁, he₀, he₁, mul_one] at h
  simpa only [jordanOperator, Matrix.l2_opNorm_toEuclideanCLM] using h

private theorem norm_le_half_of_mem_matrixNumericalRange_jordanBlock {z : ℂ}
    (hz : z ∈ matrixNumericalRange jordanBlock) : ‖z‖ ≤ 1 / 2 := by
  obtain ⟨x, hx, rfl⟩ :=
    MathlibExt.Analysis.InnerProductSpace.ToeplitzHausdorffWanted.mem_numericalRange_iff
      jordanOperator.adjoint z |>.mp hz
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, Fin.sum_univ_two,
    jordanOperator_apply_zero, jordanOperator_apply_one]
  simp only [RCLike.inner_apply, zero_mul, add_zero, norm_mul, RCLike.norm_conj]
  have hsq := EuclideanSpace.norm_sq_eq x
  rw [Fin.sum_univ_two, hx] at hsq
  nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖)]

/--
Claimed to hold (unrefereed): Two independent proofs, expert verification including Crouzeix, and a
machine-checked proof of a stronger (matrix-valued) statement; every registered target is a true
inequality or equality under these results. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Registered target
Crouzeix2007LowerBound: Target: scalar polynomials, n x n complex matrices, all n > 0, Euclidean
operator norm, attained max over W(A), ENNReal inf of admissible constants. Sources prove
||p(A)|| <= 2 max_{W(A)} |p| for every bounded Hilbert-space operator (hence all matrices); the
2x2 nilpotent Jordan block with p(z)=z gives the classical lower bound 2, so 2 is admissible and
least. Two independent proofs, expert verification including Crouzeix, and a machine-checked
proof of a stronger (matrix-valued) statement; every registered target is a true inequality or
equality under these results. Does not rest on the Lean proof: named experts including Crouzeix
verified Jin's proof and an independent human proof exists. The formalization retains its
partial-scope classification. Source: E. Lorist, F. L. Schwenninger, A solution to Crouzeix's
conjecture, arXiv:2608.03841 (v2, 17 Aug 2026); S. Jin, The Numerical Range Is a 2-Spectral Set,
Preprints.org 202607.1919 (v4), https://arxiv.org/abs/2608.03841; Published Lean statement and
solution interface for CrouzeixConstant,
https://raw.githubusercontent.com/openai/math/main/lean/ComparatorChallenges/CompleteCrouzeix.lean;
SIAM News, Townsend and Greenbaum, The Neurosurgery Resident Who Proved Crouzeix's Conjecture,
https://www.siam.org/publications/siam-news/articles/the-neurosurgery-resident-who-proved-crouzeix-s-conjecture/;
Wikipedia, Crouzeix's conjecture, https://en.wikipedia.org/wiki/Crouzeix%27s_conjecture. Moved
from `OpenConjectures/Analysis/CrouzeixConstant`.
-/
public theorem Crouzeix2007LowerBound_holds : Crouzeix2007LowerBound := by
  change (2 : ℝ≥0∞) ≤ sInf {C : ℝ≥0∞ | IsCrouzeixBound C}
  refine le_sInf fun C hC => ?_
  obtain ⟨M, hM, hbound⟩ := hC.2 2 (by norm_num) jordanBlock Polynomial.X
  obtain ⟨z, hz, hMz⟩ := hM.2
  have hMhalf : (M : ℝ) ≤ 1 / 2 := by
    rw [Polynomial.eval_X] at hMz
    rw [← hMz]
    exact norm_le_half_of_mem_matrixNumericalRange_jordanBlock hz
  have hMhalf' : (M : ℝ≥0∞) ≤ 1 / 2 := by
    simpa only [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hMhalf
  rw [Polynomial.aeval_X] at hbound
  have h : (1 : ℝ≥0∞) ≤ C / 2 := calc
    1 = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal ‖jordanBlock‖ := ENNReal.ofReal_le_ofReal one_le_norm_jordanBlock
    _ ≤ C * (M : ℝ≥0∞) := hbound
    _ ≤ C * (1 / 2) := mul_le_mul_right hMhalf' C
    _ = C / 2 := by simp only [div_eq_mul_inv, one_mul]
  simpa only [one_mul] using
    (ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by simp))).mp h

end

end MathlibExt.Analysis.CrouzeixConstantWanted
