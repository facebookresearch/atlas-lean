/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension
import MathlibExt.Probability.Martingale.BipowerVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A lower bound on the expected Euclidean operator norm from Gaussian entries -/

namespace InformationTheory

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

private abbrev Vec (k : ℕ) := EuclideanSpace ℝ (Fin k)
private abbrev Arr (m n : ℕ) := Fin m → Fin n → ℝ

-- Use the Euclidean operator norm, not the coordinatewise norm on an array.
private noncomputable def matrixOp {m n : ℕ} (B : Arr m n) : Vec n →L[ℝ] Vec m :=
  (Matrix.toEuclideanLin (Matrix.of B)).toContinuousLinearMap

private noncomputable def assembly (m n : ℕ) : Arr m n →L[ℝ] (Vec n →L[ℝ] Vec m) :=
  LinearMap.toContinuousLinearMap
    { toFun := matrixOp
      map_add' := by
        intro B C
        apply ContinuousLinearMap.ext
        intro x
        change Matrix.toEuclideanLin (Matrix.of B + Matrix.of C) x = _
        rw [map_add];rfl
      map_smul' := by
        intro a B
        apply ContinuousLinearMap.ext
        intro x
        change Matrix.toEuclideanLin (a • Matrix.of B) x = _
        rw [map_smul];rfl }

private theorem abs_sum_le_euclidean {d : ℕ} (v : Vec d) :
    (∑ i, |v i|) ≤ Real.sqrt (d : ℝ) * ‖v‖ := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ => (1 : ℝ)) (fun i => |v i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] at h
  apply (sq_le_sq₀ (Finset.sum_nonneg (fun i _ => abs_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), EuclideanSpace.real_norm_sq_eq]
  exact h

private theorem column_test {m n : ℕ} (B : Arr m n) (j : Fin n) :
    (∑ i, |B i j|) ≤ Real.sqrt (m : ℝ) * ‖matrixOp B‖ := by
  let e : Vec n := EuclideanSpace.single j 1
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]
  have hentry (i : Fin m) : (matrixOp B e) i = B i j := by
    change (∑ k, B i k * e k) = B i j
    rw [Finset.sum_eq_single j]
    · simp [e, EuclideanSpace.single]
    · intro k _ hk
      simp [e, EuclideanSpace.single, hk]
    · simp
  have h := abs_sum_le_euclidean (matrixOp B e)
  simp_rw [hentry] at h
  have hnorm : ‖matrixOp B e‖ ≤ ‖matrixOp B‖ := by
    simpa [he] using (matrixOp B).le_opNorm e
  exact h.trans (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))

private theorem transpose_norm {m n : ℕ} (B : Arr m n) :
    ‖matrixOp (fun j i => B i j)‖ = ‖matrixOp B‖ := by
  have h := Matrix.l2_opNorm_conjTranspose (𝕜 := ℝ) (Matrix.of B)
  rwa [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def,
    Matrix.conjTranspose_eq_transpose_of_trivial] at h

-- Integrate a single row or column. A common expected absolute entry c is enough.
private theorem integrate_line {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 0 < d) (X : Fin d → Ω → ℝ) (N : Ω → ℝ) {c : ℝ}
    (hX : ∀ i, Integrable (fun ω => |X i ω|) P)
    (hc : ∀ i, (∫ ω, |X i ω| ∂P) = c) (hN : Integrable N P)
    (hpt : ∀ ω, (∑ i, |X i ω|) ≤ Real.sqrt (d : ℝ) * N ω) :
    c * Real.sqrt (d : ℝ) ≤ ∫ ω, N ω ∂P := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs := Real.sqrt_pos.mpr hd'
  have hmean : (d : ℝ) * c ≤ Real.sqrt (d : ℝ) * ∫ ω, N ω ∂P := by
    calc
      (d : ℝ) * c = ∫ ω, ∑ i, |X i ω| ∂P := by
        rw [integral_finsetSum _ (fun i _ => hX i)]
        simp [hc, nsmul_eq_mul]
      _ ≤ ∫ ω, Real.sqrt (d : ℝ) * N ω ∂P :=
        integral_mono (integrable_finsetSum _ (fun i _ => hX i)) (hN.const_mul _) hpt
      _ = _ := integral_const_mul _ _
  calc
    c * Real.sqrt (d : ℝ) = ((d : ℝ) * c) / Real.sqrt (d : ℝ) := by
      apply (eq_div_iff hs.ne').mpr
      calc
        c * Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = c * Real.sqrt (d : ℝ) ^ 2 := by ring
        _ = (d : ℝ) * c := by rw [Real.sq_sqrt hd'.le, mul_comm]
    _ ≤ ∫ ω, N ω ∂P := (div_le_iff₀ hs).mpr (by simpa only [mul_comm] using hmean)

/-- **Gaussian entries force a rectangular matrix to have large mean operator norm.**
Suppose each entry of an `m`-by-`n` real matrix has the standard normal law and both dimensions
are positive. Its Euclidean operator norm is integrable and its expectation is at least
`√(2/π) * max (√m) (√n)`. This also bounds it below by `√(2/π) * (√m + √n) / 2`.
No independence between entries is needed for this direction.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise V.29(d), p. 553, asks for the lower bound in (V.12) for an iid
Gaussian matrix using the variational formula (V.10). Testing one row and one column gives
the explicit constant and the marginal-only version proved here. The matching upper bound
asked for in part (c) is not asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem gaussian_matrix_norm_lower {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Ω → Fin m → Fin n → ℝ)
    (hA : ∀ i j, HasLaw (fun ω => A ω i j) (gaussianReal 0 1) P) :
    let N := fun ω => ‖(Matrix.toEuclideanLin (Matrix.of (A ω))).toContinuousLinearMap‖
    Integrable N P ∧
      Real.sqrt (2 / Real.pi) * max (Real.sqrt (m : ℝ)) (Real.sqrt (n : ℝ)) ≤
        ∫ ω, N ω ∂P := by
  intro N
  let c := Real.sqrt (2 / Real.pi)
  have hid : Integrable id (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal (1 : ℝ≥0))
  have hi (i : Fin m) (j : Fin n) : Integrable (fun ω => A ω i j) P := by
    simpa [Function.comp_def] using (hA i j).integrable_comp (f := id) hid
  have harray : Integrable A P :=
    integrable_pi_iff.mpr fun i => integrable_pi_iff.mpr fun j => hi i j
  have hN : Integrable N P := ((assembly m n).integrable_comp harray).norm
  have hmean (i : Fin m) (j : Fin n) : (∫ ω, |A ω i j| ∂P) = c := by
    calc
      _ = ∫ x : ℝ, |x| ∂gaussianReal 0 1 :=
        (hA i j).integral_comp (f := fun x : ℝ => |x|) (by fun_prop)
      _ = c := MathlibExt.Probability.Martingale.integral_abs_gaussianReal
  let j₀ : Fin n := ⟨0, hn⟩
  let i₀ : Fin m := ⟨0, hm⟩
  have hm' : c * Real.sqrt (m : ℝ) ≤ ∫ ω, N ω ∂P :=
    integrate_line hm (fun i ω => A ω i j₀) N (fun i => (hi i j₀).abs)
      (fun i => hmean i j₀) hN (fun ω => column_test (A ω) j₀)
  have hn' : c * Real.sqrt (n : ℝ) ≤ ∫ ω, N ω ∂P := by
    apply integrate_line hn (fun j ω => A ω i₀ j) N (fun j => (hi i₀ j).abs)
      (fun j => hmean i₀ j) hN
    intro ω
    have h := column_test (fun j i => A ω i j) i₀
    rw [transpose_norm (A ω)] at h
    exact h
  refine ⟨hN, ?_⟩
  rcases le_total (Real.sqrt (m : ℝ)) (Real.sqrt (n : ℝ)) with h | h
  · rw [max_eq_right h]
    exact hn'
  · rw [max_eq_left h]
    exact hm'

end InformationTheory
