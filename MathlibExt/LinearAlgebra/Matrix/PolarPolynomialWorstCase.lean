/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIterationTendstoPolarNewtonSchulzIterateOfCompactSvd
import Mathlib.Topology.Algebra.Polynomial

/-! # Worst-case error of an odd polynomial approximation to the polar factor -/

@[expose] public section
namespace Matrix
open Polynomial Set
open scoped Matrix.Norms.L2Operator

variable {m n r : ℕ}

private lemma polarFrame_norm [Nonempty (Fin r)] (U : Matrix (Fin m) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) : ‖U‖ = 1 := by
  have h := l2_opNorm_conjTranspose_mul_self U
  rw [conjTranspose_eq_transpose_of_trivial, hU] at h
  have ho : ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ = 1 := by
    rw [← diagonal_one', l2_opNorm_diagonal]; exact norm_one
  rw [ho] at h; nlinarith [norm_nonneg U]

-- Compression by the transposed frames recovers the diagonal, giving the reverse norm bound.
private lemma polarFrame_diagonal_norm [Nonempty (Fin r)] (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (d : Fin r → ℝ) :
    ‖U * diagonal d * Vᵀ‖ = ‖d‖ := by
  have hu := polarFrame_norm U hU
  have hv := polarFrame_norm V hV
  have hut : ‖Uᵀ‖ = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hu] using l2_opNorm_conjTranspose U
  have hvt : ‖Vᵀ‖ = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hv] using l2_opNorm_conjTranspose V
  have hb {i j k : ℕ} (A : Matrix (Fin i) (Fin j) ℝ) (B : Matrix (Fin j) (Fin k) ℝ)
      (C : Matrix (Fin k) (Fin r) ℝ) : ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
    (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul A B) (norm_nonneg C))
  apply le_antisymm
  · calc
      _ ≤ ‖U * diagonal d‖ * ‖Vᵀ‖ := l2_opNorm_mul _ _
      _ ≤ ‖U‖ * ‖diagonal d‖ * ‖Vᵀ‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ = _ := by rw [hu, hvt, one_mul, mul_one, l2_opNorm_diagonal]
  · have he : Uᵀ * (U * diagonal d * Vᵀ) * V = diagonal d := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul, hV, Matrix.mul_one]
    simpa only [he, hut, hv, one_mul, mul_one, l2_opNorm_diagonal] using
      hb Uᵀ (U * diagonal d * Vᵀ) V

private lemma polarFrame_error [Nonempty (Fin r)] (q : Polynomial ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hs : ∀ i, 0 < s i) :
    let X := U * diagonal s * Vᵀ
    ‖X.polarFactor - oddPolarPolynomialEval q X‖ = ‖fun i => 1 - oddPolarScalarEval q (s i)‖ := by
  dsimp only
  rw [polarFactor_compact_svd U V s hU hV hs, oddPolarPolynomialEval_factorization q U V s hU hV]
  have he : U * Vᵀ - U * diagonal (fun i => oddPolarScalarEval q (s i)) * Vᵀ =
      U * diagonal (fun i => 1 - oddPolarScalarEval q (s i)) * Vᵀ := by
    have hd : diagonal (fun i => 1 - oddPolarScalarEval q (s i)) =
        1 - diagonal (fun i => oddPolarScalarEval q (s i)) := by
      rw [← diagonal_one', ← diagonal_sub]; rfl
    rw [hd, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  rw [he, polarFrame_diagonal_norm U V hU hV]

private def polarCoordinateFrame (h : r ≤ m) : Matrix (Fin m) (Fin r) ℝ :=
  of fun i j => if i = j.castLE h then 1 else 0

private lemma polarCoordinateFrame_gram (h : r ≤ m) :
    (polarCoordinateFrame h)ᵀ * polarCoordinateFrame h = 1 := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, polarCoordinateFrame, of_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply]
  simp [Fin.ext_iff]

open scoped Matrix.Norms.L2Operator in
/-- Let $m,n\ge 1$ be integers and $0<l\le u$. Among real $m\times n$ matrices whose full
list of $\min(m,n)$ singular values lies in $[l,u]$, the largest spectral-norm distance
between the canonical polar factor and the odd action $p(X)=Xq(X^{\mathsf T}X)$ is
$\max_{x\in[l,u]}|1-xq(x^2)|$, and both maxima are attained. See *The Polar Express*,
arXiv:2505.16932v5, equations (3)–(6) and Appendix E, for the worst-case reduction. A
rectangular diagonal matrix with every singular value equal to a scalar maximizer attains the
matrix maximum. -/
public theorem oddPolarPolynomialEval_worst_case (q : Polynomial ℝ)
    (hm : 0 < m) (hn : 0 < n) {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) :
    let admissible : Set (Matrix (Fin m) (Fin n) ℝ) := {X |
      ∃ (U : Matrix (Fin m) (Fin (min m n)) ℝ) (V : Matrix (Fin n) (Fin (min m n)) ℝ)
        (s : Fin (min m n) → ℝ), Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
        X = U * diagonal s * Vᵀ ∧ ∀ i, s i ∈ Icc l u}
    ∃ e : ℝ, IsGreatest ((fun X => ‖X.polarFactor - oddPolarPolynomialEval q X‖) '' admissible) e ∧
      IsGreatest ((fun x => |1 - oddPolarScalarEval q x|) '' Icc l u) e := by
  let d := fun x : ℝ => |1 - oddPolarScalarEval q x|
  have hd : Continuous d := by
    unfold d oddPolarScalarEval
    exact (continuous_const.sub (continuous_id.mul (q.continuous.comp (continuous_id.pow 2)))).abs
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hlu) hd.continuousOn
  have hr : 0 < min m n := lt_min hm hn
  let : Nonempty (Fin (min m n)) := ⟨⟨0, hr⟩⟩
  let U := polarCoordinateFrame (Nat.min_le_left m n)
  let V := polarCoordinateFrame (Nat.min_le_right m n)
  have hU : Uᵀ * U = 1 := polarCoordinateFrame_gram _
  have hV : Vᵀ * V = 1 := polarCoordinateFrame_gram _
  refine ⟨d x, ⟨?_, ?_⟩, ⟨⟨x, hx, rfl⟩, ?_⟩⟩
  · refine ⟨U * diagonal (fun _ => x) * Vᵀ, ⟨U, V, fun _ => x, hU, hV, rfl, fun _ => hx⟩, ?_⟩
    have h := polarFrame_error q U V (fun _ => x) hU hV (fun _ => hl.trans_le hx.1)
    simpa only [pi_norm_const, Real.norm_eq_abs] using h
  · rintro _ ⟨Z, ⟨U₁, V₁, s, hU₁, hV₁, rfl, hs⟩, rfl⟩
    dsimp only
    rw [polarFrame_error q U₁ V₁ s hU₁ hV₁ fun i => hl.trans_le (hs i).1]
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => (isMaxOn_iff.mp hmax) _ (hs i)
  · rintro _ ⟨y, hy, rfl⟩
    exact (isMaxOn_iff.mp hmax) y hy

end Matrix
