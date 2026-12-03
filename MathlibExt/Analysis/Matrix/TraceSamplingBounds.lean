/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Matrix bounds for trace sampling

The two matrix norms used below are the Frobenius and Euclidean operator norms.
See Martinsson and Tropp, *Randomized numerical linear algebra: foundations and algorithms*,
§§2.6 and 4.2.
-/

@[expose] public section

noncomputable section

namespace Matrix
namespace TraceSampling

variable {n : ℕ}

/-- Sum over the entries strictly above the main diagonal. -/
def upperSum (f : Fin n → Fin n → ℝ) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), f p.1 p.2

/-- Splitting a symmetric array into its diagonal and two equal triangular sums. -/
theorem sum_split (f : Fin n → Fin n → ℝ) (hs : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = ∑ i, f i i + 2 * upperSum f := by
  let u (i j : Fin n) := if i < j then f i j else 0
  have h (i j : Fin n) : f i j = (if i = j then f i j else 0) + u i j + u j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [u, hij, hij.ne, hij.asymm]
    · simp [u]
    · simp [u, hji, hji.ne', hji.asymm, hs]
  have hu : upperSum f = ∑ i, ∑ j, u i j := by
    rw [upperSum, Finset.sum_filter, Fintype.sum_prod_type]
  calc
    _ = ∑ i, ∑ j, ((if i = j then f i j else 0) + u i j + u j i) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [hu, Finset.sum_comm (f := fun i j => u j i)]
      simp
      ring

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm as the sum of squared entries. -/
theorem frobenius_sq (A : Matrix (Fin n) (Fin n) ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs]

open scoped Matrix.Norms.L2Operator

private theorem norm_eq_eigenvalues {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian) :
    ‖A‖ = ‖h.eigenvalues‖ := by
  conv_lhs => rw [h.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  rfl

private theorem trace_sq_spectral {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian) :
    (A * A).trace = ∑ i, h.eigenvalues i ^ 2 := by
  let U := h.eigenvectorUnitary
  let C := Unitary.conjStarAlgAut ℝ _ U
  have hd : A = C (diagonal h.eigenvalues) := h.spectral_theorem
  calc
    (A * A).trace = (C (diagonal h.eigenvalues * diagonal h.eigenvalues)).trace := by
      rw [map_mul, ← hd]
    _ = _ := by
      simp only [C, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
        one_mul, diagonal_mul_diagonal, trace_diagonal, sq]

/-- For a symmetric real matrix, the trace of its square is its squared Frobenius norm. -/
theorem trace_mul_self {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsSymm) :
    (A * A).trace = ∑ i, ∑ j, A i j ^ 2 := by
  change (∑ i, ∑ j, A i j * A j i) = _
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h.apply i j, sq]

/-- The diagonal squares of a nonzero positive semidefinite matrix have positive sum. -/
theorem diag_sq_pos {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosSemidef) (hne : A ≠ 0) :
    0 < ∑ i, A i i ^ 2 := by
  apply lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro hz
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (A i i))).1 hz.symm
  apply hne <| h.trace_eq_zero_iff.mp ?_
  exact Finset.sum_eq_zero fun i hi => by simpa using hall i hi

/-- Spectral bounds underlying the intrinsic dimension and trace-sampling variance. -/
theorem spectral_bounds {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosSemidef) :
    ‖A‖ ≤ A.trace ∧ A.trace ≤ A.rank * ‖A‖ ∧ (A * A).trace ≤ ‖A‖ * A.trace := by
  let e := h.1.eigenvalues
  have he (i) : 0 ≤ e i := h.eigenvalues_nonneg i
  have ht : A.trace = ∑ i, e i := h.1.trace_eq_sum_eigenvalues
  have hN := norm_eq_eigenvalues h.1
  have heN (i) : e i ≤ ‖A‖ := by
    rw [hN]; simpa [Real.norm_eq_abs, abs_of_nonneg (he i)] using norm_le_pi_norm e i
  constructor
  · rw [hN, ht]
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => he i)).2
    intro i
    change ‖e i‖ ≤ _
    simpa [Real.norm_eq_abs, abs_of_nonneg (he i)] using
      Finset.single_le_sum (f := e) (fun j _ => he j) (Finset.mem_univ i)
  constructor
  · rw [ht, h.1.rank_eq_card_non_zero_eigs]
    calc
      ∑ i, e i = ∑ i ∈ Finset.univ.filter (fun i => e i ≠ 0), e i := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ => by split <;> simp_all
      _ = ∑ i : {i // e i ≠ 0}, e i := Finset.sum_subtype _ (by simp) _
      _ ≤ ∑ _i : {i // e i ≠ 0}, ‖A‖ := Finset.sum_le_sum fun i _ => heN i
      _ = _ := by simp [e]
  · rw [trace_sq_spectral h.1, ht, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [sq] using mul_le_mul_of_nonneg_right (heN i) (he i)

end TraceSampling
end Matrix
