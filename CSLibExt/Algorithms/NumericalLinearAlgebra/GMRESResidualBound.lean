/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.NumericalLinearAlgebra.GMRES
public import Mathlib.Analysis.CStarAlgebra.Matrix

import MathlibExt.Analysis.Matrix.NormalSpectralTheorem

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # The GMRES residual bound for diagonalizable matrices

The existing GMRES polynomial bound measures the residual after applying a normalized
polynomial to the initial residual. A diagonalization over `ℂ` gives an operator norm
bound by the largest modulus of the polynomial on the eigenvalues, times the Euclidean
condition number of the eigenvector matrix. The real polynomial minimum is attained and
is unchanged if complex coefficients are allowed. A unitary diagonalization, available
for normal matrices, removes the condition-number factor.

Reference: Y. Saad, *Iterative Methods for Sparse Linear Systems*, second edition,
SIAM, 2003, §6.11.4, Lemma 6.31 and Proposition 6.32. -/

@[expose] public section

open Matrix Polynomial
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace Cslib.Algorithms.NumericalLinearAlgebra.GMRES

variable {n : ℕ}

private abbrev SquareC (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private def similarity (V : (SquareC n)ˣ) : SquareC n →ₐ[ℂ] SquareC n where
  toFun M := (V : SquareC n) * M * (↑V⁻¹ : SquareC n)
  map_one' := by simp
  map_zero' := by simp
  map_add' M N := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_mul' M N := by
    calc
      _ = (V : SquareC n) * M * ((↑V⁻¹ : SquareC n) * V) * N * (↑V⁻¹ : SquareC n) := by
        simp only [mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by noncomm_ring
  commutes' c := by
    change (V : SquareC n) * algebraMap ℂ (SquareC n) c * (↑V⁻¹ : SquareC n) = _
    rw [← Algebra.commutes c (V : SquareC n), mul_assoc, Units.mul_inv, mul_one]

private lemma aeval_diagonal (e : Fin n → ℂ) (p : ℂ[X]) :
    aeval (diagonal e) p = diagonal (fun j => p.eval (e j)) := by
  change aeval (Matrix.diagonalAlgHom ℂ e) p = Matrix.diagonalAlgHom ℂ (fun j => p.eval (e j))
  rw [aeval_algHom_apply]
  apply congrArg (Matrix.diagonalAlgHom ℂ : (Fin n → ℂ) →ₐ[ℂ] SquareC n)
  funext j
  rw [aeval_fn_apply, aeval_def, Algebra.algebraMap_self, eval₂_id]

private lemma aeval_real_complex (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ[X]) :
    (aeval A p).map Complex.ofRealHom =
      aeval (A.map Complex.ofRealHom) (p.map Complex.ofRealHom) := by
  refine map_aeval_eq_aeval_map (φ := Complex.ofRealHom) (ψ := Complex.ofRealHom.mapMatrix) ?_ p A
  apply RingHom.ext
  intro c
  apply Matrix.ext
  intro i j
  simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.algebraMap_matrix_apply]
  split_ifs <;> simp

private lemma norm_toLp_ofReal (v : Fin n → ℝ) :
    ‖(WithLp.toLp 2 (fun i => (v i : ℂ)) : EuclideanSpace ℂ (Fin n))‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ := by
  simp only [EuclideanSpace.norm_eq, Complex.norm_real]

/-- **GMRES residual bound for one admissible polynomial.** For a real matrix `A` with
complex diagonalization $A=V\operatorname{diag}(e)V^{-1}$, the Euclidean residual of an
`m`-th GMRES iterate is at most $\|V\|_2\|V^{-1}\|_2\max_j|p(e_j)|$ times the initial residual
norm, for every real polynomial `p` of degree at most `m` with $p(0)=1$. The norm of the
vector of polynomial values is the supremum norm (zero for an empty index type). -/
lemma residual_norm_le_of_isGMRESIterate {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ x : Fin n → ℝ} {m : ℕ} (hx : IsGMRESIterate A b x₀ m x)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (e : Fin n → ℂ)
    (hA : A.map Complex.ofRealHom = (V : Matrix (Fin n) (Fin n) ℂ) * diagonal e *
      (↑V⁻¹ : Matrix (Fin n) (Fin n) ℂ))
    (p : ℝ[X]) (hp : p.natDegree ≤ m) (hp0 : p.eval 0 = 1) :
    ‖(WithLp.toLp 2 (b - A *ᵥ x) : EuclideanSpace ℝ (Fin n))‖ ≤
      ‖(V : Matrix (Fin n) (Fin n) ℂ)‖ * ‖(↑V⁻¹ : Matrix (Fin n) (Fin n) ℂ)‖ *
        ‖(fun j => (p.map Complex.ofRealHom).eval (e j))‖ *
        ‖(WithLp.toLp 2 (b - A *ᵥ x₀) : EuclideanSpace ℝ (Fin n))‖ := by
  let r : Fin n → ℝ := b - A *ᵥ x₀
  have hr : ‖(WithLp.toLp 2 (b - A *ᵥ x) : EuclideanSpace ℝ (Fin n))‖ ≤
      ‖(WithLp.toLp 2 (aeval A p *ᵥ r) : EuclideanSpace ℝ (Fin n))‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simpa only [Cslib.MachineLearning.LeastSquares.rss, dotProduct, ← pow_two,
      EuclideanSpace.real_norm_sq_eq, PiLp.toLp_apply, r] using rss_le_of_isGMRESIterate hx p hp hp0
  have hcast : (fun j => ((aeval A p *ᵥ r) j : ℂ)) =
      (aeval (A.map Complex.ofRealHom) (p.map Complex.ofRealHom)) *ᵥ (fun j => (r j : ℂ)) := by
    rw [← aeval_real_complex]
    funext j
    exact RingHom.map_mulVec Complex.ofRealHom (aeval A p) r j
  have hpA : aeval (A.map Complex.ofRealHom) (p.map Complex.ofRealHom) =
      (V : SquareC n) * diagonal (fun j => (p.map Complex.ofRealHom).eval (e j)) *
        (↑V⁻¹ : SquareC n) := by
    rw [show A.map Complex.ofRealHom = similarity V (diagonal e) from hA,
      aeval_algHom_apply, aeval_diagonal]
    rfl
  have hnorm : ‖aeval (A.map Complex.ofRealHom) (p.map Complex.ofRealHom)‖ ≤
      ‖(V : SquareC n)‖ * ‖(↑V⁻¹ : SquareC n)‖ *
        ‖(fun j => (p.map Complex.ofRealHom).eval (e j))‖ := by
    rw [hpA]
    let d : Fin n → ℂ := fun j => (p.map Complex.ofRealHom).eval (e j)
    calc
      _ ≤ (‖(V : SquareC n)‖ * ‖diagonal d‖) * ‖(↑V⁻¹ : SquareC n)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = _ := by rw [l2_opNorm_diagonal, mul_right_comm]
  refine hr.trans ?_
  rw [← norm_toLp_ofReal (aeval A p *ᵥ r), hcast]
  have hab := l2_opNorm_mulVec (aeval (A.map Complex.ofRealHom) (p.map Complex.ofRealHom))
    (WithLp.toLp 2 (fun j => (r j : ℂ)) : EuclideanSpace ℂ (Fin n))
  exact hab.trans (by rw [norm_toLp_ofReal]; exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

private lemma eval_real_polynomial_values (e : Fin n → ℂ) (p : ℝ[X]) :
    aeval e p = fun j => (p.map Complex.ofRealHom).eval (e j) := by
  funext j
  calc
    _ = aeval (e j) p :=
      (aeval_algHom_apply (Pi.evalAlgHom ℝ (fun _ : Fin n => ℂ) j) e p).symm
    _ = _ := (eval_map_algebraMap p (e j)).symm

/-- **Attainment of the real polynomial minimum.** At any finite list of complex points `e`,
there is a real polynomial of degree at most `m`, with constant term `1`, whose maximum
modulus on the list is no larger than that of any other such real polynomial. The supremum
norm of its evaluations is interpreted as zero when the list is empty. -/
lemma exists_minimizing_real_polynomial (e : Fin n → ℂ) (m : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ m ∧ p.eval 0 = 1 ∧
      ∀ q : ℝ[X], q.natDegree ≤ m → q.eval 0 = 1 →
        ‖(fun j => (p.map Complex.ofRealHom).eval (e j))‖ ≤
          ‖(fun j => (q.map Complex.ofRealHom).eval (e j))‖ := by
  let f : ℝ[X] →ₗ[ℝ] (Fin n → ℂ) := (aeval e).toLinearMap
  let D : Submodule ℝ ℝ[X] := degreeLE ℝ m ⊓ LinearMap.ker (lcoeff ℝ 0)
  let S : Submodule ℝ (Fin n → ℂ) := D.map f
  have hD (q : ℝ[X]) : q ∈ D ↔ q.natDegree ≤ m ∧ q.eval 0 = 0 := by
    simp only [D, Submodule.mem_inf, mem_degreeLE, ← natDegree_le_iff_degree_le,
      LinearMap.mem_ker, lcoeff_apply, coeff_zero_eq_eval_zero]
  obtain ⟨v, hv, hmin⟩ := S.isClosed_of_finiteDimensional.exists_infDist_eq_dist
    (show (S : Set (Fin n → ℂ)).Nonempty from ⟨0, S.zero_mem⟩) (-(1 : Fin n → ℂ))
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hv
  rcases (hD p).1 hp with ⟨hdeg, hzero⟩
  refine ⟨p + 1, natDegree_add_le_of_degree_le hdeg (by simp), by simp [hzero], ?_⟩
  intro q hq hq0
  have hqD : q - 1 ∈ D := (hD _).2 ⟨(natDegree_sub_le _ _).trans (by simpa using hq),
    by simp [hq0]⟩
  have hd (a : ℝ[X]) : dist (-(1 : Fin n → ℂ)) (f a) = ‖f (a + 1)‖ := by
    rw [map_add, dist_comm, dist_eq_norm, sub_neg_eq_add]
    have h1 : f 1 = 1 := map_one (aeval e)
    rw [h1]
  have h := Metric.infDist_le_dist_of_mem (x := -(1 : Fin n → ℂ))
    (show f (q - 1) ∈ (S : Set (Fin n → ℂ)) from Submodule.mem_map_of_mem hqD)
  rw [hmin, hd, hd, sub_add_cancel] at h
  change ‖aeval e (p + 1)‖ ≤ ‖aeval e q‖ at h
  simpa only [eval_real_polynomial_values] using h

private lemma mem_spectrum_diagonal_iff (e : Fin n → ℂ) (z : ℂ) :
    z ∈ spectrum ℂ (diagonal e) ↔ z ∈ Set.range e := by
  rw [spectrum.mem_iff, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_sub, Matrix.isUnit_diagonal]
  change (¬ IsUnit (fun j => z - e j)) ↔ _
  simp [Pi.isUnit_iff, isUnit_iff_ne_zero, sub_eq_zero, eq_comm]

/-- **Conjugate eigenvalues in a real diagonalizable matrix.** Every conjugate of an eigenvalue
listed by a complex diagonalization of a real matrix also occurs in the list. -/
lemma diagonalization_eigenvalues_conj_closed (A : Matrix (Fin n) (Fin n) ℝ)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (e : Fin n → ℂ)
    (hA : A.map Complex.ofRealHom = (V : Matrix (Fin n) (Fin n) ℂ) * diagonal e *
      (↑V⁻¹ : Matrix (Fin n) (Fin n) ℂ)) :
    ∀ i : Fin n, ∃ j : Fin n, e j = conj (e i) := by
  have hs : spectrum ℂ (A.map Complex.ofRealHom) = spectrum ℂ (diagonal e) := by
    rw [hA, spectrum.units_conjugate]
  let c : SquareC n ≃+* SquareC n := Complex.conjAe.toRingEquiv.mapMatrix
  have h1 (z : ℂ) : c (algebraMap ℂ (SquareC n) z) = algebraMap ℂ (SquareC n) (conj z) := by
    apply Matrix.ext
    intro i j
    change conj ((algebraMap ℂ (SquareC n) z) i j) = _
    simp only [Matrix.algebraMap_matrix_apply, Algebra.algebraMap_self_apply]
    split_ifs <;> simp
  have h2 : c (A.map Complex.ofRealHom) = A.map Complex.ofRealHom := by
    apply Matrix.ext
    intro i j
    exact Complex.conj_ofReal (A i j)
  intro i
  have hi : e i ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
    rw [hs, mem_spectrum_diagonal_iff]
    exact ⟨i, rfl⟩
  have hz : conj (e i) ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
    rw [spectrum.mem_iff] at hi ⊢
    intro hu
    apply hi
    have he : c (algebraMap ℂ (SquareC n) (e i) - A.map Complex.ofRealHom) =
        algebraMap ℂ (SquareC n) (conj (e i)) - A.map Complex.ofRealHom := by
      rw [map_sub, h1, h2]
    rw [← he] at hu
    have hback : IsUnit (c.symm (c (algebraMap ℂ (SquareC n) (e i) -
        A.map Complex.ofRealHom))) := hu.map c.symm.toMonoidHom
    rwa [RingEquiv.symm_apply_apply] at hback
  rwa [hs, mem_spectrum_diagonal_iff] at hz

private lemma exists_real_polynomial_le_complex {e : Fin n → ℂ} (m : ℕ)
    (hconj : ∀ i : Fin n, ∃ j : Fin n, e j = conj (e i))
    (q : ℂ[X]) (hq : q.natDegree ≤ m) (hq0 : q.eval 0 = 1) :
    ∃ p : ℝ[X], p.natDegree ≤ m ∧ p.eval 0 = 1 ∧
      ‖(fun i => (p.map Complex.ofRealHom).eval (e i))‖ ≤ ‖(fun i => q.eval (e i))‖ := by
  let p : ℝ[X] := ∑ i ∈ Finset.range (m + 1), monomial i (q.coeff i).re
  have hpcoeff (i : ℕ) : p.coeff i = (q.coeff i).re := by
    simp only [p, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_range, Nat.lt_succ_iff]
    split_ifs with hi
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq (lt_of_not_ge hi)), Complex.zero_re]
  have hpdeg : p.natDegree ≤ m := by
    apply natDegree_le_iff_coeff_eq_zero.2
    intro i hi
    rw [hpcoeff, coeff_eq_zero_of_natDegree_lt (hq.trans_lt hi), Complex.zero_re]
  have hp0 : p.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, hpcoeff, coeff_zero_eq_eval_zero, hq0, Complex.one_re]
  have hpoly : p.map Complex.ofRealHom = (2 : ℂ)⁻¹ • (q + q.map (starRingEnd ℂ)) := by
    ext i
    simp only [coeff_map, hpcoeff, Polynomial.smul_eq_C_mul, coeff_C_mul, coeff_add]
    change ((q.coeff i).re : ℂ) = (2 : ℂ)⁻¹ * (q.coeff i + conj (q.coeff i))
    rw [RCLike.add_conj]
    change ((q.coeff i).re : ℂ) = (2 : ℂ)⁻¹ * (2 * (q.coeff i).re)
    ring
  have hval (z : ℂ) : (p.map Complex.ofRealHom).eval z =
      (2 : ℂ)⁻¹ * (q.eval z + conj (q.eval (conj z))) := by
    rw [hpoly, eval_smul, eval_add, smul_eq_mul]
    have h := eval_map_apply (p := q) (starRingEnd ℂ) (conj z)
    simpa only [starRingEnd_apply, star_star] using
      congrArg (fun w => (2 : ℂ)⁻¹ * (q.eval z + w)) h
  refine ⟨p, hpdeg, hp0, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_⟩
  obtain ⟨j, hj⟩ := hconj i
  let d : Fin n → ℂ := fun j => q.eval (e j)
  change ‖(p.map Complex.ofRealHom).eval (e i)‖ ≤ ‖d‖
  have hhalf : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by
    rw [norm_inv, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  rw [hval, norm_mul, hhalf, ← hj]
  calc
    _ ≤ (2 : ℝ)⁻¹ * (‖d‖ + ‖d‖) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_conj]
      exact add_le_add (norm_le_pi_norm d i) (norm_le_pi_norm d j)
    _ = _ := by ring

private lemma norm_matrix_le_one_of_mem_unitary {U : SquareC n} (hU : U ∈ unitary (SquareC n)) :
    ‖U‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial (SquareC n) with h | h
  · rw [Subsingleton.elim U 0, norm_zero]
    exact zero_le_one
  · rw [CStarRing.norm_of_mem_unitary hU]

/-- **Optimal spectral polynomial factor for GMRES.** For a finite list `e` of complex points
and a nonnegative integer `m`, this factor is the infimum of $\max_j |p(e_j)|$ over real
polynomials `p` of degree at most `m` with $p(0)=1$. The maximum means the supremum norm
of the vector with entries $p(e_j)$, taken as zero for an empty list. The infimum is
attained. In the GMRES bound, `e` is the list of diagonal eigenvalues of the matrix. -/
noncomputable def spectralPolynomialFactor (e : Fin n → ℂ) (m : ℕ) : ℝ :=
  sInf { t : ℝ | ∃ p : ℝ[X], p.natDegree ≤ m ∧ p.eval 0 = 1 ∧
    t = ‖(fun j => (p.map Complex.ofRealHom).eval (e j))‖ }

/-- **GMRES residual bound for diagonalizable matrices.** Suppose a real matrix `A` has
complex diagonalization $A=V\operatorname{diag}(e)V^{-1}$, and `x` is an `m`-th GMRES
iterate for $Ax=b$ from `x₀`. Its Euclidean residual is at most
$\|V\|_2\|V^{-1}\|_2\,\epsilon(m)\,\|b-Ax_0\|_2$, where $\epsilon(m)$ is the minimum of
$\max_i|p(e_i)|$ over real polynomials of degree at most `m` with $p(0)=1$. A real
minimizer exists and its complexification also minimizes over normalized complex
polynomials of degree at most `m`. For a unitary diagonalization the condition-number
factor is unnecessary. -/
lemma gmres_residual_bound_diagonalizable {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ x : Fin n → ℝ} {m : ℕ} (hx : IsGMRESIterate A b x₀ m x)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (e : Fin n → ℂ)
    (hA : A.map Complex.ofRealHom = (V : Matrix (Fin n) (Fin n) ℂ) * diagonal e *
      (↑V⁻¹ : Matrix (Fin n) (Fin n) ℂ)) :
    (∃ p : ℝ[X], p.natDegree ≤ m ∧ p.eval 0 = 1 ∧
      ‖(fun j => (p.map Complex.ofRealHom).eval (e j))‖ = spectralPolynomialFactor e m) ∧
    (∀ q : ℂ[X], q.natDegree ≤ m → q.eval 0 = 1 →
      spectralPolynomialFactor e m ≤ ‖(fun j => q.eval (e j))‖) ∧
    (‖(WithLp.toLp 2 (b - A *ᵥ x) : EuclideanSpace ℝ (Fin n))‖ ≤
      ‖(V : Matrix (Fin n) (Fin n) ℂ)‖ * ‖(↑V⁻¹ : Matrix (Fin n) (Fin n) ℂ)‖ *
        spectralPolynomialFactor e m * ‖(WithLp.toLp 2 (b - A *ᵥ x₀) : EuclideanSpace ℝ (Fin n))‖) ∧
    ((V : Matrix (Fin n) (Fin n) ℂ) ∈ unitary (Matrix (Fin n) (Fin n) ℂ) →
      ‖(WithLp.toLp 2 (b - A *ᵥ x) : EuclideanSpace ℝ (Fin n))‖ ≤
        spectralPolynomialFactor e m *
          ‖(WithLp.toLp 2 (b - A *ᵥ x₀) : EuclideanSpace ℝ (Fin n))‖) := by
  obtain ⟨p, hp, hp0, hmin⟩ := exists_minimizing_real_polynomial e m
  let v := ‖(fun j => (p.map Complex.ofRealHom).eval (e j))‖
  have hle : IsLeast { t : ℝ | ∃ q : ℝ[X], q.natDegree ≤ m ∧ q.eval 0 = 1 ∧
      t = ‖(fun j => (q.map Complex.ofRealHom).eval (e j))‖ } v := by
    refine ⟨⟨p, hp, hp0, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, hq0, rfl⟩
    exact hmin q hq hq0
  have hε : spectralPolynomialFactor e m = v := hle.csInf_eq
  have hb := residual_norm_le_of_isGMRESIterate hx V e hA p hp hp0
  change _ ≤ _ * v * _ at hb
  rw [← hε] at hb
  refine ⟨⟨p, hp, hp0, hε.symm⟩, ?_, hb, ?_⟩
  · intro q hq hq0
    obtain ⟨r, hr, hr0, hqr⟩ := exists_real_polynomial_le_complex m
      (diagonalization_eigenvalues_conj_closed A V e hA) q hq hq0
    rw [hε]
    exact (hmin r hr hr0).trans hqr
  · intro hV
    have hinv : (↑V⁻¹ : SquareC n) = star (V : SquareC n) :=
      (left_inv_eq_right_inv (Unitary.star_mul_self_of_mem hV) V.mul_inv).symm
    have hV' := norm_matrix_le_one_of_mem_unitary hV
    have hVi : ‖(↑V⁻¹ : SquareC n)‖ ≤ 1 := by rwa [hinv, norm_star]
    have hκ : ‖(V : SquareC n)‖ * ‖(↑V⁻¹ : SquareC n)‖ ≤ 1 := by
      simpa only [one_mul] using mul_le_mul hV' hVi (norm_nonneg _) zero_le_one
    have hε' : 0 ≤ spectralPolynomialFactor e m := hε.symm ▸ norm_nonneg _
    let r₀ := (WithLp.toLp 2 (b - A *ᵥ x₀) : EuclideanSpace ℝ (Fin n))
    refine hb.trans ?_
    change _ * _ * spectralPolynomialFactor e m * ‖r₀‖ ≤ _
    rw [mul_assoc _ _ ‖r₀‖]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hκ (mul_nonneg hε' (norm_nonneg r₀))

/-- **GMRES residual bound for normal matrices.** A real matrix whose complexification
is normal admits a unitary diagonalization. On its diagonal eigenvalue list `e`, the
Euclidean residual of an `m`-th GMRES iterate is bounded by the optimal spectral
polynomial factor times the Euclidean norm of the initial residual. -/
lemma gmres_residual_bound_normal {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ x : Fin n → ℝ} {m : ℕ} (hx : IsGMRESIterate A b x₀ m x)
    (hA : IsStarNormal (A.map Complex.ofRealHom)) :
    ∃ (V : unitary (Matrix (Fin n) (Fin n) ℂ)) (e : Fin n → ℂ),
      A.map Complex.ofRealHom = (V : Matrix (Fin n) (Fin n) ℂ) * diagonal e *
        (↑V⁻¹ : Matrix (Fin n) (Fin n) ℂ) ∧
      ‖(WithLp.toLp 2 (b - A *ᵥ x) : EuclideanSpace ℝ (Fin n))‖ ≤
        spectralPolynomialFactor e m *
          ‖(WithLp.toLp 2 (b - A *ᵥ x₀) : EuclideanSpace ℝ (Fin n))‖ := by
  obtain ⟨U, hU, e, he⟩ := Matrix.exists_unitary_diagonal_of_isStarNormal hA
  let V : unitary (SquareC n) := ⟨U, hU⟩
  have hV : A.map Complex.ofRealHom = (V : SquareC n) * diagonal e * (↑V⁻¹ : SquareC n) := by
    change _ = U * diagonal e * star U
    rw [← he]
    calc
      _ = (U * star U) * A.map Complex.ofRealHom * (U * star U) := by
        rw [Unitary.mul_star_self_of_mem hU, one_mul, mul_one]
      _ = _ := by noncomm_ring
  exact ⟨V, e, hV,
    (gmres_residual_bound_diagonalizable hx (Unitary.toUnits V) e hV).2.2.2 hU⟩

end Cslib.Algorithms.NumericalLinearAlgebra.GMRES
