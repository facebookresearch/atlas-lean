/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.PowerBasis
import Mathlib.Tactic.FunProp
import MathlibExt.Analysis.Matrix.DeterminantDerivative

/-!
# Rank of the characteristic-coefficient derivative at a nilpotent matrix

Vary all entries of a real matrix, and list the nonleading coefficients of its characteristic
polynomial in increasing order of degree. At a nilpotent matrix the coordinate derivatives are
negative trace pairings with successive matrix powers, in reverse order. Their span has dimension
equal to the nilpotency index; this determines the rank even when the derivative is not surjective.
-/

namespace CharpolyJacobian

section

open Matrix Polynomial
open scoped Matrix.Norms.Elementwise

variable {n : ℕ}

private lemma differentiableAt_coeffs (A : Matrix (Fin n) (Fin n) ℝ) :
    DifferentiableAt ℝ (fun M : Matrix (Fin n) (Fin n) ℝ ↦
      fun k : Fin n ↦ M.charpoly.coeff k) A := by
  have hentry (i j : Fin n) :
      DifferentiableAt ℝ (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) A := by
    change DifferentiableAt ℝ (fun M : Fin n → Fin n → ℝ ↦ M i j) (A : Fin n → Fin n → ℝ)
    fun_prop
  apply differentiableAt_pi.mpr
  intro k
  have hminor (M : Matrix (Fin n) (Fin n) ℝ) :=
    M.charpoly_coeff_eq_sum_minors (n - k.val) (by simp)
  simp only [Fintype.card_fin, Nat.sub_sub_self k.isLt.le] at hminor
  simp_rw [hminor]
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.fun_sum
  intro s _
  simp only [Matrix.det_apply', Matrix.submatrix_apply]
  apply DifferentiableAt.fun_sum
  intro σ _
  apply DifferentiableAt.const_mul
  exact (HasFDerivAt.finsetProd fun i _ ↦ (hentry (σ i) i).hasFDerivAt).differentiableAt

private lemma eval_split (M : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) :
    M.charpoly.eval x = (∑ i : Fin n, M.charpoly.coeff i * x ^ i.val) + x ^ n := by
  have htop : M.charpoly.coeff n = 1 := by simpa using M.charpoly_monic.coeff_natDegree
  rw [eval_eq_sum_range, charpoly_natDegree_eq_dim, Fintype.card_fin, Finset.sum_range_succ,
    htop, one_mul, Fin.sum_univ_eq_sum_range (fun j ↦ M.charpoly.coeff j * x ^ j) n]

/- Evaluating the derivative of the lower characteristic coefficients in direction `H`
amounts to applying Jacobi's formula to `det (xI - A)`. -/
private lemma eval_jacobian (A H : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) :
    (∑ i : Fin n, (fderiv ℝ (fun M : Matrix (Fin n) (Fin n) ℝ ↦
      fun k : Fin n ↦ M.charpoly.coeff k) A H) i * x ^ i.val) =
      -((Matrix.scalar (Fin n) x - A).adjugate * H).trace := by
  let C₀ := fun M : Matrix (Fin n) (Fin n) ℝ ↦ fun k : Fin n ↦ M.charpoly.coeff k
  let B := fun s : ℝ ↦ A + s • H
  have hB : HasDerivAt B H 0 := by
    change HasDerivAt (fun s : ℝ ↦ fun i j : Fin n ↦ A i j + s * H i j) (fun i j ↦ H i j) 0
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (H i j)).const_add (A i j))
  have hC : HasDerivAt (C₀ ∘ B) (fderiv ℝ C₀ A H) 0 :=
    (differentiableAt_coeffs A).hasFDerivAt.comp_hasDerivAt_of_eq 0 hB (by simp [B])
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin n, C₀ (B s) i * x ^ i.val)
      (∑ i : Fin n, fderiv ℝ C₀ A H i * x ^ i.val) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hC i).mul_const _
  have heval : HasDerivAt (fun s ↦ (B s).charpoly.eval x)
      (∑ i : Fin n, fderiv ℝ C₀ A H i * x ^ i.val) 0 := by
    simpa only [eval_split, C₀] using hsum.add_const (x ^ n)
  have hsub := hB.const_sub (Matrix.scalar (Fin n) x)
  rw [← heval.deriv]
  simp_rw [Matrix.eval_charpoly]
  rw [Matrix.deriv_det_eq_trace_adjugate_mul _ _ hsub.differentiableAt]
  erw [hsub.deriv]
  simp [B]

end

section

open Matrix Polynomial

/- Away from zero, the adjugate of `xI - N` is a finite geometric sum. -/
private theorem nil_adjugate_eval {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) (hN : IsNilpotent N)
    (x : ℝ) (hx : x ≠ 0) :
    (Matrix.scalar (Fin n) x - N).adjugate = ∑ i : Fin n, x ^ i.val • N ^ (n - 1 - i.val) := by
  have hχ : N.charpoly = X ^ n := by
    simpa using sub_eq_zero.mp (N.isNilpotent_charpoly_sub_pow_of_isNilpotent hN).eq_zero
  have hpow : N ^ n = 0 := by simpa [hχ] using N.aeval_self_charpoly
  let A := Matrix.scalar (Fin n) x - N
  let S := ∑ i : Fin n, x ^ i.val • N ^ (n - 1 - i.val)
  have hdet : A.det = x ^ n := by
    dsimp only [A]
    rw [← Matrix.eval_charpoly, hχ]
    simp
  have hscalar (k : ℕ) : (Matrix.scalar (Fin n) x) ^ k = x ^ k • 1 := by
    rw [← map_pow, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have hcomm := Matrix.scalar_commute x (Commute.all x) N
  have hgeom : A * S = x ^ n • 1 := by
    simpa only [A, S, Finset.sum_range, hscalar, Matrix.smul_mul, one_mul, hpow,
      sub_zero] using hcomm.mul_geom_sum₂ n
  have hscaled : x ^ n • A.adjugate = x ^ n • S := calc
    x ^ n • A.adjugate = A.adjugate * (A * S) := by rw [hgeom, Matrix.mul_smul, mul_one]
    _ = (A.adjugate * A) * S := (mul_assoc _ _ _).symm
    _ = x ^ n • S := by rw [Matrix.adjugate_mul, hdet, Matrix.smul_mul, one_mul]
  simpa only [smul_smul, inv_mul_cancel₀ (pow_ne_zero n hx), one_smul] using
    congrArg ((x ^ n)⁻¹ • ·) hscaled

/- Trace the adjugate identity after multiplying on the right by an arbitrary matrix. -/
private theorem nil_trace_eval {n : ℕ} (N H : Matrix (Fin n) (Fin n) ℝ)
    (hN : IsNilpotent N) (x : ℝ) (hx : x ≠ 0) :
    ((Matrix.scalar (Fin n) x - N).adjugate * H).trace =
      ∑ i : Fin n, (N ^ (n - 1 - i.val) * H).trace * x ^ i.val := by
  rw [nil_adjugate_eval N hN x hx, Matrix.sum_mul, Matrix.trace_sum]
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_comm]

end

section

open Polynomial

private theorem minpoly_eq_X_pow_class (K : Type*) [Field K] {A : Type*} [Ring A]
    [Algebra K A] {x : A} (hx : IsNilpotent x) : minpoly K x = X ^ nilpotencyClass x := by
  have hroot : aeval x ((X : K[X]) ^ nilpotencyClass x) = 0 := by
    simpa only [map_pow, aeval_X] using pow_nilpotencyClass hx
  have hint : IsIntegral K x := ⟨_, monic_X_pow _, hroot⟩
  obtain ⟨d, hd, hassoc⟩ := (dvd_prime_pow (prime_X (R := K)) _).mp (minpoly.dvd K x hroot)
  have hmin := eq_of_monic_of_associated (minpoly.monic hint) (monic_X_pow d) hassoc
  have hxd : x ^ d = 0 := by simpa only [hmin, map_pow, aeval_X] using minpoly.aeval K x
  have hclass : nilpotencyClass x ≤ d := Nat.sInf_le (s := {j : ℕ | x ^ j = 0}) hxd
  simpa only [hd.antisymm hclass] using hmin

/- The first `n` powers of a nilpotent `n × n` matrix span a space of dimension equal
    to its nilpotency class, even when the powers are listed in reverse order. -/
private theorem power_span {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) (hN : IsNilpotent N) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : Fin n ↦ N ^ (n - 1 - i.val)))) =
      nilpotencyClass N := by
  let k := nilpotencyClass N
  have hchar : N.charpoly = X ^ n := by
    simpa only [Fintype.card_fin] using sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp
      (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hN))
  have hn : N ^ n = 0 := by simpa only [hchar, map_pow, aeval_X] using N.aeval_self_charpoly
  have hkn : k ≤ n := Nat.sInf_le (s := {j : ℕ | N ^ j = 0}) hn
  have hdeg : (minpoly ℝ N).natDegree = k := by
    rw [minpoly_eq_X_pow_class ℝ hN, natDegree_X_pow]
  have hind : LinearIndependent ℝ (fun i : Fin k ↦ N ^ i.val) := by
    rw [← hdeg]
    exact linearIndependent_pow N
  have hspan : Submodule.span ℝ (Set.range (fun i : Fin n ↦ N ^ (n - 1 - i.val))) =
      Submodule.span ℝ (Set.range (fun i : Fin k ↦ N ^ i.val)) := by
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨i, rfl⟩
      by_cases hi : n - 1 - i.val < k
      · exact Submodule.subset_span ⟨⟨_, hi⟩, rfl⟩
      · change N ^ (n - 1 - i.val) ∈ Submodule.span ℝ _
        rw [pow_eq_zero_of_le (le_of_not_gt hi) (pow_nilpotencyClass hN)]
        exact Submodule.zero_mem _
    · rintro _ ⟨i, rfl⟩
      apply Submodule.subset_span
      refine ⟨(i.castLE hkn).rev, ?_⟩
      simp only [Fin.val_rev, Fin.val_castLE]
      congr 1
      omega
  rw [hspan, finrank_span_eq_card hind, Fintype.card_fin]

end

section

/- The rank of the simultaneous negative trace pairings is the dimension of the span
of their coefficient matrices. -/
private theorem coordinate_rank {n d : ℕ} (B : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin d → ℝ))
    (hD : ∀ H i, D H i = -(B i * H).trace) :
    Module.finrank ℝ (LinearMap.range D) = Module.finrank ℝ (Submodule.span ℝ (Set.range B)) := by
  let A := Matrix (Fin n) (Fin n) ℝ
  let T : A →ₗ[ℝ] Module.Dual ℝ A :=
    (LinearMap.mul ℝ A).compr₂ (-Matrix.traceLinearMap (Fin n) ℝ ℝ)
  have hT : Function.Injective T := by
    intro X Y h
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro H
    exact neg_injective (LinearMap.congr_fun h H)
  let c := (Pi.basisFun ℝ (Fin d)).dualBasis
  have hcoord : D.dualMap ∘ c = T ∘ B := by
    funext i
    apply LinearMap.ext
    intro H
    change (Pi.basisFun ℝ (Fin d)).dualBasis i (D H) = -(B i * H).trace
    simpa only [Module.Basis.dualBasis_apply, Pi.basisFun_repr] using hD H i
  have hrange : LinearMap.range D.dualMap = (Submodule.span ℝ (Set.range B)).map T := by
    rw [← Submodule.map_top, ← c.span_eq]
    simp only [Submodule.map_span, ← Set.range_comp, hcoord]
  rw [← LinearMap.finrank_range_dualMap_eq_finrank_range D, hrange]
  exact (Submodule.equivMapOfInjective T hT _).finrank_eq.symm

end

section

open Polynomial Finset

-- The leading coefficient has zero variation; these polynomials have degree less than n.
private lemma recover_coordinates {n : ℕ} (v w : Fin n → ℝ)
    (he : ∀ x : ℝ, x ≠ 0 → (∑ j, v j * x ^ j.val) = -(∑ j, w j * x ^ j.val)) :
    ∀ i, v i = -(w i) := by
  let poly (c : Fin n → ℝ) := ∑ j, C (c j) * X ^ j.val
  have hc (c : Fin n → ℝ) (i : Fin n) : (poly c).coeff i.val = c i := by
    simp [poly, coeff_X_pow, Fin.val_eq_val]
  have hp : poly v = -poly w := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Finite.infinite_compl (s := ({0} : Set ℝ)) (by simp)).mono ?_
    intro x hx
    simpa [poly, Polynomial.eval_finsetSum] using he x (by simpa using hx)
  intro i
  simpa only [Polynomial.coeff_neg, hc] using congrArg (fun q : ℝ[X] ↦ q.coeff i.val) hp

end

end CharpolyJacobian

namespace Matrix

open Module CharpolyJacobian
open scoped Matrix.Norms.Elementwise

/-- **Directional derivatives of the characteristic coefficients at a nilpotent matrix.**
Let $N$ be a real nilpotent matrix of order $n$ and let $H$ be any real matrix of the same size.
The derivative of the coefficient of $X^i$ in the direction $H$ is
$-\operatorname{tr}(N^{n-1-i}H)$ for each $0\le i<n$. -/
public theorem fderiv_charpoly_coeff_apply_of_isNilpotent {n : ℕ}
    (N H : Matrix (Fin n) (Fin n) ℝ) (hN : IsNilpotent N) (i : Fin n) :
    fderiv ℝ (fun M : Matrix (Fin n) (Fin n) ℝ ↦ fun k : Fin n ↦ M.charpoly.coeff k) N H i =
      -(N ^ (n - 1 - i.val) * H).trace := by
  apply recover_coordinates _ (fun k : Fin n ↦ (N ^ (n - 1 - k.val) * H).trace) _ i
  intro x hx
  rw [eval_jacobian, nil_trace_eval N H hN x hx]

/-- **Rank of the characteristic-coefficient Jacobian at a nilpotent matrix.**
For a real nilpotent matrix, the derivative of its nonleading characteristic coefficients with
respect to all matrix entries has rank equal to its nilpotency index, the least $k$ with
$N^k=0$. The directions are not restricted to the nonzero entries of $N$. -/
public theorem finrank_range_fderiv_charpoly_coeff_of_isNilpotent {n : ℕ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hN : IsNilpotent N) :
    finrank ℝ (LinearMap.range (fderiv ℝ (fun M : Matrix (Fin n) (Fin n) ℝ ↦
      fun k : Fin n ↦ M.charpoly.coeff k) N).toLinearMap) = nilpotencyClass N := by
  exact (coordinate_rank (fun i : Fin n ↦ N ^ (n - 1 - i.val)) _
    (fun H i ↦ fderiv_charpoly_coeff_apply_of_isNilpotent N H hN i)).trans (power_span N hN)

end Matrix
