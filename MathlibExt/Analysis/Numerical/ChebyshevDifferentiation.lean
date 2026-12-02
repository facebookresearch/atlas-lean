/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Approximation.ChebyshevSeries
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Chebyshev spectral differentiation matrices

The columns of the matrix are the sampled derivatives of the Chebyshev interpolants
of the coordinate vectors. The matrix differentiates every polynomial of degree at
most the grid order exactly on the grid. Successive powers give higher derivatives,
and the power one greater than the grid order is zero. No boundary rows are replaced.

## Reference

* L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial
  Differential Equations*, §8.2, (8.2.1) and Exercise 8.2.1, for the interpolation
  definition and nilpotency. <https://people.maths.ox.ac.uk/trefethen/8all.pdf>
-/

public section

open Polynomial Matrix
open MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted (chebInterp eq_chebInterp_iff)

namespace MathlibExt.Analysis.Numerical

private theorem chebNode_injective (n : ℕ) :
    Function.Injective (fun j : Fin (n + 1) ↦ Chebyshev.node n j) := by
  intro i j e
  exact Fin.ext ((Chebyshev.strictAntiOn_node n).injOn
    (Finset.mem_coe.mpr (Finset.mem_range.mpr i.isLt))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr j.isLt)) e)

private noncomputable def extendGrid (n : ℕ) (v : Fin (n + 1) → ℂ) (x : ℝ) : ℂ :=
  ∑ j : Fin (n + 1), if x = Chebyshev.node n j then v j else 0

private theorem extendGrid_node (n : ℕ) (v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    extendGrid n v (Chebyshev.node n i) = v i := by
  unfold extendGrid
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    rw [ite_eq_right (fun e ↦ h ((chebNode_injective n e).symm))]
  · simp

/-- **Chebyshev spectral differentiation matrix.** Column `j` is the derivative of
 the interpolant of the `j`-th unit vector, evaluated at each node in order from
 `cos 0` to `cos π`. At grid order zero the one node is `1` and the matrix is zero. -/
noncomputable def chebDifferentiation (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i j ↦ (chebInterp (extendGrid n (Pi.single j 1)) n).derivative.eval (Chebyshev.node n i : ℂ)

private noncomputable def gridSamples (n : ℕ) : ℂ[X] →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun p i := p.eval (Chebyshev.node n i : ℂ)
  map_add' p q := by ext i; simp [eval_add]
  map_smul' c p := by ext i; simp

private theorem chebInterp_eq_lagrange (n : ℕ) (f : ℝ → ℂ) :
    chebInterp f n = Lagrange.interpolate (Finset.univ : Finset (Fin (n + 1)))
      (fun i ↦ (Chebyshev.node n i : ℂ)) (fun i ↦ f (Chebyshev.node n i)) := by
  have hx : Function.Injective (fun i : Fin (n + 1) ↦ (Chebyshev.node n i : ℂ)) :=
    Complex.ofReal_injective.comp (chebNode_injective n)
  symm
  apply (eq_chebInterp_iff f n _).mpr
  refine ⟨?_, fun i ↦ Lagrange.eval_interpolate_at_node _ hx.injOn (Finset.mem_univ i)⟩
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Lagrange.degree_interpolate_lt (fun j : Fin (n + 1) ↦ f (Chebyshev.node n j))
      (s := Finset.univ) hx.injOn

private noncomputable def sampledDerivative (n : ℕ) : (Fin (n + 1) → ℂ) →ₗ[ℂ] Fin (n + 1) → ℂ :=
  (gridSamples n).comp (derivative.comp
    (Lagrange.interpolate Finset.univ (fun i ↦ (Chebyshev.node n i : ℂ))))

private theorem chebDifferentiation_eq_matrix (n : ℕ) :
    chebDifferentiation n = LinearMap.toMatrix' (sampledDerivative n) := by
  ext i j
  rw [LinearMap.toMatrix'_apply, chebDifferentiation, chebInterp_eq_lagrange]
  simp only [extendGrid_node]
  rfl

/-- **Action on sampled values.** Applying the Chebyshev differentiation matrix to
 the nodal values of `f` evaluates the first derivative of `chebInterp f n` on the grid. -/
theorem chebDifferentiation_mulVec (n : ℕ) (f : ℝ → ℂ) :
    chebDifferentiation n *ᵥ (fun j ↦ f (Chebyshev.node n j)) =
      fun i : Fin (n + 1) ↦ (chebInterp f n).derivative.eval (Chebyshev.node n i : ℂ) := by
  rw [chebDifferentiation_eq_matrix, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix',
    chebInterp_eq_lagrange]
  rfl

/-- **Exactness on polynomials.** For a polynomial of degree at most the grid order,
 applying the matrix to its nodal values gives its exact derivative values. -/
theorem chebDifferentiation_mulVec_polynomial (n : ℕ) (p : ℂ[X])
    (hp : p.degree < (↑(n + 1 : ℕ) : WithBot ℕ)) :
    chebDifferentiation n *ᵥ (fun j ↦ p.eval (Chebyshev.node n j : ℂ)) =
      fun i : Fin (n + 1) ↦ p.derivative.eval (Chebyshev.node n i : ℂ) := by
  let f : ℝ → ℂ := fun x ↦ p.eval (x : ℂ)
  have h : p = chebInterp f n := (eq_chebInterp_iff f n p).mpr ⟨hp, fun _ ↦ rfl⟩
  calc
    chebDifferentiation n *ᵥ (fun j ↦ p.eval (Chebyshev.node n j : ℂ)) =
        (fun i : Fin (n + 1) ↦ (chebInterp f n).derivative.eval (Chebyshev.node n i : ℂ)) :=
      chebDifferentiation_mulVec n f
    _ = _ := by rw [← h]

/-- **Higher derivatives by matrix powers.** The `k`-th matrix power gives the
 nodal values of the `k`-fold derivative of a polynomial of degree at most `n`. -/
theorem chebDifferentiation_pow_mulVec (n k : ℕ) (p : ℂ[X])
    (hp : p.degree < (↑(n + 1 : ℕ) : WithBot ℕ)) :
    chebDifferentiation n ^ k *ᵥ (fun j ↦ p.eval (Chebyshev.node n j : ℂ)) =
      fun i : Fin (n + 1) ↦ (derivative^[k] p).eval (Chebyshev.node n i : ℂ) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, chebDifferentiation_mulVec_polynomial n p hp,
      ih _ (degree_derivative_le.trans_lt hp), Function.iterate_succ_apply]

/-- The Chebyshev differentiation matrix on `n + 1` nodes has zero `(n + 1)`-st power. -/
theorem chebDifferentiation_pow_succ_eq_zero (n : ℕ) : chebDifferentiation n ^ (n + 1) = 0 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec]
  let p := chebInterp (extendGrid n v) n
  have h := (eq_chebInterp_iff (extendGrid n v) n p).mp rfl
  have hv : (fun j : Fin (n + 1) ↦ p.eval (Chebyshev.node n j : ℂ)) = v :=
    funext fun i ↦ (h.2 i).trans (extendGrid_node n v i)
  rw [← hv, chebDifferentiation_pow_mulVec n _ p h.1]
  have hz : derivative^[n + 1] p = 0 := iterate_derivative_eq_zero_of_degree_lt h.1
  simp only [hz, eval_zero, Pi.zero_def]

end MathlibExt.Analysis.Numerical
