/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Algebra.MvPolynomial.Stable

/-!
# Real zero polynomials and amalgamation

The real zero amalgamation conjecture was posed by Markus Schweighofer in Oberwolfach Reports
17 (2020), Report 12/2020, p. 653. The two cubic polynomials below are the translated basis
polynomials of the Poljak–Turzík matroids in Figure 1 of D. Sawall and M. Schweighofer,
*Amalgamation of real zero polynomials*, Indag. Math. (N.S.) 35 (2024), 37–59,
[arXiv:2305.07403](https://arxiv.org/abs/2305.07403), Example 6.1.

We check both basis polynomials by the multi-affine Rayleigh criterion, with exact sums of squares
for their Rayleigh differences. Homogeneous reciprocity then turns stability into real-zeroness
at the nonnegative translation point, including its zero private coordinate.

For nonamalgamation, use two rescalings of radial sections near the common zero of the unshifted
cubics. The first rules out a mixed term of degree two. The second isolates the entire degree-three
part, without putting any degree bound on the original amalgam. Every limiting section must satisfy
the univariate Laguerre inequality. The double roots on the coordinate restrictions force the mixed
cubic coefficients, and one section then violates that inequality.
-/

@[expose] public section

namespace MathlibExt.Algebra.RealZeroAmalgamation

open MvPolynomial

/-- A real polynomial `p` in the variables `σ` is a *real zero polynomial* if for every real point
`a : σ → ℝ` and every complex number `t`, `p (t • a) = 0` forces `t` to be real. (Taking `a = 0`
shows `p 0 ≠ 0`.) -/
def IsRealZero {σ : Type*} (p : MvPolynomial σ ℝ) : Prop :=
  ∀ (a : σ → ℝ) (t : ℂ), eval (fun i => t * (a i : ℂ)) (map Complex.ofRealHom p) = 0 → t.im = 0

/-- The substitution `p ↦ p (x, 0)` from `ℝ[x, y]` to `ℝ[x]` (the `y`-block set to zero). -/
noncomputable def restrictShared (ℓ m : ℕ) :
    MvPolynomial (Fin ℓ ⊕ Fin m) ℝ →ₐ[ℝ] MvPolynomial (Fin ℓ) ℝ :=
  aeval (Sum.elim X fun _ => 0)

/-- The substitution `r ↦ r (x, y, 0)` from `ℝ[x, y, z]` to `ℝ[x, y]` (`z`-block set to zero). -/
noncomputable def zeroThirdBlock (ℓ m n : ℕ) :
    MvPolynomial (Fin ℓ ⊕ (Fin m ⊕ Fin n)) ℝ →ₐ[ℝ] MvPolynomial (Fin ℓ ⊕ Fin m) ℝ :=
  aeval (Sum.elim (fun i => X (Sum.inl i)) (Sum.elim (fun j => X (Sum.inr j)) fun _ => 0))

/-- The substitution `r ↦ r (x, 0, z)` from `ℝ[x, y, z]` to `ℝ[x, z]` (`y`-block set to zero). -/
noncomputable def zeroSecondBlock (ℓ m n : ℕ) :
    MvPolynomial (Fin ℓ ⊕ (Fin m ⊕ Fin n)) ℝ →ₐ[ℝ] MvPolynomial (Fin ℓ ⊕ Fin n) ℝ :=
  aeval (Sum.elim (fun i => X (Sum.inl i)) (Sum.elim (fun _ => 0) fun k => X (Sum.inr k)))

/-- The real zero amalgamation conjecture (M. Schweighofer, Oberwolfach Report 12/2020, p. 653):
for blocks `x, y, z` of `ℓ, m, n` variables and every `d`, if `p ∈ ℝ[x, y]` and `q ∈ ℝ[x, z]` are
real zero polynomials of degree at most `d` with `p (x, 0) = q (x, 0)`, then some real zero
polynomial `r ∈ ℝ[x, y, z]` of degree at most `d` satisfies `r (x, y, 0) = p` and
`r (x, 0, z) = q`. -/
def realZeroAmalgamationConjecture : Prop :=
  ∀ (ℓ m n d : ℕ) (p : MvPolynomial (Fin ℓ ⊕ Fin m) ℝ) (q : MvPolynomial (Fin ℓ ⊕ Fin n) ℝ),
    IsRealZero p → IsRealZero q → p.totalDegree ≤ d → q.totalDegree ≤ d →
      restrictShared ℓ m p = restrictShared ℓ n q →
        ∃ r : MvPolynomial (Fin ℓ ⊕ (Fin m ⊕ Fin n)) ℝ, IsRealZero r ∧ r.totalDegree ≤ d ∧
          zeroThirdBlock ℓ m n r = p ∧ zeroSecondBlock ℓ m n r = q

/-- A real zero polynomial does not vanish at the origin. -/
theorem IsRealZero.constantCoeff_ne_zero {σ : Type*} {p : MvPolynomial σ ℝ}
    (hp : IsRealZero p) : p.constantCoeff ≠ 0 := by
  intro h
  have hz := hp (fun _ => 0) Complex.I (by simp [h])
  simp at hz

end MathlibExt.Algebra.RealZeroAmalgamation
end

public section

namespace MathlibExt.Algebra.RealZeroAmalgamation

open MvPolynomial

private def pairs {R : Type*} [CommSemiring R] (a b c : R) : R := a * b + a * c + b * c

private def sharedCubic {R : Type*} [CommSemiring R] (x : Fin 6 → R) : R :=
  pairs (x 0) (x 1) (x 2) * (x 3 + x 4 + x 5) +
    (x 0 + x 1 + x 2) * pairs (x 3) (x 4) (x 5)

private def privateQuadratic {R : Type*} [CommSemiring R] (x : Fin 6 → R) : R :=
  pairs (x 0) (x 1) (x 2) + pairs (x 3) (x 4) (x 5) +
    x 0 * (x 4 + x 5) + x 1 * (x 3 + x 5) + x 2 * (x 3 + x 4)

private def relaxedQuadratic {R : Type*} [CommSemiring R] (x : Fin 6 → R) : R :=
  privateQuadratic x + x 2 * x 5

/-- The first cubic from Sawall–Schweighofer Example 6.1 is `p(x + 1, y)`, where
`p(x, y) = e₃(x₀, …, x₅, y) - y * (x₀*x₃ + x₁*x₄ + x₂*x₅) - x₀*x₁*x₂ - x₃*x₄*x₅`.
Here `e₃` sums all products of three distinct variables. The paper's `xᵢ₊₁` is `X (.inl i)`
for `i : Fin 6`, and `y` is `X (.inr 0)`. Only the shared variables are translated. -/
noncomputable def example61P : MvPolynomial (Fin 6 ⊕ Fin 1) ℝ :=
  let x (i : Fin 6) : MvPolynomial (Fin 6 ⊕ Fin 1) ℝ := X (.inl i) + 1
  sharedCubic x + X (.inr 0) * privateQuadratic x

/-- The second cubic from Sawall–Schweighofer Example 6.1 is `q(x + 1, z)`, where
`q(x, z) = e₃(x₀, …, x₅, z) - z * (x₀*x₃ + x₁*x₄) - x₀*x₁*x₂ - x₃*x₄*x₅`.
Here `e₃` sums all products of three distinct variables. The paper's `xᵢ₊₁` is `X (.inl i)`
for `i : Fin 6`, and `z` is `X (.inr 0)`. Only the shared variables are translated. -/
noncomputable def example61Q : MvPolynomial (Fin 6 ⊕ Fin 1) ℝ :=
  let x (i : Fin 6) : MvPolynomial (Fin 6 ⊕ Fin 1) ℝ := X (.inl i) + 1
  sharedCubic x + X (.inr 0) * relaxedQuadratic x

/-- The witnesses have the same restriction to their six shared variables. -/
theorem example61_restrictShared :
    restrictShared 6 1 example61P = restrictShared 6 1 example61Q := by
  simp [example61P, example61Q, restrictShared]

/-- The value of the translated `P₇` basis polynomial at the origin is `18`. -/
theorem example61P_constantCoeff : example61P.constantCoeff = 18 := by
  norm_num [example61P, sharedCubic, pairs]

/-- The value of the translated `P₇′` basis polynomial at the origin is `18`. -/
theorem example61Q_constantCoeff : example61Q.constantCoeff = 18 := by
  norm_num [example61Q, sharedCubic, pairs]

/-- Setting all six shared coordinates to zero gives `example61P(0, y) = 18 + 12 * y`. -/
theorem eval_example61P_privateAxis (y : ℝ) :
    eval (Sum.elim (fun _ ↦ 0) (fun _ ↦ y)) example61P = 18 + 12 * y := by
  norm_num [example61P, sharedCubic, privateQuadratic, pairs]
  ring

/-- Setting all six shared coordinates to zero gives `example61Q(0, z) = 18 + 13 * z`. -/
theorem eval_example61Q_privateAxis (z : ℝ) :
    eval (Sum.elim (fun _ ↦ 0) (fun _ ↦ z)) example61Q = 18 + 13 * z := by
  norm_num [example61Q, sharedCubic, privateQuadratic, relaxedQuadratic, pairs]
  ring

private lemma translated_sharedCubic_degree_le {σ : Type*} (x : Fin 6 → MvPolynomial σ ℝ)
    (hx : ∀ i, (x i).totalDegree ≤ 1) : (sharedCubic x).totalDegree ≤ 3 := by
  unfold sharedCubic pairs
  apply (MvPolynomial.totalDegree_add _ _).trans
  refine max_le ?_ ?_
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    have ha : ((x 0 * x 1 + x 0 * x 2) + x 1 * x 2).totalDegree ≤ 2 := by
      repeat first | apply (MvPolynomial.totalDegree_add _ _).trans | apply max_le |
        apply (MvPolynomial.totalDegree_mul _ _).trans | exact Nat.add_le_add (hx _) (hx _)
    have hb : (x 3 + x 4 + x 5).totalDegree ≤ 1 := by
      repeat first | apply (MvPolynomial.totalDegree_add _ _).trans | apply max_le | exact hx _
    exact Nat.add_le_add ha hb
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    have ha : (x 0 + x 1 + x 2).totalDegree ≤ 1 := by
      repeat first | apply (MvPolynomial.totalDegree_add _ _).trans | apply max_le | exact hx _
    have hb : ((x 3 * x 4 + x 3 * x 5) + x 4 * x 5).totalDegree ≤ 2 := by
      repeat first | apply (MvPolynomial.totalDegree_add _ _).trans | apply max_le |
        apply (MvPolynomial.totalDegree_mul _ _).trans | exact Nat.add_le_add (hx _) (hx _)
    exact Nat.add_le_add ha hb

private lemma privateQuadratic_degree_le {σ : Type*} (x : Fin 6 → MvPolynomial σ ℝ)
    (hx : ∀ i, (x i).totalDegree ≤ 1) : (privateQuadratic x).totalDegree ≤ 2 := by
  have hsum (i j : Fin 6) : (x i + x j).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le (hx i) (hx j))
  unfold privateQuadratic pairs
  repeat first | apply (MvPolynomial.totalDegree_add _ _).trans | apply max_le |
    apply (MvPolynomial.totalDegree_mul _ _).trans |
    exact Nat.add_le_add (hx _) (hx _) |
    exact Nat.add_le_add (hx _) (hsum _ _)

private lemma translated_X_degree_le (i : Fin 6) :
    ((X (.inl i) : MvPolynomial (Fin 6 ⊕ Fin 1) ℝ) + 1).totalDegree ≤ 1 := by
  exact (MvPolynomial.totalDegree_add _ _).trans (by simp)

/-- The first example has degree at most three. -/
theorem example61P_totalDegree_le : example61P.totalDegree ≤ 3 := by
  unfold example61P
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le (translated_sharedCubic_degree_le _ translated_X_degree_le)
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simpa using Nat.add_le_add_left (privateQuadratic_degree_le _ translated_X_degree_le) 1

/-- The second example has degree at most three. -/
theorem example61Q_totalDegree_le : example61Q.totalDegree ≤ 3 := by
  unfold example61Q
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le (translated_sharedCubic_degree_le _ translated_X_degree_le)
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_X]
  apply Nat.add_le_add_left (m := 2)
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le (privateQuadratic_degree_le _ translated_X_degree_le)
  exact (MvPolynomial.totalDegree_mul _ _).trans <|
    Nat.add_le_add (translated_X_degree_le _) (translated_X_degree_le _)

private noncomputable def diagonal {σ : Type*} : MvPolynomial σ ℝ →+* Polynomial ℝ :=
  eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X)

open scoped BigOperators in
private lemma natDegree_diagonal_le {σ : Type*} (p : MvPolynomial σ ℝ) :
    (diagonal p).natDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  change (eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X) (monomial d (p.coeff d))).natDegree ≤ _
  rw [eval₂Hom_monomial]
  change (Polynomial.C (p.coeff d) *
    ∏ i ∈ d.support, (Polynomial.X : Polynomial ℝ) ^ d i).natDegree ≤ p.totalDegree
  rw [Finset.prod_pow_eq_pow_sum]
  apply (Polynomial.natDegree_mul_le).trans
  simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hd

private lemma diagonal_exampleP : diagonal example61P =
    Polynomial.C 30 * Polynomial.X ^ 3 + Polynomial.C 78 * Polynomial.X ^ 2 +
      Polynomial.C 66 * Polynomial.X + Polynomial.C 18 := by
  simp [diagonal, example61P, sharedCubic, privateQuadratic, pairs, map_ofNat]
  ring

private lemma diagonal_exampleQ : diagonal example61Q =
    Polynomial.C 31 * Polynomial.X ^ 3 + Polynomial.C 80 * Polynomial.X ^ 2 +
      Polynomial.C 67 * Polynomial.X + Polynomial.C 18 := by
  simp [diagonal, example61Q, sharedCubic, privateQuadratic, relaxedQuadratic, pairs, map_ofNat]
  ring

/-- The first of the explicit witnesses is cubic. -/
theorem example61P_totalDegree : example61P.totalDegree = 3 := by
  apply le_antisymm example61P_totalDegree_le
  exact (Polynomial.le_natDegree_of_ne_zero (n := 3) (p := diagonal example61P) (by
    rw [diagonal_exampleP]
    norm_num [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul])).trans
      (natDegree_diagonal_le _)

/-- The second of the explicit witnesses is cubic. -/
theorem example61Q_totalDegree : example61Q.totalDegree = 3 := by
  apply le_antisymm example61Q_totalDegree_le
  exact (Polynomial.le_natDegree_of_ne_zero (n := 3) (p := diagonal example61Q) (by
    rw [diagonal_exampleQ]
    norm_num [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul])).trans
      (natDegree_diagonal_le _)

end MathlibExt.Algebra.RealZeroAmalgamation
end

namespace MathlibExt.Algebra.RealZeroAmalgamation

namespace RayleighCertificate

section Certificates

set_option maxRecDepth 2048
private def pairs {R : Type*} [CommSemiring R] (a b c : R) : R := a * b + a * c + b * c

/-- The two Figure 1 basis polynomials, with the private variable in slot 6.
`relaxed = true` adds the monomial `x₂ * x₅ * x₆` (indices are zero based). -/
private def basisValue {R : Type*} [CommSemiring R] (relaxed : Bool) (x : Fin 7 → R) : R :=
  pairs (x 0) (x 1) (x 2) * (x 3 + x 4 + x 5) +
    (x 0 + x 1 + x 2) * pairs (x 3) (x 4) (x 5) +
    x 6 * (pairs (x 0) (x 1) (x 2) + pairs (x 3) (x 4) (x 5) +
      x 0 * (x 4 + x 5) + x 1 * (x 3 + x 5) + x 2 * (x 3 + x 4) +
        if relaxed then x 2 * x 5 else 0)

/-- The Rayleigh difference, expressed using the four corners of a multi-affine polynomial. -/
private noncomputable def rayleigh (relaxed : Bool) (i j : Fin 7) (x : Fin 7 → ℝ) : ℝ :=
  let f (a b : ℝ) := basisValue relaxed (Function.update (Function.update x i a) j b)
  f 1 0 * f 0 1 - f 0 0 * f 1 1

set_option maxHeartbeats 2000000 in
-- Expanding the 21 quartic identities with `ring` exceeds the default budget.
/-- Exact sum-of-squares certificates for the Rayleigh differences of `P₇`.
The cases are indexed by the unordered variable pairs, in lexicographic order. -/
private theorem rayleighP_nonneg (i j : Fin 7) (hij : i < j) (x : Fin 7 → ℝ) :
    0 ≤ rayleigh false i j x := by
  fin_cases i <;> fin_cases j <;> norm_num at hij
  · calc
      0 ≤ (x 2 * x 3 + x 2 * x 4 + x 2 * x 5 + x 2 * x 6 + (1 / 2 : ℝ) * (x 3 * x 4) +
        (1 / 2 : ℝ) * (x 3 * x 5) + (1 / 2 : ℝ) * (x 4 * x 5) + x 5 * x 6) ^ 2 +
      (3 / 4 : ℝ) * (x 3 * x 4 + x 3 * x 5 +
        x 4 * x 5) ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 1 * x 3 + x 1 * x 5 + x 1 * x 4 + x 1 * x 6 + (1 / 2 : ℝ) * (x 3 * x 5) +
        (1 / 2 : ℝ) * (x 3 * x 4) + (1 / 2 : ℝ) * (x 5 * x 4) + x 4 * x 6) ^ 2 +
      (3 / 4 : ℝ) * (x 3 * x 5 + x 3 * x 4 +
        x 5 * x 4) ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 1 * x 4 + (1 / 2 : ℝ) * (x 1 * x 5) + x 1 * x 6 + (1 / 2 : ℝ) * (x 2 * x 4) +
        x 2 * x 5 + x 2 * x 6 + x 4 * x 6 + x 5 * x 6) ^ 2 +
      (3 / 4 : ℝ) * (x 1 * x 5 +
        -(x 2 * x 4)) ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 1 * x 3 + (1 / 2 : ℝ) * (x 1 * x 5) + (1 / 2 : ℝ) * (x 2 * x 3) +
        (-1 / 2 : ℝ) * (x 2 * x 5) + (-1 / 2 : ℝ) * (x 2 * x 6) +
        (-1 / 2 : ℝ) * (x 5 * x 6)) ^ 2 +
      (3 / 4 : ℝ) * (x 1 * x 5 + x 2 * x 3 + x 2 * x 5 + x 2 * x 6 +
        x 5 * x 6) ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 2 * x 3 + (1 / 2 : ℝ) * (x 2 * x 4) + (1 / 2 : ℝ) * (x 1 * x 3) +
        (-1 / 2 : ℝ) * (x 1 * x 4) + (-1 / 2 : ℝ) * (x 1 * x 6) +
        (-1 / 2 : ℝ) * (x 4 * x 6)) ^ 2 +
      (3 / 4 : ℝ) * (x 2 * x 4 + x 1 * x 3 + x 1 * x 4 + x 1 * x 6 +
        x 4 * x 6) ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 1 * x 3 + (1 / 2 : ℝ) * (x 1 * x 5) + x 2 * x 3 + (1 / 2 : ℝ) * (x 2 * x 4) +
        x 3 * x 4 + x 3 * x 5 + x 4 * x 5) ^ 2 +
      (3 / 4 : ℝ) * (x 1 * x 5 +
        -(x 2 * x 4)) ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 0 * x 4 + x 0 * x 5 + x 0 * x 3 + x 0 * x 6 + (1 / 2 : ℝ) * (x 4 * x 5) +
        (1 / 2 : ℝ) * (x 4 * x 3) + (1 / 2 : ℝ) * (x 5 * x 3) + x 3 * x 6) ^ 2 +
      (3 / 4 : ℝ) * (x 4 * x 5 + x 4 * x 3 +
        x 5 * x 3) ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 0 * x 4 + (1 / 2 : ℝ) * (x 0 * x 5) + (1 / 2 : ℝ) * (x 2 * x 4) +
        (-1 / 2 : ℝ) * (x 2 * x 5) + (-1 / 2 : ℝ) * (x 2 * x 6) +
        (-1 / 2 : ℝ) * (x 5 * x 6)) ^ 2 +
      (3 / 4 : ℝ) * (x 0 * x 5 + x 2 * x 4 + x 2 * x 5 + x 2 * x 6 +
        x 5 * x 6) ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 0 * x 3 + (1 / 2 : ℝ) * (x 0 * x 5) + x 0 * x 6 + (1 / 2 : ℝ) * (x 2 * x 3) +
        x 2 * x 5 + x 2 * x 6 + x 3 * x 6 + x 5 * x 6) ^ 2 +
      (3 / 4 : ℝ) * (x 0 * x 5 +
        -(x 2 * x 3)) ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 2 * x 4 + (1 / 2 : ℝ) * (x 2 * x 3) + (1 / 2 : ℝ) * (x 0 * x 4) +
        (-1 / 2 : ℝ) * (x 0 * x 3) + (-1 / 2 : ℝ) * (x 0 * x 6) +
        (-1 / 2 : ℝ) * (x 3 * x 6)) ^ 2 +
      (3 / 4 : ℝ) * (x 2 * x 3 + x 0 * x 4 + x 0 * x 3 + x 0 * x 6 +
        x 3 * x 6) ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 0 * x 4 + (1 / 2 : ℝ) * (x 0 * x 5) + x 2 * x 4 + (1 / 2 : ℝ) * (x 2 * x 3) +
        x 4 * x 3 + x 4 * x 5 + x 3 * x 5) ^ 2 +
      (3 / 4 : ℝ) * (x 0 * x 5 +
        -(x 2 * x 3)) ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 0 * x 5 + (1 / 2 : ℝ) * (x 0 * x 4) + (1 / 2 : ℝ) * (x 1 * x 5) +
        (-1 / 2 : ℝ) * (x 1 * x 4) + (-1 / 2 : ℝ) * (x 1 * x 6) +
        (-1 / 2 : ℝ) * (x 4 * x 6)) ^ 2 +
      (3 / 4 : ℝ) * (x 0 * x 4 + x 1 * x 5 + x 1 * x 4 + x 1 * x 6 +
        x 4 * x 6) ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 1 * x 5 + (1 / 2 : ℝ) * (x 1 * x 3) + (1 / 2 : ℝ) * (x 0 * x 5) +
        (-1 / 2 : ℝ) * (x 0 * x 3) + (-1 / 2 : ℝ) * (x 0 * x 6) +
        (-1 / 2 : ℝ) * (x 3 * x 6)) ^ 2 +
      (3 / 4 : ℝ) * (x 1 * x 3 + x 0 * x 5 + x 0 * x 3 + x 0 * x 6 +
        x 3 * x 6) ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 0 * x 3 + (1 / 2 : ℝ) * (x 0 * x 4) + x 0 * x 6 + (1 / 2 : ℝ) * (x 1 * x 3) +
        x 1 * x 4 + x 1 * x 6 + x 3 * x 6 + x 4 * x 6) ^ 2 +
      (3 / 4 : ℝ) * (x 0 * x 4 +
        -(x 1 * x 3)) ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 0 * x 5 + (1 / 2 : ℝ) * (x 0 * x 4) + x 1 * x 5 + (1 / 2 : ℝ) * (x 1 * x 3) +
        x 5 * x 3 + x 5 * x 4 + x 3 * x 4) ^ 2 +
      (3 / 4 : ℝ) * (x 0 * x 4 +
        -(x 1 * x 3)) ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 5 * x 0 + x 5 * x 1 + x 5 * x 2 + x 5 * x 6 + (1 / 2 : ℝ) * (x 0 * x 1) +
        (1 / 2 : ℝ) * (x 0 * x 2) + (1 / 2 : ℝ) * (x 1 * x 2) + x 2 * x 6) ^ 2 +
      (3 / 4 : ℝ) * (x 0 * x 1 + x 0 * x 2 +
        x 1 * x 2) ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 4 * x 0 + x 4 * x 2 + x 4 * x 1 + x 4 * x 6 + (1 / 2 : ℝ) * (x 0 * x 2) +
        (1 / 2 : ℝ) * (x 0 * x 1) + (1 / 2 : ℝ) * (x 2 * x 1) + x 1 * x 6) ^ 2 +
      (3 / 4 : ℝ) * (x 0 * x 2 + x 0 * x 1 +
        x 2 * x 1) ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 4 * x 0 + (1 / 2 : ℝ) * (x 4 * x 2) + x 5 * x 0 + (1 / 2 : ℝ) * (x 5 * x 1) +
        x 0 * x 1 + x 0 * x 2 + x 1 * x 2) ^ 2 +
      (3 / 4 : ℝ) * (x 4 * x 2 +
        -(x 5 * x 1)) ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 3 * x 1 + x 3 * x 2 + x 3 * x 0 + x 3 * x 6 + (1 / 2 : ℝ) * (x 1 * x 2) +
        (1 / 2 : ℝ) * (x 1 * x 0) + (1 / 2 : ℝ) * (x 2 * x 0) + x 0 * x 6) ^ 2 +
      (3 / 4 : ℝ) * (x 1 * x 2 + x 1 * x 0 +
        x 2 * x 0) ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 3 * x 1 + (1 / 2 : ℝ) * (x 3 * x 2) + x 5 * x 1 + (1 / 2 : ℝ) * (x 5 * x 0) +
        x 1 * x 0 + x 1 * x 2 + x 0 * x 2) ^ 2 +
      (3 / 4 : ℝ) * (x 3 * x 2 +
        -(x 5 * x 0)) ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 3 * x 2 + (1 / 2 : ℝ) * (x 3 * x 1) + x 4 * x 2 + (1 / 2 : ℝ) * (x 4 * x 0) +
        x 2 * x 0 + x 2 * x 1 + x 0 * x 1) ^ 2 +
      (3 / 4 : ℝ) * (x 3 * x 1 +
        -(x 4 * x 0)) ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring

set_option maxHeartbeats 2000000 in
-- Expanding the 21 quartic identities with `ring` exceeds the default budget.
/-- Exact sum-of-squares certificates for the Rayleigh differences of `P₇′`.
The cases are indexed by the unordered variable pairs, in lexicographic order. -/
private theorem rayleighQ_nonneg (i j : Fin 7) (hij : i < j) (x : Fin 7 → ℝ) :
    0 ≤ rayleigh true i j x := by
  fin_cases i <;> fin_cases j <;> norm_num at hij
  · calc
      0 ≤ (x 2 * x 3 + x 2 * x 4 + x 2 * x 5 + x 2 * x 6 + (1 / 2 : ℝ) * (x 3 * x 4) +
        (1 / 2 : ℝ) * (x 3 * x 5) + (1 / 2 : ℝ) * (x 4 * x 5) + (1 / 2 : ℝ) * (x 5 * x 6)) ^ 2 +
      (3 / 4 : ℝ) * (x 3 * x 4 + x 3 * x 5 + x 4 * x 5 + (1 / 3 : ℝ) * (x 5 * x 6)) ^ 2 +
      (2 / 3 : ℝ) * (x 5 * x 6) ^ 2 :=
        add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 1 * x 3 + x 1 * x 4 + x 1 * x 5 + x 1 * x 6 + (1 / 2 : ℝ) * (x 3 * x 4) +
        (1 / 2 : ℝ) * (x 3 * x 5) + (1 / 2 : ℝ) * (x 4 * x 5) + x 4 * x 6 +
        (1 / 2 : ℝ) * (x 5 * x 6)) ^ 2 +
      (3 / 4 : ℝ) * (x 3 * x 4 + x 3 * x 5 + x 4 * x 5 + (1 / 3 : ℝ) * (x 5 * x 6)) ^ 2 +
      (2 / 3 : ℝ) * (x 5 * x 6) ^ 2 :=
        add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 1 * x 4 + (1 / 2 : ℝ) * (x 1 * x 5) + x 1 * x 6 + (1 / 2 : ℝ) * (x 2 * x 4) +
        (1 / 2 : ℝ) * (x 2 * x 5) + x 2 * x 6 + x 4 * x 6 + x 5 * x 6) ^ 2 +
      (3 / 4 : ℝ) * (x 1 * x 5 + (-1 / 3 : ℝ) * (x 2 * x 4) + (1 / 3 : ℝ) * (x 2 * x 5)) ^ 2 +
      (2 / 3 : ℝ) * (x 2 * x 4 + (1 / 2 : ℝ) * (x 2 * x 5)) ^ 2 +
      (1 / 2 : ℝ) * (x 2 * x 5) ^ 2 :=
        add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 1 * x 3 + (1 / 2 : ℝ) * (x 1 * x 5) + (1 / 2 : ℝ) * (x 2 * x 3) +
        (-1 / 2 : ℝ) * (x 2 * x 6) + (-1 / 2 : ℝ) * (x 5 * x 6)) ^ 2 +
      (3 / 4 : ℝ) * (x 1 * x 5 + (1 / 3 : ℝ) * (x 2 * x 3) + (2 / 3 : ℝ) * (x 2 * x 5) +
        (1 / 3 : ℝ) * (x 2 * x 6) + x 5 * x 6) ^ 2 +
      (2 / 3 : ℝ) * (x 2 * x 3 + (1 / 2 : ℝ) * (x 2 * x 5) + x 2 * x 6) ^ 2 +
      (1 / 2 : ℝ) * (x 2 * x 5) ^ 2 :=
        add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 1 * x 3 + (1 / 2 : ℝ) * (x 1 * x 4) + (1 / 2 : ℝ) * (x 1 * x 6) +
        (1 / 2 : ℝ) * (x 2 * x 3) + (1 / 2 : ℝ) * (x 2 * x 4) + (1 / 2 : ℝ) * (x 4 * x 6)) ^ 2 +
      (3 / 4 : ℝ) * (x 1 * x 4 + x 1 * x 6 + (-1 / 3 : ℝ) * (x 2 * x 3) +
        (1 / 3 : ℝ) * (x 2 * x 4) + (2 / 3 : ℝ) * (x 2 * x 6) + x 4 * x 6) ^ 2 +
      (2 / 3 : ℝ) * (x 2 * x 3 + (1 / 2 : ℝ) * (x 2 * x 4) + x 2 * x 6) ^ 2 +
      (1 / 2 : ℝ) * (x 2 * x 4) ^ 2 :=
        add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 1 * x 3 + (1 / 2 : ℝ) * (x 1 * x 5) + x 2 * x 3 + (1 / 2 : ℝ) * (x 2 * x 4) +
        (1 / 2 : ℝ) * (x 2 * x 5) + x 3 * x 4 + x 3 * x 5 + x 4 * x 5) ^ 2 +
      (3 / 4 : ℝ) * (x 1 * x 5 + (-1 / 3 : ℝ) * (x 2 * x 4) + (1 / 3 : ℝ) * (x 2 * x 5)) ^ 2 +
      (2 / 3 : ℝ) * (x 2 * x 4 + (1 / 2 : ℝ) * (x 2 * x 5)) ^ 2 +
      (1 / 2 : ℝ) * (x 2 * x 5) ^ 2 :=
        add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 0 * x 4 + x 0 * x 3 + x 0 * x 5 + x 0 * x 6 + (1 / 2 : ℝ) * (x 4 * x 3) +
        (1 / 2 : ℝ) * (x 4 * x 5) + (1 / 2 : ℝ) * (x 3 * x 5) + x 3 * x 6 +
        (1 / 2 : ℝ) * (x 5 * x 6)) ^ 2 +
      (3 / 4 : ℝ) * (x 4 * x 3 + x 4 * x 5 + x 3 * x 5 + (1 / 3 : ℝ) * (x 5 * x 6)) ^ 2 +
      (2 / 3 : ℝ) * (x 5 * x 6) ^ 2 :=
        add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 0 * x 4 + (1 / 2 : ℝ) * (x 0 * x 5) + (1 / 2 : ℝ) * (x 2 * x 4) +
        (-1 / 2 : ℝ) * (x 2 * x 6) + (-1 / 2 : ℝ) * (x 5 * x 6)) ^ 2 +
      (3 / 4 : ℝ) * (x 0 * x 5 + (1 / 3 : ℝ) * (x 2 * x 4) + (2 / 3 : ℝ) * (x 2 * x 5) +
        (1 / 3 : ℝ) * (x 2 * x 6) + x 5 * x 6) ^ 2 +
      (2 / 3 : ℝ) * (x 2 * x 4 + (1 / 2 : ℝ) * (x 2 * x 5) + x 2 * x 6) ^ 2 +
      (1 / 2 : ℝ) * (x 2 * x 5) ^ 2 :=
        add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 0 * x 3 + (1 / 2 : ℝ) * (x 0 * x 5) + x 0 * x 6 + (1 / 2 : ℝ) * (x 2 * x 3) +
        (1 / 2 : ℝ) * (x 2 * x 5) + x 2 * x 6 + x 3 * x 6 + x 5 * x 6) ^ 2 +
      (3 / 4 : ℝ) * (x 0 * x 5 + (-1 / 3 : ℝ) * (x 2 * x 3) + (1 / 3 : ℝ) * (x 2 * x 5)) ^ 2 +
      (2 / 3 : ℝ) * (x 2 * x 3 + (1 / 2 : ℝ) * (x 2 * x 5)) ^ 2 +
      (1 / 2 : ℝ) * (x 2 * x 5) ^ 2 :=
        add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 0 * x 4 + (1 / 2 : ℝ) * (x 0 * x 3) + (1 / 2 : ℝ) * (x 0 * x 6) +
        (1 / 2 : ℝ) * (x 2 * x 4) + (1 / 2 : ℝ) * (x 2 * x 3) + (1 / 2 : ℝ) * (x 3 * x 6)) ^ 2 +
      (3 / 4 : ℝ) * (x 0 * x 3 + x 0 * x 6 + (-1 / 3 : ℝ) * (x 2 * x 4) +
        (1 / 3 : ℝ) * (x 2 * x 3) + (2 / 3 : ℝ) * (x 2 * x 6) + x 3 * x 6) ^ 2 +
      (2 / 3 : ℝ) * (x 2 * x 4 + (1 / 2 : ℝ) * (x 2 * x 3) + x 2 * x 6) ^ 2 +
      (1 / 2 : ℝ) * (x 2 * x 3) ^ 2 :=
        add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 0 * x 4 + (1 / 2 : ℝ) * (x 0 * x 5) + x 2 * x 4 + (1 / 2 : ℝ) * (x 2 * x 3) +
        (1 / 2 : ℝ) * (x 2 * x 5) + x 4 * x 3 + x 4 * x 5 + x 3 * x 5) ^ 2 +
      (3 / 4 : ℝ) * (x 0 * x 5 + (-1 / 3 : ℝ) * (x 2 * x 3) + (1 / 3 : ℝ) * (x 2 * x 5)) ^ 2 +
      (2 / 3 : ℝ) * (x 2 * x 3 + (1 / 2 : ℝ) * (x 2 * x 5)) ^ 2 +
      (1 / 2 : ℝ) * (x 2 * x 5) ^ 2 :=
        add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 4 * x 0 + (1 / 2 : ℝ) * (x 4 * x 1) + (1 / 2 : ℝ) * (x 4 * x 6) +
        (1 / 2 : ℝ) * (x 5 * x 0) + (1 / 2 : ℝ) * (x 5 * x 1) + (1 / 2 : ℝ) * (x 1 * x 6)) ^ 2 +
      (3 / 4 : ℝ) * (x 4 * x 1 + x 4 * x 6 + (-1 / 3 : ℝ) * (x 5 * x 0) +
        (1 / 3 : ℝ) * (x 5 * x 1) + (2 / 3 : ℝ) * (x 5 * x 6) + x 1 * x 6) ^ 2 +
      (2 / 3 : ℝ) * (x 5 * x 0 + (1 / 2 : ℝ) * (x 5 * x 1) + x 5 * x 6) ^ 2 +
      (1 / 2 : ℝ) * (x 5 * x 1) ^ 2 :=
        add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 3 * x 1 + (1 / 2 : ℝ) * (x 3 * x 0) + (1 / 2 : ℝ) * (x 3 * x 6) +
        (1 / 2 : ℝ) * (x 5 * x 1) + (1 / 2 : ℝ) * (x 5 * x 0) + (1 / 2 : ℝ) * (x 0 * x 6)) ^ 2 +
      (3 / 4 : ℝ) * (x 3 * x 0 + x 3 * x 6 + (-1 / 3 : ℝ) * (x 5 * x 1) +
        (1 / 3 : ℝ) * (x 5 * x 0) + (2 / 3 : ℝ) * (x 5 * x 6) + x 0 * x 6) ^ 2 +
      (2 / 3 : ℝ) * (x 5 * x 1 + (1 / 2 : ℝ) * (x 5 * x 0) + x 5 * x 6) ^ 2 +
      (1 / 2 : ℝ) * (x 5 * x 0) ^ 2 :=
        add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 0 * x 3 + (1 / 2 : ℝ) * (x 0 * x 4) + x 0 * x 6 + (1 / 2 : ℝ) * (x 1 * x 3) +
        (1 / 2 : ℝ) * (x 1 * x 4) + (1 / 2 : ℝ) * (x 1 * x 6) + x 3 * x 6 +
        (1 / 2 : ℝ) * (x 4 * x 6)) ^ 2 +
      (3 / 4 : ℝ) * (x 0 * x 4 + (-1 / 3 : ℝ) * (x 1 * x 3) + (1 / 3 : ℝ) * (x 1 * x 4) +
        (1 / 3 : ℝ) * (x 1 * x 6) + (1 / 3 : ℝ) * (x 4 * x 6)) ^ 2 +
      (2 / 3 : ℝ) * (x 1 * x 3 + (1 / 2 : ℝ) * (x 1 * x 4) + (1 / 2 : ℝ) * (x 1 * x 6) +
        (1 / 2 : ℝ) * (x 4 * x 6)) ^ 2 +
      (1 / 2 : ℝ) * (x 1 * x 4 + x 1 * x 6 +
        x 4 * x 6) ^ 2 :=
        add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 0 * x 4 + (1 / 2 : ℝ) * (x 0 * x 5) + (-1 / 2 : ℝ) * (x 1 * x 3) +
        (1 / 2 : ℝ) * (x 3 * x 4) + (1 / 2 : ℝ) * (x 3 * x 5) + (1 / 2 : ℝ) * (x 4 * x 5)) ^ 2 +
      (3 / 4 : ℝ) * (x 0 * x 5 + (1 / 3 : ℝ) * (x 1 * x 3) + (2 / 3 : ℝ) * (x 1 * x 5) +
        (1 / 3 : ℝ) * (x 3 * x 4) + (1 / 3 : ℝ) * (x 3 * x 5) + (1 / 3 : ℝ) * (x 4 * x 5)) ^ 2 +
      (2 / 3 : ℝ) * (x 1 * x 3 + (1 / 2 : ℝ) * (x 1 * x 5) + x 3 * x 4 + x 3 * x 5 +
        x 4 * x 5) ^ 2 +
      (1 / 2 : ℝ) * (x 1 * x 5) ^ 2 :=
        add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 5 * x 0 + x 5 * x 1 + x 5 * x 2 + x 5 * x 6 + (1 / 2 : ℝ) * (x 0 * x 1) +
        (1 / 2 : ℝ) * (x 0 * x 2) + (1 / 2 : ℝ) * (x 1 * x 2) + (1 / 2 : ℝ) * (x 2 * x 6)) ^ 2 +
      (3 / 4 : ℝ) * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2 + (1 / 3 : ℝ) * (x 2 * x 6)) ^ 2 +
      (2 / 3 : ℝ) * (x 2 * x 6) ^ 2 :=
        add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 4 * x 0 + x 4 * x 1 + x 4 * x 2 + x 4 * x 6 + (1 / 2 : ℝ) * (x 0 * x 1) +
        (1 / 2 : ℝ) * (x 0 * x 2) + (1 / 2 : ℝ) * (x 1 * x 2) + x 1 * x 6 +
        (1 / 2 : ℝ) * (x 2 * x 6)) ^ 2 +
      (3 / 4 : ℝ) * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2 + (1 / 3 : ℝ) * (x 2 * x 6)) ^ 2 +
      (2 / 3 : ℝ) * (x 2 * x 6) ^ 2 :=
        add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 4 * x 0 + (1 / 2 : ℝ) * (x 4 * x 2) + x 5 * x 0 + (1 / 2 : ℝ) * (x 5 * x 1) +
        (1 / 2 : ℝ) * (x 5 * x 2) + x 0 * x 1 + x 0 * x 2 + x 1 * x 2) ^ 2 +
      (3 / 4 : ℝ) * (x 4 * x 2 + (-1 / 3 : ℝ) * (x 5 * x 1) + (1 / 3 : ℝ) * (x 5 * x 2)) ^ 2 +
      (2 / 3 : ℝ) * (x 5 * x 1 + (1 / 2 : ℝ) * (x 5 * x 2)) ^ 2 +
      (1 / 2 : ℝ) * (x 5 * x 2) ^ 2 :=
        add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 3 * x 1 + x 3 * x 0 + x 3 * x 2 + x 3 * x 6 + (1 / 2 : ℝ) * (x 1 * x 0) +
        (1 / 2 : ℝ) * (x 1 * x 2) + (1 / 2 : ℝ) * (x 0 * x 2) + x 0 * x 6 +
        (1 / 2 : ℝ) * (x 2 * x 6)) ^ 2 +
      (3 / 4 : ℝ) * (x 1 * x 0 + x 1 * x 2 + x 0 * x 2 + (1 / 3 : ℝ) * (x 2 * x 6)) ^ 2 +
      (2 / 3 : ℝ) * (x 2 * x 6) ^ 2 :=
        add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 3 * x 1 + (1 / 2 : ℝ) * (x 3 * x 2) + x 5 * x 1 + (1 / 2 : ℝ) * (x 5 * x 0) +
        (1 / 2 : ℝ) * (x 5 * x 2) + x 1 * x 0 + x 1 * x 2 + x 0 * x 2) ^ 2 +
      (3 / 4 : ℝ) * (x 3 * x 2 + (-1 / 3 : ℝ) * (x 5 * x 0) + (1 / 3 : ℝ) * (x 5 * x 2)) ^ 2 +
      (2 / 3 : ℝ) * (x 5 * x 0 + (1 / 2 : ℝ) * (x 5 * x 2)) ^ 2 +
      (1 / 2 : ℝ) * (x 5 * x 2) ^ 2 :=
        add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring
  · calc
      0 ≤ (x 3 * x 1 + (1 / 2 : ℝ) * (x 3 * x 2) + (-1 / 2 : ℝ) * (x 4 * x 0) +
        (1 / 2 : ℝ) * (x 0 * x 1) + (1 / 2 : ℝ) * (x 0 * x 2) + (1 / 2 : ℝ) * (x 1 * x 2)) ^ 2 +
      (3 / 4 : ℝ) * (x 3 * x 2 + (1 / 3 : ℝ) * (x 4 * x 0) + (2 / 3 : ℝ) * (x 4 * x 2) +
        (1 / 3 : ℝ) * (x 0 * x 1) + (1 / 3 : ℝ) * (x 0 * x 2) + (1 / 3 : ℝ) * (x 1 * x 2)) ^ 2 +
      (2 / 3 : ℝ) * (x 4 * x 0 + (1 / 2 : ℝ) * (x 4 * x 2) + x 0 * x 1 + x 0 * x 2 +
        x 1 * x 2) ^ 2 +
      (1 / 2 : ℝ) * (x 4 * x 2) ^ 2 :=
        add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by
        norm_num [rayleigh, basisValue, pairs, Function.update]
        ring

end Certificates

end RayleighCertificate

/-! The following evaluation-level ingredients for the multi-affine Rayleigh criterion use
coordinate interpolation, rather than a general stability-preserver theorem. -/

namespace RayleighCriterion
open Complex Filter Topology

variable {σ : Type*} [DecidableEq σ]

private abbrev Point (σ : Type*) := σ → ℂ

private def upperOn (s : Finset σ) (z : Point σ) : Prop := ∀ i ∈ s, 0 < (z i).im

private def sepAffine (f : Point σ → ℂ) : Prop :=
  ∀ z i t, f (Function.update z i t) = f (Function.update z i 0) +
    t * (f (Function.update z i 1) - f (Function.update z i 0))

private def sepPolynomial (f : Point σ → ℂ) : Prop :=
  ∀ z i, ∃ p : Polynomial ℂ, ∀ t, f (Function.update z i t) = p.eval t

private def dependsOn (s : Finset σ) (f : Point σ → ℂ) : Prop :=
  ∀ z w, (∀ i ∈ s, z i = w i) → f z = f w

private def realOnReal (f : Point σ → ℂ) : Prop :=
  ∀ x : σ → ℝ, (f (fun i ↦ (x i : ℂ))).im = 0

private def cut (f : Point σ → ℂ) (i : σ) (t : ℂ) (x : Point σ) : ℂ :=
  f (Function.update x i t)

private def difference (f : Point σ → ℂ) (i j : σ) (x : Point σ) : ℂ :=
  cut (cut f i 1) j 0 x * cut (cut f i 0) j 1 x -
    cut (cut f i 0) j 0 x * cut (cut f i 1) j 1 x

private def rayleighOn (s : Finset σ) (f : Point σ → ℂ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x : σ → ℝ,
    0 ≤ (difference f i j (fun k ↦ (x k : ℂ))).re

private lemma sepAffine.polynomial {f : Point σ → ℂ} (hf : sepAffine f) : sepPolynomial f := by
  intro z i
  refine ⟨Polynomial.C (cut f i 0 z) + Polynomial.X *
    Polynomial.C (cut f i 1 z - cut f i 0 z), fun t ↦ ?_⟩
  simpa [cut] using hf z i t

private lemma sepPolynomial.mul {f g : Point σ → ℂ} (hf : sepPolynomial f) (hg : sepPolynomial g) :
    sepPolynomial (fun z ↦ f z * g z) := by
  intro z i
  obtain ⟨p, hp⟩ := hf z i
  obtain ⟨q, hq⟩ := hg z i
  exact ⟨p*q, fun t ↦ by simp [hp, hq]⟩

private lemma sepPolynomial.sub {f g : Point σ → ℂ} (hf : sepPolynomial f) (hg : sepPolynomial g) :
    sepPolynomial (fun z ↦ f z - g z) := by
  intro z i
  obtain ⟨p, hp⟩ := hf z i
  obtain ⟨q, hq⟩ := hg z i
  exact ⟨p-q, fun t ↦ by simp [hp, hq]⟩

private lemma sepAffine.cut {f : Point σ → ℂ} (hf : sepAffine f) (i : σ) (t : ℂ) :
    sepAffine (cut f i t) := by
  intro z j a
  change f (Function.update (Function.update z j a) i t) =
    f (Function.update (Function.update z j 0) i t) +
      a * (f (Function.update (Function.update z j 1) i t) -
        f (Function.update (Function.update z j 0) i t))
  by_cases h : j = i
  · subst j
    simp only [Function.update_idem, sub_self, mul_zero, add_zero]
  · simpa only [Function.update_comm h] using hf (Function.update z i t) j a

private lemma sepAffine.sub {f g : Point σ → ℂ} (hf : sepAffine f) (hg : sepAffine g) :
    sepAffine (fun z ↦ f z - g z) := by
  intro z i t
  dsimp only
  rw [hf z i t, hg z i t]
  ring

-- A separately polynomial function that is zero on all real tuples is zero on all tuples.
private lemma zero_of_real_values {f : Point σ → ℂ} [Finite σ]
    (hf : sepPolynomial f) (hr : ∀ x : σ → ℝ, f (fun i ↦ (x i : ℂ)) = 0) :
    ∀ z, f z = 0 := by
  classical
  let _ := Fintype.ofFinite σ
  have extend (s : Finset σ) : ∀ z : Point σ, (∀ i ∉ s, (z i).im = 0) → f z = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro z hz
      have he : (fun i ↦ ((z i).re : ℂ)) = z := by
        funext i
        apply Complex.ext <;> simp [hz i]
      simpa only [he] using hr (fun i ↦ (z i).re)
    | insert i s hi ih =>
      intro z hz
      obtain ⟨p, hp⟩ := hf z i
      have hp' (r : ℝ) : p.eval (r : ℂ) = 0 := by
        rw [← hp]
        refine ih _ fun j hj ↦ ?_
        by_cases hji : j = i
        · subst j
          simp
        · rw [Function.update_of_ne hji]
          exact hz j (by simp [hji, hj])
      have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p <|
        (Set.infinite_range_of_injective Complex.ofReal_injective).mono (by
          rintro _ ⟨r, rfl⟩
          exact hp' r)
      simpa only [Function.update_eq_self, hp0, Polynomial.eval_zero] using hp (z i)
  exact fun z ↦ extend Finset.univ z (by simp)

omit [DecidableEq σ] in
private lemma upperOn_convex (s : Finset σ) : Convex ℝ {z : Point σ | upperOn s z} := by
  intro z hz w hw a b ha hb hab i hi
  have hzi := hz i hi
  have hwi := hw i hi
  change 0 < (a • z i + b • w i).im
  rw [Complex.add_im, Complex.smul_im, Complex.smul_im]
  rcases eq_or_lt_of_le ha with rfl | hapos
  · simp_all
  · exact add_pos_of_pos_of_nonneg (mul_pos hapos hzi) (mul_nonneg hb hwi.le)

private lemma im_mul_conj_of_real {g h : Point σ → ℂ} (hg : sepAffine g) (hh : sepAffine h)
    (gr : realOnReal g) (hr : realOnReal h) (j : σ) (x : σ → ℝ) :
    (g (Function.update (fun i ↦ (x i : ℂ)) j Complex.I) *
      star (h (Function.update (fun i ↦ (x i : ℂ)) j Complex.I))).im =
      (cut h j 0 (fun i ↦ (x i : ℂ)) * cut g j 1 (fun i ↦ (x i : ℂ)) -
        cut g j 0 (fun i ↦ (x i : ℂ)) * cut h j 1 (fun i ↦ (x i : ℂ))).re := by
  have lift (a : ℝ) : Function.update (fun i ↦ (x i : ℂ)) j (a : ℂ) =
      (fun i ↦ (Function.update x j a i : ℂ)) := by
    funext i
    by_cases hi : i = j <;> simp [hi]
  have hg0 := gr (Function.update x j 0)
  have hg1 := gr (Function.update x j 1)
  have hh0 := hr (Function.update x j 0)
  have hh1 := hr (Function.update x j 1)
  rw [← lift] at hg0 hg1 hh0 hh1
  simp only [Complex.ofReal_zero, Complex.ofReal_one] at hg0 hg1 hh0 hh1
  rw [hg, hh]
  simp only [cut, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, hg0, hg1, hh0, hh1]
  ring

private lemma im_mul_conj_div (u v : ℂ) (hv : v ≠ 0) :
    (u * star v).im = (u / v).im * Complex.normSq v := by
  conv_lhs => rw [← div_mul_cancel₀ u hv, mul_assoc, Complex.star_def, Complex.mul_conj]
  simp [Complex.mul_im]

private lemma reciprocal_nat_limit : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

omit [DecidableEq σ] in
private lemma push_upper (s : Finset σ) {F : Point σ → ℝ} (hF : Continuous F)
    (hn : ∀ z, upperOn s z → F z ≤ 0) (z : Point σ)
    (hz : ∀ i ∈ s, 0 ≤ (z i).im) : F z ≤ 0 := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let w (n : ℕ) : Point σ := fun i ↦ z i + (δ n : ℂ) * Complex.I
  have hδ : Tendsto δ atTop (𝓝 0) := reciprocal_nat_limit
  have hw : Tendsto w atTop (𝓝 z) := by
    rw [tendsto_pi_nhds]
    intro i
    simpa [w] using
      (tendsto_const_nhds (x := z i)).add
        ((Complex.continuous_ofReal.tendsto 0).comp hδ |>.mul_const I)
  apply isClosed_Iic.mem_of_tendsto ((hF.tendsto _).comp hw)
  exact Eventually.of_forall fun n ↦ hn (w n) fun i hi ↦ by
    have hd : 0 < δ n := by dsimp [δ]; positivity
    simp only [w, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, zero_mul, add_zero]
    exact add_pos_of_nonneg_of_pos (hz i hi) hd

private lemma cross_update {g h : Point σ → ℂ} (hg : sepAffine g) (hh : sepAffine h)
    (z : Point σ) (j : σ) (t : ℂ) :
    h z * g (Function.update z j t) - g z * h (Function.update z j t) =
      (t - z j) * (cut h j 0 z * cut g j 1 z - cut g j 0 z * cut h j 1 z) := by
  have g0 := hg z j (z j)
  have h0 := hh z j (z j)
  rw [Function.update_eq_self] at g0 h0
  rw [hg z j t, hh z j t, g0, h0]
  dsimp only [cut]
  ring

private lemma compare_on_upper {g h : Point σ → ℂ} [Finite σ] {s : Finset σ}
    (hg : sepAffine g) (hh : sepAffine h) (hgd : dependsOn s g) (hhd : dependsOn s h)
    (gr : realOnReal g) (hr : realOnReal h) (gc : Continuous g) (hc : Continuous h)
    (hb : ∀ z, upperOn s z → h z ≠ 0)
    (hray : ∀ j ∈ s, ∀ x : σ → ℝ,
      0 ≤ (cut h j 0 (fun i ↦ (x i : ℂ)) * cut g j 1 (fun i ↦ (x i : ℂ)) -
        cut g j 0 (fun i ↦ (x i : ℂ)) * cut h j 1 (fun i ↦ (x i : ℂ))).re)
    (hslice : ∀ r : ℝ, (∀ z, g z + (r : ℂ) * h z = 0) ∨
      ∀ z, upperOn s z → g z + (r : ℂ) * h z ≠ 0) :
    ∀ z, upperOn s z → 0 ≤ (g z * star (h z)).im := by
  let F (z : Point σ) : ℝ := (g z * star (h z)).im
  have hF : Continuous F := Complex.continuous_im.comp (gc.mul (Complex.continuous_conj.comp hc))
  intro z hz
  by_contra! hn
  change F z < 0 at hn
  have hnz (w : Point σ) (hw : upperOn s w) : F w ≠ 0 := by
    intro he
    have hr' : (g w / h w).im = 0 := by
      change (g w * star (h w)).im = 0 at he
      rw [im_mul_conj_div _ _ (hb w hw), mul_eq_zero] at he
      exact he.resolve_right (Complex.normSq_pos.mpr (hb w hw)).ne'
    let r := (g w / h w).re
    have hr'' : (r : ℂ) = g w / h w := by apply Complex.ext <;> simp [r, hr']
    obtain hzero | hno := hslice (-r)
    · have hgz := hzero z
      rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg, sub_eq_zero] at hgz
      have hc₀ : F z = 0 := by
        change (g z * (starRingEnd ℂ) (h z)).im = 0
        rw [hgz, mul_assoc, Complex.mul_conj, Complex.mul_im]
        simp
      linarith
    · apply hno w hw
      simp [hr'', div_mul_cancel₀ _ (hb w hw)]
  have hall (w : Point σ) (hw : upperOn s w) : F w ≤ 0 := by
    by_contra! hp
    obtain ⟨v, hv, hval⟩ := (upperOn_convex s).isPreconnected.intermediate_value hz hw
      hF.continuousOn (show 0 ∈ Set.Icc (F z) (F w) from ⟨hn.le, hp.le⟩)
    exact hnz v hv hval
  have hD (j : σ) (hj : j ∈ s) (w : Point σ) :
      cut h j 0 w * cut g j 1 w - cut g j 0 w * cut h j 1 w = 0 := by
    apply zero_of_real_values (f := fun w ↦
      cut h j 0 w * cut g j 1 w - cut g j 0 w * cut h j 1 w) _ _ w
    · exact (((hh.cut j 0).polynomial).mul ((hg.cut j 1).polynomial)).sub
        (((hg.cut j 0).polynomial).mul ((hh.cut j 1).polynomial))
    · intro x
      let a : Point σ := fun i ↦ (x i : ℂ)
      let v := Function.update a j I
      have hv (i : σ) (hi : i ∈ s) : 0 ≤ (v i).im := by
        by_cases hji : i = j <;> simp [v, a, hji]
      have hle := push_upper s hF hall v hv
      rw [show F v = _ from im_mul_conj_of_real hg hh gr hr j x] at hle
      have hge := hray j hj x
      have hi (f : Point σ → ℂ) (hf : realOnReal f) (b : ℝ) : (cut f j b a).im = 0 := by
        have e : Function.update a j (b : ℂ) = fun i ↦ (Function.update x j b i : ℂ) := by
          funext i
          by_cases hji : i = j <;> simp [a, hji]
        exact (congrArg (fun w ↦ (f w).im) e).trans (hf (Function.update x j b))
      have ih0 : (cut h j 0 a).im = 0 := by simpa only [Complex.ofReal_zero] using hi h hr 0
      have ih1 : (cut h j 1 a).im = 0 := by simpa only [Complex.ofReal_one] using hi h hr 1
      have ig0 : (cut g j 0 a).im = 0 := by simpa only [Complex.ofReal_zero] using hi g gr 0
      have ig1 : (cut g j 1 a).im = 0 := by simpa only [Complex.ofReal_one] using hi g gr 1
      change cut h j 0 a * cut g j 1 a - cut g j 0 a * cut h j 1 a = 0
      apply Complex.ext
      · exact le_antisymm hle hge
      · simp [Complex.sub_im, Complex.mul_im, ih0, ih1, ig0, ig1]
  -- Along every coordinate line the two functions have zero determinant. Starting from a
  -- strictly upper tuple, update coordinates one at a time to keep their ratio fixed.
  let c := g z / h z
  have hcz : g z = c * h z := (div_mul_cancel₀ _ (hb z hz)).symm
  have hlocal (w : Point σ) (hw : upperOn s w) (he : g w = c * h w)
      (j : σ) (hj : j ∈ s) (t : ℂ) :
      g (Function.update w j t) = c * h (Function.update w j t) := by
    have hx := cross_update hg hh w j t
    rw [hD j hj w, mul_zero, he] at hx
    have hprod : h w * (g (Function.update w j t) - c * h (Function.update w j t)) = 0 := by
      linear_combination hx
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (hb w hw))
  have hglob (w : Point σ) (hw : upperOn s w) : g w = c * h w := by
    have induce (a : Finset σ) (ha : a ⊆ s) :
        g (fun j ↦ if j ∈ a then w j else z j) = c * h (fun j ↦ if j ∈ a then w j else z j) := by
      induction a using Finset.induction_on with
      | empty => simpa using hcz
      | insert j a hj ih =>
        let v : Point σ := fun k ↦ if k ∈ a then w k else z k
        have hv (k : σ) (hk : k ∈ s) : 0 < (v k).im := by
          dsimp [v]
          split <;> [exact hw k hk; exact hz k hk]
        have he := hlocal v hv (ih (fun k hk ↦ ha (Finset.mem_insert_of_mem hk))) j
          (ha (Finset.mem_insert_self j a)) (w j)
        have heq : Function.update v j (w j) = fun k ↦ if k ∈ insert j a then w k else z k := by
          funext k
          by_cases hkj : k = j <;> simp [v, hkj]
        rwa [heq] at he
    let v : Point σ := fun j ↦ if j ∈ s then w j else z j
    have hv (j : σ) (hj : j ∈ s) : v j = w j := by simp [v, hj]
    rw [← hgd v w hv, ← hhd v w hv]
    exact induce s (by rfl)
  obtain ⟨x, hx⟩ : ∃ x : σ → ℝ, h (fun i ↦ (x i : ℂ)) ≠ 0 := by
    by_contra! he
    exact hb z hz (zero_of_real_values hh.polynomial he z)
  -- The constant ratio extends by continuity to a real tuple with nonzero denominator.
  let N (w : Point σ) : ℝ := ‖g w - c * h w‖
  have hN : Continuous N := (gc.sub (continuous_const.mul hc)).norm
  have hbN : ∀ w, upperOn s w → N w ≤ 0 := by
    intro w hw
    simp [N, hglob w hw]
  have hNle := push_upper s hN hbN (fun i ↦ (x i : ℂ)) (by simp)
  have he : g (fun i ↦ (x i : ℂ)) = c * h (fun i ↦ (x i : ℂ)) :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hNle (norm_nonneg _)))
  have him := congrArg Complex.im he
  rw [gr x, Complex.mul_im, hr x, mul_zero, zero_add] at him
  have hreal : (h (fun i ↦ (x i : ℂ))).re ≠ 0 := by
    intro hz'
    apply hx
    apply Complex.ext <;> simp [hz', hr x]
  have hc' : c.im = 0 := (mul_eq_zero.mp him.symm).resolve_right hreal
  have hz' : F z = c.im * Complex.normSq (h z) := im_mul_conj_div _ _ (hb z hz)
  rw [hz', hc', zero_mul] at hn
  exact lt_irrefl _ hn

private lemma update_real (x : σ → ℝ) (i : σ) (a : ℝ) :
    Function.update (fun j ↦ (x j : ℂ)) i (a : ℂ) =
      (fun j ↦ (Function.update x i a j : ℂ)) := by
  funext j
  by_cases hj : j = i <;> simp [hj]

private lemma difference_mul (c : ℂ) (f : Point σ → ℂ) (j k : σ) (z : Point σ) :
    difference (fun w ↦ c * f w) j k z = c ^ 2 * difference f j k z := by
  simp only [cut, difference]
  ring

/-- The full Rayleigh criterion, in the form needed for evaluations of a real multi-affine
polynomial. Each restriction to one real coordinate inherits the same inequalities. -/
private theorem rayleighCriterion [Finite σ] (s : Finset σ) (f : Point σ → ℂ)
    (ha : sepAffine f) (hd : dependsOn s f) (hr : realOnReal f) (hc : Continuous f)
    (hR : rayleighOn s f) : (∀ z, f z = 0) ∨ ∀ z, upperOn s z → f z ≠ 0 := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    by_cases h : f 0 = 0
    · left; intro z; exact (hd z 0 (by simp)).trans h
    · right; intro z _; simpa only [hd z 0 (by simp)] using h
  | insert i s hi ih =>
    let g := cut f i 0
    let h (z : Point σ) := cut f i 1 z - g z
    have cAff (a : ℂ) : sepAffine (cut f i a) := ha.cut _ _
    have cDep (a : ℂ) : dependsOn s (cut f i a) := by
      intro z w hz
      apply hd
      intro j hj
      by_cases hji : j = i
      · subst j; simp
      · simp only [Function.update_of_ne hji]
        exact hz j ((Finset.mem_insert.mp hj).resolve_left hji)
    have cReal (a : ℝ) : realOnReal (cut f i a) := by
      intro x
      simpa only [cut, update_real] using hr (Function.update x i a)
    have cCont (a : ℂ) : Continuous (cut f i a) := by
      apply hc.comp
      apply continuous_pi fun j ↦ ?_
      by_cases hji : j = i
      · subst j; simpa only [Function.update_self] using (continuous_const (y := a))
      · simpa only [Function.update_of_ne hji] using continuous_apply j
    have hAff : sepAffine h := (cAff 1).sub (cAff 0)
    have hDep : dependsOn s h := by
      intro z w hz
      simp only [h, g, cDep _ z w hz]
    have hReal : realOnReal h := by
      intro x
      have h0 := cReal 0 x
      have h1 := cReal 1 x
      simp only [Complex.ofReal_zero, Complex.ofReal_one] at h0 h1
      change (cut f i 1 _ - cut f i 0 _).im = 0
      simp only [Complex.sub_im, h0, h1, sub_self]
    have hCont : Continuous h := (cCont 1).sub (cCont 0)
    have cForm (a : ℂ) : cut f i a = fun z ↦ g z + a * h z := by
      funext z
      exact ha z i a
    have cRay (a : ℝ) : rayleighOn s (cut f i a) := by
      intro j hj k hk hjk x
      have hji : j ≠ i := fun he ↦ hi (he ▸ hj)
      have hki : k ≠ i := fun he ↦ hi (he ▸ hk)
      have ht := hR j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk
        (Function.update x i a)
      simpa only [difference, cut, ← update_real, Function.update_comm hji,
        Function.update_comm hki] using ht
    have hRay : rayleighOn s h := by
      intro j hj k hk hjk x
      let y : Point σ := fun l ↦ (x l : ℂ)
      have he (t : ℝ) (ht : t ≠ 0) :
          (fun w ↦ h w + (t : ℂ) * g w) = fun w ↦ (t : ℂ) * cut f i (↑t⁻¹) w := by
        funext w
        rw [cForm, mul_add, ← mul_assoc, Complex.ofReal_inv,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht), one_mul, add_comm]
      have hpos (t : ℝ) (ht : t ≠ 0) :
          0 ≤ (difference (fun w ↦ h w + (t : ℂ) * g w) j k y).re := by
        rw [he t ht, difference_mul]
        simpa [Complex.mul_re, ← Complex.ofReal_pow] using
          mul_nonneg (sq_nonneg t) (cRay (t⁻¹) j hj k hk hjk x)
      have hC : Continuous (fun t : ℝ ↦
          (difference (fun w ↦ h w + (t : ℂ) * g w) j k y).re) := by
        unfold difference cut
        fun_prop
      let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
      have hδ : Tendsto δ atTop (𝓝 0) := reciprocal_nat_limit
      have hn := isClosed_Ici.mem_of_tendsto ((hC.tendsto _).comp hδ)
        (Eventually.of_forall fun n ↦ hpos (δ n) (by dsimp [δ]; positivity))
      simpa using hn
    have slices (a : ℝ) : (∀ z, g z + (a : ℂ) * h z = 0) ∨
        ∀ z, upperOn s z → g z + (a : ℂ) * h z ≠ 0 := by
      simpa only [cForm] using ih (cut f i a) (cAff _) (cDep _) (cReal a) (cCont _) (cRay a)
    have fForm (z : Point σ) : f z = g z + z i * h z := by
      simpa only [cut, Function.update_eq_self] using congrFun (cForm (z i)) z
    obtain hzero | hnonzero := ih h hAff hDep hReal hCont hRay
    · simpa only [fForm, hzero, mul_zero, add_zero, upperOn, Finset.mem_insert] using
        (slices 0).imp (fun h0 z ↦ by simpa using h0 z) (fun h0 z hz ↦ by
          simpa using h0 z (fun j hj ↦ hz j (Or.inr hj)))
    right
    intro z hz hfz
    have hzs : upperOn s z := fun j hj ↦ hz j (Finset.mem_insert_of_mem hj)
    have hRay' (j : σ) (hj : j ∈ s) (x : σ → ℝ) :
        0 ≤ (cut h j 0 (fun k ↦ (x k : ℂ)) * cut g j 1 (fun k ↦ (x k : ℂ)) -
          cut g j 0 (fun k ↦ (x k : ℂ)) * cut h j 1 (fun k ↦ (x k : ℂ))).re := by
      have hij : i ≠ j := fun he ↦ hi (he ▸ hj)
      convert hR i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj) hij x using 1
      congr 1
      dsimp only [difference, cut, g, h]
      ring
    have hsign := compare_on_upper (cAff 0) hAff (cDep 0) hDep (cReal 0) hReal
      (cCont 0) hCont hnonzero hRay' slices z hzs
    have hg : g z = -(z i * h z) := by simpa [eq_neg_iff_add_eq_zero] using (fForm z).symm.trans hfz
    have hsg : (g z * star (h z)).im = -(z i).im * Complex.normSq (h z) := by
      rw [hg, neg_mul, mul_assoc, Complex.star_def, Complex.mul_conj, Complex.neg_im,
        Complex.mul_im]
      simp
    rw [hsg] at hsign
    have hneg : -(z i).im < 0 := neg_neg_of_pos (hz i (Finset.mem_insert_self i s))
    exact (not_lt_of_ge hsign) (mul_neg_of_neg_of_pos hneg
      (Complex.normSq_pos.mpr (hnonzero z hzs)))

end RayleighCriterion

namespace RayleighCriterion

open RayleighCertificate

private lemma map_basisValue {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (b : Bool) (x : Fin 7 → R) :
    f (basisValue b x) = basisValue b (fun i ↦ f (x i)) := by
  cases b <;> simp [basisValue, RayleighCertificate.pairs]

private lemma basisValue_affine (b : Bool) : sepAffine (basisValue (R := ℂ) b) := by
  intro z i t
  fin_cases i <;> cases b <;>
    norm_num [basisValue, RayleighCertificate.pairs, Function.update] <;> ring

private lemma basisValue_continuous (b : Bool) : Continuous (basisValue (R := ℂ) b) := by
  cases b <;> unfold basisValue RayleighCertificate.pairs <;>
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] <;> fun_prop

private lemma basisValue_real (b : Bool) : realOnReal (basisValue (R := ℂ) b) := by
  intro x
  change (basisValue b (fun i ↦ Complex.ofRealHom (x i))).im = 0
  rw [← map_basisValue]
  exact Complex.ofReal_im _

private lemma difference_symm {σ : Type*} [DecidableEq σ] (f : Point σ → ℂ)
    {i j : σ} (hij : i ≠ j) (z : Point σ) :
    difference f i j z = difference f j i z := by
  simp only [difference, cut, Function.update_comm hij]
  ring

private lemma eval_difference_eq (b : Bool) {i j : Fin 7} (hij : i ≠ j) (x : Fin 7 → ℝ) :
    (difference (basisValue (R := ℂ) b) i j (fun k ↦ (x k : ℂ))).re = rayleigh b i j x := by
  have hc (u v : ℝ) :
      basisValue b (Function.update (Function.update (fun k ↦ (x k : ℂ)) j (v : ℂ)) i (u : ℂ)) =
        ((basisValue b (Function.update (Function.update x i u) j v) : ℝ) : ℂ) := by
    have h₁ := update_real x j v
    have h₂ := update_real (Function.update x j v) i u
    rw [h₁, h₂]
    change basisValue b
      (fun k ↦ Complex.ofRealHom (Function.update (Function.update x j v) i u k)) = _
    rw [← map_basisValue, Function.update_comm hij]
    rfl
  have h00 := hc 0 0
  have h01 := hc 0 1
  have h10 := hc 1 0
  have h11 := hc 1 1
  simp only [Complex.ofReal_zero, Complex.ofReal_one] at h00 h01 h10 h11
  simp only [difference, cut, rayleigh, h00, h01, h10, h11,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]

private lemma basisValue_rayleigh (b : Bool) : rayleighOn Finset.univ (basisValue (R := ℂ) b) := by
  intro i _ j _ hij x
  have hr (i j : Fin 7) (hij : i < j) : 0 ≤ rayleigh b i j x := by
    cases b
    · exact rayleighP_nonneg i j hij x
    · exact rayleighQ_nonneg i j hij x
  rcases lt_or_gt_of_ne hij with h | h
  · rw [eval_difference_eq b hij]
    exact hr _ _ h
  · rw [difference_symm _ hij, eval_difference_eq b hij.symm]
    exact hr _ _ h

/-- Both exact basis polynomials are nonvanishing throughout the open upper half-plane. -/
private lemma basisValue_stable (b : Bool) (z : Fin 7 → ℂ) (hz : ∀ i, 0 < (z i).im) :
    basisValue b z ≠ 0 := by
  have hdep : dependsOn Finset.univ (basisValue (R := ℂ) b) := by
    intro x y h
    exact congrArg (basisValue b) (funext (fun i ↦ h i (Finset.mem_univ _)))
  obtain h | h := rayleighCriterion Finset.univ (basisValue (R := ℂ) b) (basisValue_affine b)
    hdep (basisValue_real b) (basisValue_continuous b) (basisValue_rayleigh b)
  · have hc := h (fun _ ↦ 1)
    cases b <;> norm_num [basisValue, RayleighCertificate.pairs] at hc
  · exact h z (fun i _ ↦ hz i)

end RayleighCriterion

/-! Proposition 2.11 with the boundary handled by the proved closed-half-plane specialization. -/

namespace StableToRealZero
open MvPolynomial

/-- A nonzero axial section of a real stable polynomial along a nonnegative direction
is real-rooted. -/
private lemma eval_line_im_eq_zero {σ : Type*} {p : MvPolynomial σ ℝ}
    (hp : (map Complex.ofRealHom p).IsStable)
    (a b : σ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hnz : ∃ x : ℝ, eval₂ Complex.ofRealHom (fun i ↦ (x : ℂ) * (a i : ℂ) + (b i : ℂ)) p ≠ 0)
    (z : ℂ)
    (hz : eval₂ Complex.ofRealHom (fun i ↦ z * (a i : ℂ) + (b i : ℂ)) p = 0) : z.im = 0 := by
  classical
  let c (i : σ) : MvPolynomial (Option σ) ℂ :=
    C (a i : ℂ) * X none + C (b i : ℂ) + X (some i)
  let q : MvPolynomial (Option σ) ℂ := aeval c (map Complex.ofRealHom p)
  have he (w : Option σ → ℂ) : eval w q =
      eval₂ Complex.ofRealHom (fun i ↦ w none * (a i : ℂ) + (b i : ℂ) + w (some i)) p := by
    rw [eval₂_eq_eval_map, show eval w q = (eval w).comp (aeval c).toRingHom
      (map Complex.ofRealHom p) by rfl]
    have hhom : (eval w).comp (aeval c).toRingHom =
        eval (fun i ↦ w none * (a i : ℂ) + (b i : ℂ) + w (some i)) := by
      apply MvPolynomial.ringHom_ext
      · intro u; simp [c]
      · intro i; simp [c, mul_comm]
    rw [hhom]
  have hq : q.IsStable := by
    intro w hw
    rw [he, eval₂_eq_eval_map]
    apply hp
    intro i
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      mul_zero, zero_add, add_zero]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (hw none).le (ha i)) (hw (some i))
  let u := univariateSpecialization none (0 : Option σ → ℂ) q
  have hu (t : ℂ) : u.eval t =
      eval₂ Complex.ofRealHom (fun i ↦ t * (a i : ℂ) + (b i : ℂ)) p := by
    rw [show u = univariateSpecialization none (0 : Option σ → ℂ) q by rfl,
      eval_univariateSpecialization, he]
    simp
  have hu0 : u ≠ 0 := by
    obtain ⟨t, ht⟩ := hnz
    intro hzero
    exact ht (by rw [← hu, hzero, Polynomial.eval_zero])
  have hupper (t : ℂ) (ht : u.eval t = 0) : t.im ≤ 0 :=
    hq.roots_im_nonpos_univariateSpecialization none 0 (by simp) hu0 t
      ((Polynomial.mem_roots hu0).mpr ht)
  have hconj : u.eval (star z) = 0 := by
    rw [hu]
    have heval := congrArg (starRingEnd ℂ) hz
    rw [map_zero, hom_eval₂] at heval
    rw [show (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom by
      exact RingHom.ext fun r ↦ Complex.conj_ofReal r] at heval
    simpa using heval
  have hle := hupper z (by rw [hu, hz])
  have hge := hupper (star z) hconj
  change -(z.im) ≤ 0 at hge
  linarith

private lemma inv_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : z⁻¹.im ≠ 0 := by
  rw [Complex.inv_im]
  refine div_ne_zero (neg_ne_zero.mpr hz) ?_
  exact (Complex.normSq_pos.mpr (by rintro rfl; exact hz (by simp))).ne'

private lemma continuous_eval_affine {σ : Type*} (p : MvPolynomial σ ℝ) (a b : σ → ℝ) :
    Continuous (fun x : ℝ ↦ eval (fun i ↦ a i + x * b i) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [eval_C] using (continuous_const (y := r))
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp =>
    have hi : Continuous (fun x : ℝ ↦ a i + x * b i) :=
      continuous_const.add (continuous_id.mul continuous_const)
    simpa only [map_mul, eval_X] using hp.fun_mul hi

private lemma axial_ne_zero_of_homogeneous {σ : Type*} {d : ℕ} {p : MvPolynomial σ ℝ}
    (hh : p.IsHomogeneous d) (a b : σ → ℝ) (ha : eval a p ≠ 0) :
    ∃ x : ℝ, eval₂ Complex.ofRealHom (fun i ↦ (x : ℂ) * (a i : ℂ) + (b i : ℂ)) p ≠ 0 := by
  classical
  by_contra! hn
  have hr (x : ℝ) : eval (fun i ↦ x * a i + b i) p = 0 := by
    apply Complex.ofReal_injective
    change Complex.ofRealHom _ = 0
    rw [eval₂_comp]
    change eval₂ Complex.ofRealHom (fun i ↦ Complex.ofRealHom (x * a i + b i)) p = 0
    simpa only [map_add, map_mul, Complex.ofRealHom_eq_coe] using hn x
  have hf (s : ℝ) (hs : s ≠ 0) : eval (fun i ↦ a i + s * b i) p = 0 := by
    have hfun : (fun i ↦ a i + s * b i) = s • (fun i ↦ s⁻¹ * a i + b i) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    rw [hfun, hh.eval_smul, hr, mul_zero]
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ : Filter.Tendsto δ Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl := ((continuous_eval_affine p a b).tendsto 0).comp hδ
  have hzero : Filter.Tendsto (fun n : ℕ ↦ eval (fun i ↦ a i + δ n * b i) p)
      Filter.atTop (nhds 0) := by
    convert (tendsto_const_nhds (x := (0 : ℝ))) using 1
    funext n
    exact hf (δ n) (by dsimp [δ]; positivity)
  exact ha (by simpa using tendsto_nhds_unique hl hzero)

private lemma shifted_eval_im_eq_zero {σ : Type*} {p : MvPolynomial σ ℝ} {d : ℕ}
    (hs : (map Complex.ofRealHom p).IsStable) (hh : p.IsHomogeneous d)
    (a b : σ → ℝ) (ha : ∀ i, 0 ≤ a i) (ha0 : eval a p ≠ 0) (z : ℂ)
    (hz : eval₂ Complex.ofRealHom (fun i ↦ (a i : ℂ) + z * (b i : ℂ)) p = 0) : z.im = 0 := by
  by_contra hn
  have hz0 : z ≠ 0 := by rintro rfl; exact hn (by simp)
  have he : (fun i ↦ (a i : ℂ) + z * (b i : ℂ)) =
      z • (fun i ↦ z⁻¹ * (a i : ℂ) + (b i : ℂ)) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, mul_add, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
  rw [he, eval₂_eq_eval_map, (hh.map Complex.ofRealHom).eval_smul, mul_eq_zero] at hz
  have hline := hz.resolve_left (pow_ne_zero _ hz0)
  rw [← eval₂_eq_eval_map] at hline
  exact inv_im_ne_zero hn (eval_line_im_eq_zero hs a b ha (axial_ne_zero_of_homogeneous hh a b ha0)
    z⁻¹ hline)

end StableToRealZero

section WitnessStability

open MvPolynomial RayleighCertificate

private abbrev W := Fin 6 ⊕ Fin 1
private def origin : W → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
private def seven {R : Type*} (a : W → R) (i : Fin 7) : R :=
  if h : i.val < 6 then a (.inl ⟨i.val, h⟩) else a (.inr 0)

private noncomputable def basis (b : Bool) : MvPolynomial W ℝ := basisValue b (seven X)

private lemma homogeneous_basis (b : Bool) : (basis b).IsHomogeneous 3 := by
  have hX (i : Fin 7) : (seven (X (R := ℝ)) i).IsHomogeneous 1 := by
    unfold seven
    split <;> exact MvPolynomial.isHomogeneous_X ℝ _
  have hp (i j k : Fin 7) := (((hX i).mul (hX j)).add ((hX i).mul (hX k))).add
    ((hX j).mul (hX k))
  have hs (i j k : Fin 7) := ((hX i).add (hX j)).add (hX k)
  have hc (i j k : Fin 7) := (hX i).mul ((hX j).add (hX k))
  have hA := ((hp 0 1 2).mul (hs 3 4 5)).add ((hs 0 1 2).mul (hp 3 4 5))
  have hB := (((((hp 0 1 2).add (hp 3 4 5)).add (hc 0 4 5)).add (hc 1 3 5)).add
    (hc 2 3 4))
  cases b
  · simpa only [basis, basisValue, RayleighCertificate.pairs, Bool.false_eq_true, ↓reduceIte,
      add_zero] using hA.add ((hX 6).mul hB)
  · simpa only [basis, basisValue, RayleighCertificate.pairs, ↓reduceIte] using
      hA.add ((hX 6).mul (hB.add ((hX 2).mul (hX 5))))

private lemma eval₂_basis (b : Bool) (w : W → ℂ) : (basis b).eval₂ Complex.ofRealHom w =
    basisValue b (seven w) := by
  cases b <;> norm_num [basis, basisValue, RayleighCertificate.pairs, seven,
    MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul]

private lemma stable_basis (b : Bool) : (map Complex.ofRealHom (basis b)).IsStable := by
  intro z hz
  rw [← eval₂_eq_eval_map, eval₂_basis]
  exact RayleighCriterion.basisValue_stable b _ (fun i ↦ by
    unfold seven
    split <;> apply hz)

private lemma eval_origin_basis (b : Bool) : eval origin (basis b) = 18 := by
  cases b <;> norm_num [basis, basisValue, RayleighCertificate.pairs, seven, origin]

private noncomputable def translateOrigin : MvPolynomial W ℝ →ₐ[ℝ] MvPolynomial W ℝ :=
  aeval (fun i ↦ X i + C (origin i))

private lemma translate_basisP : translateOrigin (basis false) = example61P := by
  norm_num [translateOrigin, basis, basisValue, RayleighCertificate.pairs, seven, origin,
    example61P, sharedCubic, privateQuadratic, pairs]

private lemma translate_basisQ : translateOrigin (basis true) = example61Q := by
  norm_num [translateOrigin, basis, basisValue, RayleighCertificate.pairs, seven, origin,
    example61Q, sharedCubic, privateQuadratic, relaxedQuadratic, pairs]

private lemma translate_basis_realZero (b : Bool) : IsRealZero (translateOrigin (basis b)) := by
  intro a t ht
  rw [← eval₂_eq_eval_map] at ht
  have ht' : (basis b).eval₂ Complex.ofRealHom (fun i ↦ (origin i : ℂ) + t * (a i : ℂ)) = 0 := by
    change ((eval₂Hom Complex.ofRealHom (fun i ↦ t * (a i : ℂ))).comp
      translateOrigin.toRingHom) (basis b) = 0 at ht
    rw [show translateOrigin.toRingHom = eval₂Hom C (fun i ↦ X i + C (origin i)) by rfl,
      comp_eval₂Hom] at ht
    have hf : (eval₂Hom Complex.ofRealHom (fun i ↦ t * (a i : ℂ))).comp C = Complex.ofRealHom := by
      ext r
      simp
    rw [hf] at ht
    simpa [add_comm] using ht
  exact StableToRealZero.shifted_eval_im_eq_zero (stable_basis b) (homogeneous_basis b) origin a
    (by intro i; cases i <;> simp [origin]) (by rw [eval_origin_basis]; norm_num) t ht'

/-- Sawall–Schweighofer's translated `P₇` basis polynomial is real zero. -/
public theorem example61P_isRealZero : IsRealZero example61P := by
  rw [← translate_basisP]
  exact translate_basis_realZero false

/-- Sawall–Schweighofer's translated `P₇′` basis polynomial is real zero. -/
public theorem example61Q_isRealZero : IsRealZero example61Q := by
  rw [← translate_basisQ]
  exact translate_basis_realZero true

end WitnessStability

namespace CommonDifference
open MvPolynomial

private noncomputable def kill {σ : Type*} [DecidableEq σ] (i : σ) :
    MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ :=
  aeval (fun j ↦ if j = i then 0 else X j)

private lemma kill_X {σ : Type*} [DecidableEq σ] (i j : σ) :
    kill i (X j) = if j = i then 0 else X j := by simp [kill]

private lemma X_dvd_sub_kill {σ : Type*} [DecidableEq σ] (i : σ) (p : MvPolynomial σ ℝ) :
    X i ∣ p - kill i p := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨0, by simp [kill]⟩
  | add p q hp hq =>
    rw [map_add, show p + q - (kill i p + kill i q) = (p - kill i p) + (q - kill i q) by ring]
    exact dvd_add hp hq
  | mul_X p j hp =>
    by_cases he : j = i
    · subst j
      exact ⟨p, by simp [kill_X, mul_comm]⟩
    · rw [map_mul, kill_X, ite_eq_right he, ← sub_mul]
      exact dvd_mul_of_dvd_left hp _

private lemma exists_mixed_factor {σ : Type*} [DecidableEq σ] {y z : σ} (hyz : y ≠ z)
    {p : MvPolynomial σ ℝ} (hy : kill y p = 0) (hz : kill z p = 0) :
    ∃ k, p = X y * X z * k := by
  obtain ⟨a, ha⟩ := X_dvd_sub_kill y p
  have ha' : p = X y * a := by simpa [hy] using ha
  have hzd : X z ∣ X y * a := by
    have hh := X_dvd_sub_kill z p
    rw [hz, sub_zero, ha'] at hh
    exact hh
  have hzX : ¬ (X z : MvPolynomial σ ℝ) ∣ X y := by
    simpa [X_dvd_X] using hyz.symm
  obtain ⟨k, rfl⟩ := ((X_dvd_mul_iff.mp hzd).resolve_left hzX)
  exact ⟨k, by rw [ha', mul_assoc]⟩

private noncomputable def shift {σ : Type*} (e : σ → ℝ) : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ :=
  aeval (fun i ↦ X i + C (e i))

end CommonDifference

namespace Centered

open MvPolynomial

private abbrev S := Fin 6 ⊕ (Fin 1 ⊕ Fin 1)
private abbrev W := Fin 6 ⊕ Fin 1

private def yi : S := .inr (.inl 0)
private def zi : S := .inr (.inr 0)
private def center : S → ℝ := Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)

private def left : W → S := Sum.map id Sum.inl
private def right : W → S := Sum.map id Sum.inr

private def pairs {R : Type*} [CommSemiring R] (a b c : R) : R := a*b + a*c + b*c
private def sharedCubic {R : Type*} [CommSemiring R] (x : Fin 6 → R) : R :=
  pairs (x 0) (x 1) (x 2) * (x 3 + x 4 + x 5) +
    (x 0 + x 1 + x 2) * pairs (x 3) (x 4) (x 5)
private def privateQuadratic {R : Type*} [CommSemiring R] (x : Fin 6 → R) : R :=
  pairs (x 0) (x 1) (x 2) + pairs (x 3) (x 4) (x 5) +
    x 0 * (x 4 + x 5) + x 1 * (x 3 + x 5) + x 2 * (x 3 + x 4)
private def relaxedQuadratic {R : Type*} [CommSemiring R] (x : Fin 6 → R) : R :=
  privateQuadratic x + x 2 * x 5

private def combined {R : Type*} [CommSemiring R] (x : Fin 6 → R) (y z : R) : R :=
  sharedCubic x + y * privateQuadratic x + z * relaxedQuadratic x

private noncomputable def unshifted : MvPolynomial S ℝ :=
  combined (fun i ↦ X (.inl i)) (X yi) (X zi)

private noncomputable def shifted (relaxed : Bool) : MvPolynomial W ℝ :=
  let a (i : Fin 6) : MvPolynomial W ℝ := X (.inl i) + 1
  sharedCubic a + X (.inr 0) * (if relaxed then relaxedQuadratic a else privateQuadratic a)

private noncomputable def dropZ : MvPolynomial S ℝ →ₐ[ℝ] MvPolynomial W ℝ :=
  aeval (Sum.elim (fun i => X (Sum.inl i)) (Sum.elim (fun j => X (Sum.inr j)) fun _ => 0))

private noncomputable def dropY : MvPolynomial S ℝ →ₐ[ℝ] MvPolynomial W ℝ :=
  aeval (Sum.elim (fun i => X (Sum.inl i)) (Sum.elim (fun _ => 0) fun k => X (Sum.inr k)))

private noncomputable def kill {σ : Type*} [DecidableEq σ] (i : σ) :
    MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ :=
  aeval (fun j ↦ if j = i then 0 else X j)

private noncomputable def shift {σ : Type*} (e : σ → ℝ) : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ :=
  aeval (fun i ↦ X i + C (e i))

private lemma shift_kill_eval (r : MvPolynomial S ℝ) :
    (kill zi (shift center r) = shift center (rename left (dropZ r))) ∧
    (kill yi (shift center r) = shift center (rename right (dropY r))) := by
  constructor
  · have hh : (kill zi).comp (shift center) =
        (shift center).comp ((rename left).comp dropZ) := by
      apply MvPolynomial.algHom_ext
      intro i
      cases i with
      | inl i => simp [kill, shift, center, dropZ, left, zi]
      | inr i =>
        rcases i with i | i <;>
          simp [kill, shift, center, dropZ, left, zi, Subsingleton.elim i 0]
    exact congrArg (fun f : MvPolynomial S ℝ →ₐ[ℝ] MvPolynomial S ℝ ↦ f r) hh
  · have hh : (kill yi).comp (shift center) =
        (shift center).comp ((rename right).comp dropY) := by
      apply MvPolynomial.algHom_ext
      intro i
      cases i with
      | inl i => simp [kill, shift, center, dropY, right, yi]
      | inr i =>
        rcases i with i | i <;>
          simp [kill, shift, center, dropY, right, yi, Subsingleton.elim i 0]
    exact congrArg (fun f : MvPolynomial S ℝ →ₐ[ℝ] MvPolynomial S ℝ ↦ f r) hh

private lemma shift_left_witness :
    shift center (rename left (shifted false)) = kill zi unshifted := by
  simp [shift, left, shifted, kill, unshifted, combined, center, sharedCubic, privateQuadratic,
    pairs, yi, zi]

private lemma shift_right_witness :
    shift center (rename right (shifted true)) = kill yi unshifted := by
  simp [shift, right, shifted, kill, unshifted, combined, center, sharedCubic, privateQuadratic,
    relaxedQuadratic, pairs, yi, zi]

end Centered

/-! ### The Laguerre inequality and coefficient limits -/

namespace TangentObstruction
open Polynomial Filter Topology

/-- Polynomial form of the Laguerre expression. -/
private noncomputable def laguerre (p : Polynomial ℝ) : Polynomial ℝ :=
  p.derivative ^ 2 - p * p.derivative.derivative

private lemma laguerre_mul (p q : Polynomial ℝ) :
    laguerre (p * q) = p ^ 2 * laguerre q + q ^ 2 * laguerre p := by
  simp only [laguerre, derivative_mul, derivative_add]
  ring

private lemma laguerre_nonneg_of_splits {p : Polynomial ℝ} (hp : p.Splits) (t : ℝ) :
    0 ≤ (laguerre p).eval t := by
  classical
  have he := hp.eq_prod_roots
  let roots := p.roots
  conv_rhs => rw [he]
  have aux (s : Multiset ℝ) : 0 ≤ (laguerre (s.map (fun x ↦ X - C x)).prod).eval t := by
    induction s using Multiset.induction_on with
    | empty => simp [laguerre]
    | cons x s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, laguerre_mul, eval_add, eval_mul, eval_pow]
      have hx : laguerre (X - C x) = 1 := by simp [laguerre]
      rw [hx, eval_one, mul_one]
      exact add_nonneg (mul_nonneg (sq_nonneg _) ih) (sq_nonneg _)
  simp only [laguerre_mul, eval_add, eval_mul, eval_pow]
  have hC (c : ℝ) : laguerre (C c) = 0 := by simp [laguerre]
  rw [hC, eval_zero, mul_zero, add_zero]
  exact mul_nonneg (sq_nonneg _) (aux roots)

private lemma laguerre_nonneg_of_realRooted {p : Polynomial ℝ}
    (hp : (p.map Complex.ofRealHom).IsRealRooted) (t : ℝ) :
    0 ≤ (laguerre p).eval t := by
  apply laguerre_nonneg_of_splits _ t
  apply (IsAlgClosed.splits (p.map Complex.ofRealHom)).of_splits_map Complex.ofRealHom
  intro z hz
  refine ⟨z.re, ?_⟩
  apply Complex.ext <;> simp [hp z hz]

/-- Specialize the outer polynomial variable, leaving the inner one free. -/
private noncomputable def specialize (p : Polynomial (Polynomial ℝ)) (a : ℝ) : Polynomial ℝ :=
  p.eval (C a)

private lemma continuous_jet (p : Polynomial (Polynomial ℝ)) (k : ℕ) (t : ℝ) :
    Continuous (fun a : ℝ ↦ ((derivative^[k]) (specialize p a)).eval t) := by
  have hAdd (r q : Polynomial ℝ) : (derivative^[k]) (r + q) =
      (derivative^[k]) r + (derivative^[k]) q := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, derivative_add]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [specialize, eval_add, hAdd] using hp.fun_add hq
  | monomial n p =>
    simp only [specialize, eval_monomial]
    simp_rw [mul_comm p, ← map_pow C, ← smul_eq_C_mul, iterate_derivative_smul, eval_smul,
      smul_eq_mul]
    exact (continuous_id.pow n).mul continuous_const

private lemma continuous_laguerre_specialize (p : Polynomial (Polynomial ℝ)) (t : ℝ) :
    Continuous (fun a : ℝ ↦ (laguerre (specialize p a)).eval t) := by
  have h0 := continuous_jet p 0 t
  have h1 := continuous_jet p 1 t
  have h2 := continuous_jet p 2 t
  simpa only [laguerre, eval_sub, eval_mul, eval_pow, Function.iterate_zero, Function.iterate_succ,
    Function.comp_apply, id_eq] using
      (h1.fun_pow 2).fun_sub (h0.fun_mul h2)

private lemma laguerre_specialize_zero (p : Polynomial (Polynomial ℝ))
    (hp : ∀ a : ℝ, a ≠ 0 → ∀ t, 0 ≤ (laguerre (specialize p a)).eval t) (t : ℝ) :
    0 ≤ (laguerre (specialize p 0)).eval t := by
  have hseq : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  apply isClosed_Ici.mem_of_tendsto ((continuous_laguerre_specialize p t).tendsto 0 |>.comp hseq)
  exact
    (Eventually.of_forall fun n ↦ hp _ (by positivity) t)

private lemma derivative_laguerre (p : Polynomial ℝ) :
    (laguerre p).derivative = p.derivative * p.derivative.derivative -
      p * p.derivative.derivative.derivative := by
  simp only [laguerre, derivative_sub, derivative_sq, derivative_mul, map_ofNat]
  ring

/-- A nonnegative real polynomial has zero derivative at any of its real zeros. -/
private lemma derivative_eval_eq_zero_of_nonneg {p : Polynomial ℝ} (hp : ∀ x, 0 ≤ p.eval x)
    {t : ℝ} (ht : p.eval t = 0) : p.derivative.eval t = 0 := by
  have hmin : IsLocalMin (fun x ↦ p.eval x) t :=
    Filter.Eventually.of_forall fun x ↦ by
      change p.eval t ≤ p.eval x
      rw [ht]
      exact hp x
  exact hmin.hasDerivAt_eq_zero (p.hasDerivAt t)

/-- The cubic plus a constant cannot satisfy the real-root Laguerre inequality unless the
constant is zero. This detects a possible degree-two mixed term before the isotropic zoom. -/
private lemma constant_eq_zero_of_cubic_laguerre (c : ℝ)
    (h : ∀ t, 0 ≤ (laguerre (C 18 * X ^ 3 + C c)).eval t) : c = 0 := by
  have hval : (laguerre (C 18 * X ^ 3 + C c)).eval 0 = 0 := by
    norm_num [laguerre, derivative_add, derivative_mul, derivative_X_pow, derivative_C_mul]
  have hz := derivative_eval_eq_zero_of_nonneg h hval
  rw [derivative_laguerre] at hz
  norm_num [derivative_add, derivative_mul, derivative_X_pow, derivative_C_mul] at hz
  linarith

end TangentObstruction

/-! ### The cubic obstruction from double roots -/

namespace CubicProbe
open Polynomial

private def pairs {R : Type*} [CommSemiring R] (a b c : R) : R := a * b + a * c + b * c

private def sharedCubic {R : Type*} [CommSemiring R] (x : Fin 6 → R) : R :=
  pairs (x 0) (x 1) (x 2) * (x 3 + x 4 + x 5) +
    (x 0 + x 1 + x 2) * pairs (x 3) (x 4) (x 5)

private def privateQuadratic {R : Type*} [CommSemiring R] (x : Fin 6 → R) : R :=
  pairs (x 0) (x 1) (x 2) + pairs (x 3) (x 4) (x 5) +
    x 0 * (x 4 + x 5) + x 1 * (x 3 + x 5) + x 2 * (x 3 + x 4)

private def relaxedQuadratic {R : Type*} [CommSemiring R] (x : Fin 6 → R) : R :=
  privateQuadratic x + x 2 * x 5

private noncomputable def line (x : Fin 6 → ℝ) (i : Fin 6) : Polynomial ℝ := C (x i) + X

private noncomputable def linear (c : Fin 6 → ℝ) (x : Fin 6 → Polynomial ℝ) : Polynomial ℝ :=
  C (c 0) * x 0 + C (c 1) * x 1 + C (c 2) * x 2 +
    C (c 3) * x 3 + C (c 4) * x 4 + C (c 5) * x 5

/-- The arbitrary cubic part left after setting its two private restrictions. -/
private noncomputable def sectionPolynomial (c : Fin 6 → ℝ) (cy cz : ℝ)
    (x : Fin 6 → ℝ) (y z : ℝ) : Polynomial ℝ :=
  let v := line x
  sharedCubic v + C y * privateQuadratic v + C z * relaxedQuadratic v +
    C (y * z) * (linear c v + C (cy * y + cz * z))

private noncomputable def laguerre (p : Polynomial ℝ) : ℝ → ℝ :=
  fun t ↦ p.derivative.eval t ^ 2 - p.eval t * p.derivative.derivative.eval t

private lemma stationary_at_zero {p q r : Polynomial ℝ}
    (h : ∀ s : ℝ, 0 ≤ laguerre (p + C s * q + C (s ^ 2) * r) 0)
    (hp : p.eval 0 = 0) (hp' : p.derivative.eval 0 = 0)
    (hp'' : p.derivative.derivative.eval 0 ≠ 0) : q.eval 0 = 0 := by
  let a (f : Polynomial ℝ → ℝ) : Polynomial ℝ := C (f p) + C (f q) * X + C (f r) * X ^ 2
  let a₀ := a (fun f ↦ f.eval 0)
  let a₁ := a (fun f ↦ f.derivative.eval 0)
  let a₂ := a (fun f ↦ f.derivative.derivative.eval 0)
  let d := a₁ ^ 2 - a₀ * a₂
  have hn (s : ℝ) : 0 ≤ d.eval s := by
    have hh := h s
    simp only [d, a₀, a₁, a₂, a, laguerre, derivative_add, derivative_C_mul,
      eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hh ⊢
    convert hh using 1; ring
  have hz : d.eval 0 = 0 := by simp [d, a₀, a₁, a₂, a, hp, hp']
  have hm : IsLocalMin (fun s ↦ d.eval s) 0 :=
    Filter.Eventually.of_forall fun s ↦ by
      change d.eval 0 ≤ d.eval s
      rw [hz]
      exact hn s
  have ht := hm.hasDerivAt_eq_zero (d.hasDerivAt 0)
  simp [d, a₀, a₁, a₂, a, derivative_sub, derivative_sq, derivative_add,
    derivative_mul, hp, hp'] at ht
  exact ht.resolve_right hp''

private lemma forceLeft (c : Fin 6 → ℝ) (cy cz : ℝ)
    (h : ∀ x y z t, 0 ≤ laguerre (sectionPolynomial c cy cz x y z) t)
    (x : Fin 6 → ℝ) (y : ℝ)
    (h₀ : (sectionPolynomial c cy cz x y 0).eval 0 = 0)
    (h₁ : (sectionPolynomial c cy cz x y 0).derivative.eval 0 = 0)
    (h₂ : (sectionPolynomial c cy cz x y 0).derivative.derivative.eval 0 ≠ 0) :
    (relaxedQuadratic (line x) + C y * (linear c (line x) + C (cy * y))).eval 0 = 0 := by
  apply stationary_at_zero (p := sectionPolynomial c cy cz x y 0) (r := C (y * cz))
      _ h₀ h₁ h₂
  intro s
  convert h x y s 0 using 2
  simp only [sectionPolynomial, mul_zero, map_zero, zero_mul, add_zero, map_add, map_mul, map_pow]
  ring

private lemma forceRight (c : Fin 6 → ℝ) (cy cz : ℝ)
    (h : ∀ x y z t, 0 ≤ laguerre (sectionPolynomial c cy cz x y z) t)
    (x : Fin 6 → ℝ) (z : ℝ)
    (h₀ : (sectionPolynomial c cy cz x 0 z).eval 0 = 0)
    (h₁ : (sectionPolynomial c cy cz x 0 z).derivative.eval 0 = 0)
    (h₂ : (sectionPolynomial c cy cz x 0 z).derivative.derivative.eval 0 ≠ 0) :
    (privateQuadratic (line x) + C z * (linear c (line x) + C (cz * z))).eval 0 = 0 := by
  apply stationary_at_zero (p := sectionPolynomial c cy cz x 0 z) (r := C (z * cy))
      _ h₀ h₁ h₂
  intro s
  convert h x s z 0 using 2
  simp only [sectionPolynomial, zero_mul, map_zero, add_zero, map_add, map_mul, map_pow]
  ring

private lemma left_missingEdge (c : Fin 6 → ℝ) (cy cz : ℝ)
    (h : ∀ x y z t, 0 ≤ laguerre (sectionPolynomial c cy cz x y z) t)
    (i : Fin 3) (r s y : ℝ) (hzero : r * s + r * y + s * y = 0)
    (hsecond : 9 * (r + s) + 12 * y ≠ 0) :
    (if i = 2 then r * s else 0) +
      y * (c (i.castAdd 3) * r + c (i.natAdd 3) * s + cy * y) = 0 := by
  let x : Fin 6 → ℝ := fun j ↦ if j = i.castAdd 3 then r else if j = i.natAdd 3 then s else 0
  have h0 : (sectionPolynomial c cy cz x y 0).eval 0 = 0 := by
    fin_cases i <;> norm_num [sectionPolynomial, line, x, sharedCubic, pairs, privateQuadratic]
  have h1 : (sectionPolynomial c cy cz x y 0).derivative.eval 0 = 0 := by
    fin_cases i <;> norm_num [sectionPolynomial, line, x, sharedCubic, pairs,
      privateQuadratic, relaxedQuadratic, derivative_add, derivative_mul, derivative_C_mul] <;>
      linear_combination 4 * hzero
  have h2 : (sectionPolynomial c cy cz x y 0).derivative.derivative.eval 0 ≠ 0 := by
    fin_cases i <;> norm_num [sectionPolynomial, line, x, sharedCubic, pairs,
      privateQuadratic, relaxedQuadratic, derivative_add, derivative_mul, derivative_C_mul] <;>
      intro he <;> apply hsecond <;> linear_combination he / 2
  have hs := forceLeft c cy cz h x y h0 h1 h2
  fin_cases i <;> simpa [x, line, relaxedQuadratic, privateQuadratic, pairs, linear] using hs

/-- The only coefficients compatible with all the forced double roots give a strict violation of
Laguerre at `(x₃,y,z)=(-1,-1,-1)` and `t=1/5`. -/
private theorem sections_not_all_laguerre (c : Fin 6 → ℝ) (cy cz : ℝ) :
    ¬ (∀ x y z t, 0 ≤ laguerre (sectionPolynomial c cy cz x y z) t) := by
  intro h
  -- At a double root, nonnegativity of the Laguerre expression forces its derivative
  -- with respect to the missing private coordinate to vanish.
  have hy := forceLeft c cy cz h (fun _ ↦ 0) 1
    (by norm_num [sectionPolynomial, line, sharedCubic, privateQuadratic, pairs])
    (by norm_num [sectionPolynomial, line, sharedCubic, privateQuadratic, pairs,
      derivative_add, derivative_mul, derivative_C_mul])
    (by norm_num [sectionPolynomial, line, sharedCubic, privateQuadratic, pairs,
      derivative_add, derivative_mul, derivative_C_mul])
  have hz := forceRight c cy cz h (fun _ ↦ 0) 1
    (by norm_num [sectionPolynomial, line, sharedCubic, relaxedQuadratic, privateQuadratic, pairs])
    (by norm_num [sectionPolynomial, line, sharedCubic, relaxedQuadratic, privateQuadratic,
      pairs, derivative_add, derivative_mul, derivative_C_mul])
    (by norm_num [sectionPolynomial, line, sharedCubic, relaxedQuadratic, privateQuadratic,
      pairs, derivative_add, derivative_mul, derivative_C_mul])
  have hcy : cy = 0 := by simpa [line, relaxedQuadratic, privateQuadratic, pairs, linear] using hy
  have hcz : cz = 0 := by simpa [line, privateQuadratic, pairs, linear] using hz
  have hEdges (i : Fin 3) : c (i.castAdd 3) = (if i = 2 then 1 else 0) ∧
      c (i.natAdd 3) = (if i = 2 then 1 else 0) := by
    have hA := left_missingEdge c cy cz h i 2 2 (-1) (by norm_num) (by norm_num)
    have hB := left_missingEdge c cy cz h i 3 6 (-2) (by norm_num) (by norm_num)
    fin_cases i <;> norm_num [hcy] at hA hB ⊢ <;> constructor <;> linarith
  have hc0 : c 0 = 0 := (hEdges 0).1
  have hc1 : c 1 = 0 := (hEdges 1).1
  have hc2 : c 2 = 1 := (hEdges 2).1
  have hc3 : c 3 = 0 := (hEdges 0).2
  have hc4 : c 4 = 0 := (hEdges 1).2
  have hc5 : c 5 = 1 := (hEdges 2).2
  have hb := h (fun i : Fin 6 ↦ if i = 2 then -1 else 0) (-1) (-1) (1/5)
  rw [show sectionPolynomial c cy cz (fun i : Fin 6 ↦ if i = 2 then -1 else 0) (-1) (-1) =
      18 * X ^ 3 - 34 * X ^ 2 + 11 * X - 1 by
    norm_num [sectionPolynomial, line, sharedCubic, privateQuadratic, relaxedQuadratic, pairs,
      linear, hcy, hcz, hc0, hc1, hc2, hc3, hc4, hc5]; ring] at hb
  norm_num [laguerre, derivative_add, derivative_sub, derivative_mul, derivative_X_pow,
    derivative_C_mul] at hb

end CubicProbe

/-! ### From arbitrary-degree radial sections to a cubic -/

namespace RadialZoom

open MvPolynomial Filter Topology
open scoped BigOperators

private abbrev U := Polynomial ℝ
private abbrev V := Polynomial U

private noncomputable def outerEval (a : ℝ) : V →+* U :=
  Polynomial.evalRingHom (Polynomial.C a)

private lemma outerEval_zero_eq (p : V) : outerEval 0 p = p.eval 0 := by
  simp [outerEval]

private noncomputable def shift {σ : Type*} (e : σ → ℝ) : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ :=
  aeval (fun i ↦ X i + C (e i))

private noncomputable def zoomCore {σ : Type*} (e b : σ → ℝ) (i : σ) : V :=
  Polynomial.C (Polynomial.C (b i) - Polynomial.C (e i) * Polynomial.X) -
    Polynomial.X * Polynomial.C (Polynomial.C (b i) * Polynomial.X)

private noncomputable def zoom {σ : Type*} (e b : σ → ℝ) : MvPolynomial σ ℝ →+* V :=
  eval₂Hom (Polynomial.C.comp Polynomial.C) (fun i ↦ Polynomial.X * zoomCore e b i)

private lemma zoom_X {σ : Type*} (e b : σ → ℝ) (i : σ) :
    zoom e b (X i) = Polynomial.X * zoomCore e b i := by simp [zoom]

private lemma outerEval_zoomCore {σ : Type*} (e b : σ → ℝ) (a : ℝ) (i : σ) :
    outerEval a (zoomCore e b i) = Polynomial.C (b i) - Polynomial.C (e i) * Polynomial.X -
      Polynomial.C a * (Polynomial.C (b i) * Polynomial.X) := by simp [zoomCore, outerEval]

private lemma zoom_realRooted {σ : Type*} (p : MvPolynomial σ ℝ)
    (hp : ∀ (w : σ → ℝ) (z : ℂ),
      p.eval₂ Complex.ofRealHom (fun i ↦ z * (w i : ℂ)) = 0 → z.im = 0)
    (e b : σ → ℝ) {a : ℝ} (ha : a ≠ 0) :
    ((outerEval a (zoom e b (shift e p))).map Complex.ofRealHom).IsRealRooted := by
  intro z hz
  have he : (outerEval a (zoom e b (shift e p))).eval₂ Complex.ofRealHom z = 0 := by
    rw [← Polynomial.eval_map]
    exact Polynomial.isRoot_of_mem_roots hz
  let ev : U →+* ℂ := Polynomial.eval₂RingHom Complex.ofRealHom z
  have hc : ev (outerEval a (zoom e b (shift e p))) =
      p.eval₂ Complex.ofRealHom (fun i ↦ (1 - (a : ℂ) * z) * (↑(e i + a * b i))) := by
    change (((ev.comp (outerEval a)).comp (zoom e b)).comp (shift e).toRingHom) p = _
    rw [show (shift e).toRingHom = eval₂Hom C (fun i ↦ X i + C (e i)) by
      exact RingHom.ext fun _ ↦ rfl, comp_eval₂Hom]
    have hC : (((ev.comp (outerEval a)).comp (zoom e b)).comp C) = Complex.ofRealHom := by
      apply RingHom.ext
      intro r
      simp [ev, outerEval, zoom]
    rw [hC]
    rw [coe_eval₂Hom]
    congr 1
    funext i
    simp only [RingHom.comp_apply, map_add, zoom_X, map_mul, outerEval_zoomCore]
    simp [ev, outerEval, zoom]
    ring
  change ev _ = 0 at he
  rw [hc] at he
  have him := hp (fun i ↦ e i + a * b i) (1 - (a : ℂ) * z) he
  simpa [Complex.sub_im, Complex.mul_im, ha] using him

private lemma zoom_coeff_zero {σ : Type*} (e b : σ → ℝ) (p : MvPolynomial σ ℝ) :
    (zoom e b p).coeff 0 = Polynomial.C p.constantCoeff := by
  rw [Polynomial.coeff_zero_eq_eval_zero, ← outerEval_zero_eq]
  change ((outerEval 0).comp (zoom e b)) p = _
  unfold zoom
  rw [comp_eval₂Hom]
  have h1 : (fun i ↦ outerEval 0 (Polynomial.X * zoomCore e b i)) = (fun _ ↦ (0 : U)) := by
    funext i; simp [outerEval]
  rw [h1]
  simp [outerEval]

set_option maxHeartbeats 1200000 in
-- The coefficient calculation elaborates through two nested univariate polynomial rings.
private lemma zoom_coeff_one {σ : Type*} [Fintype σ]
    (e b : σ → ℝ) (p : MvPolynomial σ ℝ) :
    (zoom e b p).coeff 1 = ∑ i : σ, Polynomial.C (p.coeff (Finsupp.single i 1)) *
      (Polynomial.C (b i) - Polynomial.C (e i) * Polynomial.X) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp [zoom, coeff_C, Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)]
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, hp, hq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul]
  | mul_X p j _ =>
    rw [map_mul, zoom_X, mul_left_comm]
    change (Polynomial.X * ((zoom e b) p * zoomCore e b j)).coeff (0 + 1) = _
    rw [Polynomial.coeff_X_mul]
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
      ← Polynomial.coeff_zero_eq_eval_zero, zoom_coeff_zero]
    have hc : (zoomCore e b j).eval 0 = Polynomial.C (b j) - Polynomial.C (e j) * Polynomial.X := by
      simp [zoomCore]
    rw [hc]
    symm
    rw [Finset.sum_eq_single j]
    · simp [coeff_mul_X', constantCoeff_eq]
    · intro i _ h
      simp [coeff_mul_X', Ne.symm h]
    · simp

private lemma outerEval_zoom_ne_zero_factor {p q : V} {n : ℕ} (h : p = Polynomial.X ^ n * q)
    {a : ℝ} (ha : a ≠ 0) (hp : ((outerEval a p).map Complex.ofRealHom).IsRealRooted) :
    ((outerEval a q).map Complex.ofRealHom).IsRealRooted := by
  intro z hz
  have hz' := Polynomial.isRoot_of_mem_roots hz
  change (Polynomial.eval z) _ = 0 at hz'
  have hr (h0 : (outerEval a p).map Complex.ofRealHom ≠ 0) : z.im = 0 := by
    apply hp z ((Polynomial.mem_roots h0).mpr ?_)
    change (Polynomial.map Complex.ofRealHom (outerEval a p)).eval z = 0
    rw [h, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hz', mul_zero]
  apply hr
  rw [h, map_mul, Polynomial.map_mul, map_pow, Polynomial.map_pow,
    show outerEval a Polynomial.X = Polynomial.C a by simp [outerEval]]
  exact mul_ne_zero (pow_ne_zero _ (by simpa using ha)) (Polynomial.ne_zero_of_mem_roots hz)

private lemma exists_outerQuotient {p : V} {n : ℕ} (h : ∀ k < n, p.coeff k = 0) :
    ∃ q : V, p = Polynomial.X ^ n * q ∧ ∀ k, q.coeff k = p.coeff (k + n) := by
  obtain ⟨q, hq⟩ := Polynomial.X_pow_dvd_iff.mpr h
  refine ⟨q, hq, fun k ↦ ?_⟩
  rw [hq, mul_comm, Polynomial.coeff_mul_X_pow]

private noncomputable def liftC : ℝ →+* V := Polynomial.C.comp Polynomial.C

private noncomputable def raySub {σ : Type*} (e : σ → ℝ) (w : σ → U) (n : ℕ) :
    MvPolynomial σ ℝ →+* V :=
  eval₂Hom liftC (fun i ↦ (1 - Polynomial.X ^ n * Polynomial.C Polynomial.X) *
    Polynomial.map Polynomial.C (w i) - liftC (e i))

private lemma raySub_realRooted {σ : Type*} (p : MvPolynomial σ ℝ)
    (hp : ∀ (w : σ → ℝ) (z : ℂ),
      p.eval₂ Complex.ofRealHom (fun i ↦ z * (w i : ℂ)) = 0 → z.im = 0)
    (e : σ → ℝ) (w : σ → U) (n : ℕ) {a : ℝ} (ha : a ≠ 0) :
    ((outerEval a (raySub e w n (shift e p))).map Complex.ofRealHom).IsRealRooted := by
  intro z hz
  have he : (outerEval a (raySub e w n (shift e p))).eval₂ Complex.ofRealHom z = 0 := by
    rw [← Polynomial.eval_map]
    exact Polynomial.isRoot_of_mem_roots hz
  let ev : U →+* ℂ := Polynomial.eval₂RingHom Complex.ofRealHom z
  have hc : ev (outerEval a (raySub e w n (shift e p))) =
      p.eval₂ Complex.ofRealHom (fun i ↦ (1 - (a : ℂ) ^ n * z) * (((w i).eval a : ℝ) : ℂ)) := by
    change (((ev.comp (outerEval a)).comp (raySub e w n)).comp (shift e).toRingHom) p = _
    rw [show (shift e).toRingHom = eval₂Hom C (fun i ↦ X i + C (e i)) by
      exact RingHom.ext fun _ ↦ rfl, comp_eval₂Hom]
    have hC : (((ev.comp (outerEval a)).comp (raySub e w n)).comp C) = Complex.ofRealHom := by
      apply RingHom.ext
      intro r
      simp [ev, outerEval, raySub, liftC]
    rw [hC]
    rw [coe_eval₂Hom]
    congr 1
    funext i
    simp only [RingHom.comp_apply, map_add, map_sub, map_mul, map_pow, map_one, raySub,
      eval₂Hom_C, eval₂Hom_X', liftC, outerEval, Polynomial.coe_evalRingHom, Polynomial.eval_map,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval₂_at_apply, Polynomial.eval₂_X,
      ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Complex.ofRealHom_eq_coe]
    ring
  change ev _ = 0 at he
  rw [hc] at he
  have him := hp (fun i ↦ (w i).eval a) (1 - (a : ℂ) ^ n * z) he
  simp only [Complex.sub_im, Complex.one_im, ← Complex.ofReal_pow, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_sub, neg_eq_zero] at him
  exact (mul_eq_zero.mp him).resolve_left (pow_ne_zero _ ha)

end RadialZoom

namespace TangentGlue

open MvPolynomial
open RadialZoom TangentObstruction

private abbrev S := Fin 6 ⊕ (Fin 1 ⊕ Fin 1)
private def yi : S := .inr (.inl 0)
private def zi : S := .inr (.inr 0)
private def center : S → ℝ := Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)

private noncomputable def base : MvPolynomial S ℝ :=
  Centered.combined (fun i ↦ X (.inl i)) (X yi) (X zi)

private noncomputable def axis : S → Polynomial ℝ :=
  Sum.elim (fun _ ↦ -1) (fun _ ↦ Polynomial.X ^ 3)

private noncomputable def axisScale : V := 1 - Polynomial.X ^ 2 * Polynomial.C Polynomial.X

private lemma axis_shared (i : Fin 6) :
    raySub center axis 2 (X (.inl i)) = Polynomial.X ^ 2 * Polynomial.C Polynomial.X := by
  simp [raySub, center, axis, liftC]
  ring

private lemma axis_left : raySub center axis 2 (X yi) = Polynomial.X ^ 3 * axisScale := by
  simp [raySub, axis, center, yi, axisScale, liftC]
  ring

private lemma axis_right : raySub center axis 2 (X zi) = Polynomial.X ^ 3 * axisScale := by
  simp [raySub, axis, center, zi, axisScale, liftC]
  ring

private lemma axis_eval_zero (k : MvPolynomial S ℝ) :
    outerEval 0 (raySub center axis 2 k) = Polynomial.C k.constantCoeff := by
  change ((outerEval 0).comp (raySub center axis 2)) k = _
  have hpoly : (outerEval 0).comp (raySub center axis 2) = Polynomial.C.comp constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [outerEval, raySub, liftC]
    · intro i
      cases i with
      | inl i => simp [axis_shared, outerEval]
      | inr i =>
        rcases i with i | i
        · rw [Subsingleton.elim i 0]
          change outerEval 0 (raySub center axis 2 (X yi)) = Polynomial.C (constantCoeff (X yi))
          rw [axis_left]
          simp [outerEval]
        · rw [Subsingleton.elim i 0]
          change outerEval 0 (raySub center axis 2 (X zi)) = Polynomial.C (constantCoeff (X zi))
          rw [axis_right]
          simp [outerEval]
  rw [hpoly]
  rfl

private lemma axis_step (r k : MvPolynomial S ℝ)
    (hr : ∀ (w : S → ℝ) (z : ℂ),
      r.eval₂ Complex.ofRealHom (fun i ↦ z * (w i : ℂ)) = 0 → z.im = 0)
    (hk : shift center r = base + X yi * X zi * k) : k.constantCoeff = 0 := by
  let q : V := Polynomial.C (Polynomial.C 18 * Polynomial.X ^ 3) +
    Polynomial.X * axisScale * Polynomial.C (Polynomial.C 25 * Polynomial.X ^ 2) +
    axisScale ^ 2 * raySub center axis 2 k
  have hq : raySub center axis 2 (shift center r) = Polynomial.X ^ 6 * q := by
    rw [hk]
    simp only [base, Centered.combined, Centered.sharedCubic, Centered.privateQuadratic,
      Centered.relaxedQuadratic, Centered.pairs, map_add, map_mul, axis_shared, axis_left,
      axis_right, q]
    simp only [map_pow, map_ofNat]
    ring
  have hh (a : ℝ) (ha : a ≠ 0) (t : ℝ) : 0 ≤ (laguerre (specialize q a)).eval t :=
    laguerre_nonneg_of_realRooted (outerEval_zoom_ne_zero_factor hq ha
      (raySub_realRooted r hr center axis 2 ha)) t
  apply constant_eq_zero_of_cubic_laguerre
  intro t
  have hlim := laguerre_specialize_zero q hh t
  change 0 ≤ (laguerre (outerEval 0 q)).eval t at hlim
  have h0 : outerEval 0 q = Polynomial.C 18 * Polynomial.X ^ 3 + Polynomial.C k.constantCoeff := by
    simp only [q, map_add, map_mul, map_pow, axis_eval_zero]
    simp [outerEval, axisScale]
  rwa [h0] at hlim

private noncomputable def bulkCore (b : S → ℝ) : V :=
  Centered.combined (fun i ↦ zoomCore center b (.inl i))
    (zoomCore center b yi) (zoomCore center b zi)

private lemma radial_centered_zoom (r k : MvPolynomial S ℝ)
    (hr : ∀ (w : S → ℝ) (z : ℂ),
      r.eval₂ Complex.ofRealHom (fun i ↦ z * (w i : ℂ)) = 0 → z.im = 0)
    (hk : shift center r = base + X yi * X zi * k) (hk0 : k.constantCoeff = 0)
    (b : S → ℝ) :
    ∀ t, 0 ≤ (laguerre (CubicProbe.sectionPolynomial
      (fun i ↦ k.coeff (Finsupp.single (.inl i) 1))
      (k.coeff (Finsupp.single yi 1)) (k.coeff (Finsupp.single zi 1))
      (fun i ↦ b (.inl i)) (b yi) (b zi))).eval t := by
  classical
  obtain ⟨l, hl, hlc⟩ := exists_outerQuotient (p := zoom center b k) (n := 1) (fun n hn ↦ by
    have hn0 : n = 0 := by omega
    subst n
    rw [zoom_coeff_zero, hk0, map_zero])
  let q := bulkCore b + zoomCore center b yi * zoomCore center b zi * l
  have hq : zoom center b (shift center r) = Polynomial.X ^ 3 * q := by
    rw [hk]
    simp only [base, Centered.combined, Centered.sharedCubic, Centered.privateQuadratic,
      Centered.relaxedQuadratic, Centered.pairs, map_add, map_mul, zoom_X, hl, pow_one, q, bulkCore]
    ring
  have hh (a : ℝ) (ha : a ≠ 0) (t : ℝ) : 0 ≤ (laguerre (specialize q a)).eval t :=
    laguerre_nonneg_of_realRooted (outerEval_zoom_ne_zero_factor hq ha
      (zoom_realRooted r hr center b ha)) t
  intro t
  have hlim := laguerre_specialize_zero q hh t
  change 0 ≤ (laguerre (outerEval 0 q)).eval t at hlim
  have hcoeff : outerEval 0 l = ∑ i : S, Polynomial.C (k.coeff (Finsupp.single i 1)) *
      (Polynomial.C (b i) - Polynomial.C (center i) * Polynomial.X) := by
    rw [outerEval_zero_eq, ← Polynomial.coeff_zero_eq_eval_zero, hlc, zero_add, zoom_coeff_one]
  have hsub : outerEval 0 q = CubicProbe.sectionPolynomial
      (fun i ↦ k.coeff (Finsupp.single (.inl i) 1))
      (k.coeff (Finsupp.single yi 1)) (k.coeff (Finsupp.single zi 1))
      (fun i ↦ b (.inl i)) (b yi) (b zi) := by
    simp only [q, bulkCore, Centered.combined, Centered.sharedCubic, Centered.privateQuadratic,
      Centered.relaxedQuadratic, Centered.pairs, map_add, map_mul, outerEval_zoomCore, hcoeff]
    simp only [center, yi, zi, CubicProbe.sectionPolynomial, CubicProbe.line, CubicProbe.linear,
      CubicProbe.sharedCubic, CubicProbe.privateQuadratic, CubicProbe.relaxedQuadratic,
      CubicProbe.pairs, Fintype.sum_sum_type, Fin.sum_univ_succ, Fintype.sum_unique,
      Sum.elim_inl, Sum.elim_inr, map_zero, map_neg, map_one, map_mul, zero_mul, sub_zero,
      neg_one_mul, sub_neg_eq_add]
    norm_num [Fin.succ]
    ring_nf
    exact Or.inl True.intro
  rwa [hsub] at hlim

private lemma exact_no_amalgam (r : MvPolynomial S ℝ)
    (hr : ∀ (w : S → ℝ) (z : ℂ),
      r.eval₂ Complex.ofRealHom (fun i ↦ z * (w i : ℂ)) = 0 → z.im = 0)
    (hp : Centered.dropZ r = Centered.shifted false)
    (hq : Centered.dropY r = Centered.shifted true) :
    False := by
  have hyp := (Centered.shift_kill_eval r).1
  have hyq := (Centered.shift_kill_eval r).2
  rw [hp, Centered.shift_left_witness] at hyp
  rw [hq, Centered.shift_right_witness] at hyq
  have hkillY : CommonDifference.kill yi (shift center r - base) = 0 := by
    rw [map_sub]
    change Centered.kill Centered.yi (Centered.shift Centered.center r) -
      Centered.kill Centered.yi Centered.unshifted = 0
    rw [hyq, sub_self]
  have hkillZ : CommonDifference.kill zi (shift center r - base) = 0 := by
    rw [map_sub]
    change Centered.kill Centered.zi (Centered.shift Centered.center r) -
      Centered.kill Centered.zi Centered.unshifted = 0
    rw [hyp, sub_self]
  obtain ⟨k, hk⟩ := CommonDifference.exists_mixed_factor (y := yi) (z := zi)
    (by decide) hkillY hkillZ
  have he : shift center r = base + X yi * X zi * k := by
    linear_combination hk
  have hk0 := axis_step r k hr he
  apply CubicProbe.sections_not_all_laguerre
    (fun i ↦ k.coeff (Finsupp.single (.inl i) 1))
    (k.coeff (Finsupp.single yi 1)) (k.coeff (Finsupp.single zi 1))
  intro x y z t
  let b : S → ℝ := Sum.elim x (Sum.elim (fun _ ↦ y) (fun _ ↦ z))
  have h := radial_centered_zoom r k hr he hk0 b t
  simpa only [b, yi, zi, Sum.elim_inl, Sum.elim_inr, laguerre, CubicProbe.laguerre,
    Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_sub] using h

end TangentGlue

end MathlibExt.Algebra.RealZeroAmalgamation

namespace MathlibExt.Algebra.RealZeroAmalgamation

open MvPolynomial

/-- No real-zero polynomial `r`, of any degree, satisfies both `r(x, y, 0) = example61P(x, y)`
and `r(x, 0, z) = example61Q(x, z)`. Here `x` is the shared block of six variables. -/
public theorem example61_no_realZeroAmalgam :
    ¬ ∃ r : MvPolynomial (Fin 6 ⊕ (Fin 1 ⊕ Fin 1)) ℝ, IsRealZero r ∧
      zeroThirdBlock 6 1 1 r = example61P ∧ zeroSecondBlock 6 1 1 r = example61Q := by
  rintro ⟨r, hr, hp, hq⟩
  apply TangentGlue.exact_no_amalgam r _ _ _
  · intro w t h
    exact hr w t (by simpa only [eval₂_eq_eval_map] using h)
  · exact hp
  · exact hq

/-- Sawall–Schweighofer Example 6.1: two real-zero cubics with six shared and one private
variable apiece agree on the shared block but have no real-zero amalgam of any degree. -/
public theorem exists_cubic_realZero_no_amalgam :
    ∃ p q : MvPolynomial (Fin 6 ⊕ Fin 1) ℝ, IsRealZero p ∧ IsRealZero q ∧
      p.totalDegree = 3 ∧ q.totalDegree = 3 ∧ restrictShared 6 1 p = restrictShared 6 1 q ∧
      ¬ ∃ r : MvPolynomial (Fin 6 ⊕ (Fin 1 ⊕ Fin 1)) ℝ, IsRealZero r ∧
        zeroThirdBlock 6 1 1 r = p ∧ zeroSecondBlock 6 1 1 r = q :=
  ⟨example61P, example61Q, example61P_isRealZero, example61Q_isRealZero,
    example61P_totalDegree, example61Q_totalDegree, example61_restrictShared,
    example61_no_realZeroAmalgam⟩

/-- The degree-preserving real-zero amalgamation conjecture is false. -/
public theorem realZeroAmalgamationConjecture_refuted : ¬ realZeroAmalgamationConjecture := by
  intro h
  obtain ⟨p, q, hp, hq, hdp, hdq, hcompat, hno⟩ := exists_cubic_realZero_no_amalgam
  obtain ⟨r, hr, _, hrp, hrq⟩ := h 6 1 1 3 p q hp hq hdp.le hdq.le hcompat
  exact hno ⟨r, hr, hrp, hrq⟩

end MathlibExt.Algebra.RealZeroAmalgamation
