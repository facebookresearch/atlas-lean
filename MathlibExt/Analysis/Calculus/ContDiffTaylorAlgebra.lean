/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.Ideal

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The total-degree Taylor product in real Euclidean space

The degree-`m` term is the diagonal polynomial of the `m`th Fréchet derivative, divided by
`m!`. Ordered tuples of coordinate indices account for repeated and mixed terms without making
a choice of representatives of multiindices. The Taylor polynomial is multiplicative modulo
the `(k+1)`st power of the variable ideal when truncated through degree `k`.
-/

@[expose] public section

open scoped ContDiff
open MvPolynomial

noncomputable section

namespace ContDiffTaylor

variable {n : ℕ}

/-- For a continuous real `m`-linear form `L` on $\mathbb{R}^n$, `diagonalPolynomial L` is
$$
\sum_{u : \mathrm{Fin}(m)\to\mathrm{Fin}(n)}
  C\bigl(L((e_{u(j)})_{j\in\mathrm{Fin}(m)})\bigr)\prod_{j\in\mathrm{Fin}(m)} X_{u(j)}.
$$
The sum runs over all ordered words `u` of length `m` in the coordinate indices. Here $e_i$
is the $i$th unit coordinate vector, `C` embeds real constants, and $X_i$ is the $i$th variable. -/
def diagonalPolynomial {m : ℕ} (L : EuclideanSpace ℝ (Fin n) [×m]→L[ℝ] ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ u : Fin m → Fin n, C (L (fun j ↦ EuclideanSpace.single (u j) 1)) * ∏ j, X (u j)

/-- The diagonal of a continuous multilinear form with `m` arguments is homogeneous of
polynomial degree `m`. -/
theorem diagonalPolynomial_isHomogeneous {m : ℕ}
    (L : EuclideanSpace ℝ (Fin n) [×m]→L[ℝ] ℝ) : (diagonalPolynomial L).IsHomogeneous m := by
  apply MvPolynomial.IsHomogeneous.sum Finset.univ _ m
  intro u _
  have h := IsHomogeneous.prod Finset.univ
    (fun j ↦ (X (u j) : MvPolynomial (Fin n) ℝ)) (fun _ ↦ 1)
    (fun j _ ↦ isHomogeneous_X ℝ (u j))
  exact (by simpa using h.C_mul (L (fun j ↦ EuclideanSpace.single (u j) 1)))

/-- In real Euclidean coordinates the diagonal value of an `m`-linear form expands as the
sum over all ordered tuples of `m` unit coordinate vectors. -/
theorem diagonal_eq_sum {m : ℕ} (L : EuclideanSpace ℝ (Fin n) [×m]→L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    L (fun _ ↦ v) = ∑ u : Fin m → Fin n,
      L (fun j ↦ EuclideanSpace.single (u j) 1) * ∏ j, v (u j) := by
  have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr v).symm
  conv_lhs => rw [hv, L.map_sum (fun _ i ↦ v i • EuclideanSpace.single i (1 : ℝ))]
  apply Finset.sum_congr rfl
  intro u _
  rw [L.map_smul_univ, smul_eq_mul, mul_comm]

/-- Evaluating the diagonal polynomial of a real multilinear form at `v` gives the form
with `v` in every slot. -/
@[simp] theorem eval_diagonalPolynomial {m : ℕ}
    (L : EuclideanSpace ℝ (Fin n) [×m]→L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    eval (fun i ↦ v i) (diagonalPolynomial L) = L (fun _ ↦ v) := by
  rw [diagonal_eq_sum L v]
  simp [diagonalPolynomial]

/-- The normalized Taylor term `homogeneous m f x` is
$(m!)^{-1}\operatorname{diagonalPolynomial}(D^m f(x))$, where $D^m f(x)$ is the `m`th
iterated Fréchet derivative of `f` at `x` and $(m!)^{-1}$ acts by real scalar multiplication
on the polynomial in the increment variables. -/
def homogeneous (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : MvPolynomial (Fin n) ℝ :=
  (m.factorial : ℝ)⁻¹ • diagonalPolynomial (iteratedFDeriv ℝ m f x)

/-- The normalized `m`th Taylor term is homogeneous of total degree `m`. -/
theorem homogeneous_isHomogeneous (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (homogeneous m f x).IsHomogeneous m :=
  (homogeneousSubmodule (Fin n) ℝ m).smul_mem _ (diagonalPolynomial_isHomogeneous _)

/-- Evaluating the degree-`m` Taylor term at `v` gives the iterated derivative in the repeated
direction `v`, divided by `m!`. -/
@[simp] theorem eval_homogeneous (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    eval (fun i ↦ v i) (homogeneous m f x) =
      (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m f x (fun _ ↦ v) := by
  simp [homogeneous]

private theorem iteratedDeriv_along_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f : E → ℝ} (hf : ContDiff ℝ m f) (x v : E) :
    iteratedDeriv m (fun t : ℝ ↦ f (x + t • v)) 0 =
      iteratedFDeriv ℝ m f x (fun _ ↦ v) := by
  let g : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let shifted : E → ℝ := fun y ↦ f (x + y)
  have hshift : ContDiff ℝ m shifted := hf.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ m (shifted ∘ g) 0 (fun _ ↦ (1 : ℝ)) = _
  rw [g.iteratedFDeriv_comp_right hshift 0 (le_refl _)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [g, shifted, iteratedFDeriv_comp_add_left]

private theorem normalized_iteratedFDeriv_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {f g : E → ℝ} (hf : ContDiff ℝ m f)
    (hg : ContDiff ℝ m g) (x v : E) :
    (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m (f * g) x (fun _ ↦ v) =
      ∑ i ∈ Finset.range (m + 1),
        ((i.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ i f x (fun _ ↦ v)) *
          (((m - i).factorial : ℝ)⁻¹ * iteratedFDeriv ℝ (m - i) g x (fun _ ↦ v)) := by
  let F := fun t : ℝ ↦ f (x + t • v)
  let G := fun t : ℝ ↦ g (x + t • v)
  have hline : ContDiff ℝ (m : WithTop ℕ∞) (fun t : ℝ ↦ x + t • v) := by fun_prop
  have hF : ContDiffAt ℝ m F 0 := (hf.comp hline).contDiffAt
  have hG : ContDiffAt ℝ m G 0 := (hg.comp hline).contDiffAt
  have hfg : ContDiff ℝ m (f * g) := hf.mul hg
  rw [← iteratedDeriv_along_line hfg x v]
  change (m.factorial : ℝ)⁻¹ * iteratedDeriv m (F * G) 0 = _
  rw [iteratedDeriv_mul hF hG, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hmi : m - i ≤ m := Nat.sub_le ..
  rw [← iteratedDeriv_along_line (hf.of_le (by exact_mod_cast him)) x v,
    ← iteratedDeriv_along_line (hg.of_le (by exact_mod_cast hmi)) x v,
    Nat.cast_choose _ him]
  field_simp [Nat.factorial_ne_zero]
  rfl

/-- The degree-`m` Taylor term of the product of two real scalar functions of class `C^m`
is the degree-`m` Cauchy product of their homogeneous normalized Taylor terms. -/
theorem homogeneous_mul {m : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) (x : EuclideanSpace ℝ (Fin n)) :
    homogeneous m (f * g) x = ∑ i ∈ Finset.range (m + 1),
      homogeneous i f x * homogeneous (m - i) g x := by
  apply MvPolynomial.funext
  intro w
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
  change eval (fun j ↦ v j) _ = eval (fun j ↦ v j) _
  simpa only [map_sum, map_mul, eval_homogeneous] using normalized_iteratedFDeriv_mul hf hg x v

/-- The Taylor polynomial `polynomial k f x` in the increment variables is
$\sum_{m=0}^{k}\operatorname{homogeneous}(m,f,x)$, the sum of the normalized Taylor terms
of orders `0` through `k` at `x`. -/
def polynomial (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial (Fin n) ℝ := ∑ m ∈ Finset.range (k + 1), homogeneous m f x

/-- Evaluating the order-`k` Taylor polynomial at `v` sums the normalized iterated derivatives
in the repeated direction `v`, from order zero through `k`. -/
theorem eval_polynomial (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    eval (fun i ↦ v i) (polynomial k f x) = ∑ m ∈ Finset.range (k + 1),
      (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m f x (fun _ ↦ v) := by
  simp [polynomial]

/-- The Taylor polynomial of a constant real function is the constant polynomial, at all
finite orders and in every Euclidean dimension. -/
@[simp] theorem polynomial_const (k : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polynomial k (fun _ ↦ c) x = C c := by
  apply MvPolynomial.funext
  intro w
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
  change eval (fun i ↦ v i) _ = eval (fun i ↦ v i) _
  rw [eval_polynomial, eval_C, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    simp [iteratedFDeriv_const_of_ne hm c]
  · simp

private theorem sum_mul_sum_truncated {R : Type*} [NonAssocSemiring R] (k : ℕ) (a b : ℕ → R)
    (h : ∀ i j, k < i + j → a i * b j = 0) :
    (∑ i ∈ Finset.range (k + 1), a i) * (∑ j ∈ Finset.range (k + 1), b j) =
      ∑ m ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (m + 1), a i * b (m - i) := by
  classical
  let s := Finset.range (k + 1) ×ˢ Finset.range (k + 1)
  let low := s.filter fun p : ℕ × ℕ ↦ p.1 + p.2 ∈ Finset.range (k + 1)
  calc
    _ = ∑ p ∈ s, a p.1 * b p.2 := by rw [Finset.sum_product, Finset.sum_mul_sum]
    _ = ∑ p ∈ low, a p.1 * b p.2 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hlo
      exact h p.1 p.2 (by simpa [low, hp] using hlo)
    _ = ∑ m ∈ Finset.range (k + 1), ∑ p ∈ s with p.1 + p.2 = m, a p.1 * b p.2 :=
      (Finset.sum_fiberwise_eq_sum_filter s (Finset.range (k + 1))
        (fun p : ℕ × ℕ ↦ p.1 + p.2) (fun p ↦ a p.1 * b p.2)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m hm
      have he : s.filter (fun p ↦ p.1 + p.2 = m) = Finset.antidiagonal m := by
        ext p
        have hm' := Finset.mem_range.mp hm
        simp only [s, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_antidiagonal]
        omega
      rw [he, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- For real scalar functions of class `C^k`, taking their Taylor polynomials through total
degree `k` commutes with multiplication modulo the `(k+1)`st power of the ideal generated
by the polynomial variables. -/
theorem mk_polynomial_mul {k : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) (x : EuclideanSpace ℝ (Fin n)) :
    Ideal.Quotient.mk (idealOfVars (Fin n) ℝ ^ (k + 1)) (polynomial k (f * g) x) =
      Ideal.Quotient.mk (idealOfVars (Fin n) ℝ ^ (k + 1)) (polynomial k f x) *
        Ideal.Quotient.mk (idealOfVars (Fin n) ℝ ^ (k + 1)) (polynomial k g x) := by
  let q := Ideal.Quotient.mk (idealOfVars (Fin n) ℝ ^ (k + 1))
  change q (polynomial k (f * g) x) = q (polynomial k f x) * q (polynomial k g x)
  simp only [polynomial, map_sum]
  rw [sum_mul_sum_truncated]
  · apply Finset.sum_congr rfl
    intro m hm
    have hmk : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    rw [homogeneous_mul (hf.of_le (by exact_mod_cast hmk)) (hg.of_le (by exact_mod_cast hmk)),
      map_sum]
    simp only [map_mul]
  · intro i j hij
    rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [mem_pow_idealOfVars_iff]
    intro d hd
    have hdegree : d.degree = i + j := by
      rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
      exact ((homogeneous_isHomogeneous i f x).mul (homogeneous_isHomogeneous j g x))
        (mem_support_iff.mp hd)
    omega

end ContDiffTaylor
