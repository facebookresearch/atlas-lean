/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`AxQM/ToMathlib/Analysis/InnerProductSpace/GeneralizedKleinInequality.lean` (Axiomatic-AI/AxQM,
branch `independent`, commit 2ccf167efca86eb5164f1df8cedb72b84626b479):
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Winston Yin, Frank Koppens

The adapted portions are the statement of `generalized_klein_inequality` and its docstring, which
AxQM states, without proof, as `generalized_klein_inequality`, and the opening of the module
documentation. Changes made: the theorem is placed in this file's namespace; its docstring now
states the hypotheses, says what `cfc f A` is and why the real parts lose nothing, gives the
source's own hypotheses and ends with a `Source:` paragraph; the proof is new. The attribution
notices of AxQM's NOTICE file that pertain to this statement are reproduced in
`WantedExt/Sources/AxQM.md`.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Lagrange
import MathlibExt.Analysis.InnerProductSpace.PeierlsKlein

/-!
# Generalized Klein's inequality

For self-adjoint operators `A` and `B` on a finite-dimensional complex inner product space, a
function `f : ℝ → ℝ` convex on a convex set `S` that contains the spectra of `A` and `B`, and a
function `f' : ℝ → ℝ` that gives the derivative of `f` at each point of the spectrum of `B`,
`tr(f(A) - f(B)) ≥ tr((A - B) f'(B))`, where `f(A)` is `cfc f A`, given by the continuous
functional calculus: the **generalized Klein inequality** of Nielsen and Chuang, *Quantum
Computation and Quantum Information* (Cambridge University Press, 2000), Problem 11.1, which they
pose for a convex function `f` from the real numbers to the real numbers. The Lean statement
compares real parts of traces, with the product taken as `f'(B) (A - B)`.

The proof computes the three traces in an orthonormal basis `(vᵢ)` of eigenvectors of `B`, with
`B vᵢ = bᵢ vᵢ`. In finite dimension the spectrum of `B` is finite, so every `g : ℝ → ℝ` agrees on
it with a polynomial (Lagrange interpolation), and hence `cfc g B vᵢ = g bᵢ • vᵢ`. Each `bᵢ` is in
the spectrum of `B`, so the tangent line `x ↦ f bᵢ + f' bᵢ * (x - bᵢ)` lies below `f` on `S`
(`add_deriv_mul_sub_le_of_convexOn`), hence on the spectrum of `A`. Its functional calculus at `A`
is therefore below `f(A)` in the Loewner order, and evaluating both on `vᵢ` gives
`f bᵢ + f' bᵢ * (re ⟪vᵢ, A vᵢ⟫ - bᵢ) ≤ re ⟪vᵢ, f(A) vᵢ⟫`. Summing over `i` gives the inequality;
no eigenbasis of `A` is needed.

## Main results

* `generalized_klein_inequality`: the generalized Klein inequality.
-/

@[expose] public section

open scoped InnerProductSpace
open Polynomial

namespace MathlibExt.Analysis.InnerProductSpace.GeneralizedKleinInequality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

-- On an eigenvector of `B` for a real eigenvalue `b`, the polynomial `p` evaluated at `B` acts as
-- multiplication by `p b`.
private lemma aeval_apply_of_apply_eq_smul {B : E →L[ℂ] E} {b : ℝ} {v : E}
    (hv : B v = (b : ℂ) • v) (p : ℝ[X]) : aeval B p v = ((p.eval b : ℝ) : ℂ) • v := by
  have hpow (k : ℕ) : (B ^ k) v = ((b : ℂ) ^ k) • v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_smul]
  | monomial n c =>
    rw [aeval_monomial, mul_apply_eq_comp, hpow, Algebra.algebraMap_eq_smul_one, smul_apply,
      one_apply_eq_self, eval_monomial, ← smul_assoc]
    congr 1
    simp [Complex.real_smul]

variable [FiniteDimensional ℂ E] [CompleteSpace E]

-- On a finite-dimensional space, the real spectrum of an operator is finite.
private lemma finite_spectrum_real (A : E →L[ℂ] E) : (spectrum ℝ A).Finite := by
  rw [← spectrum.preimage_algebraMap ℂ, ContinuousLinearMap.spectrum_eq]
  exact (Module.End.finite_spectrum _).preimage (FaithfulSMul.algebraMap_injective ℝ ℂ).injOn

-- A real eigenvalue of an operator on a finite-dimensional space is in its real spectrum.
private lemma mem_spectrum_of_apply_eq_smul {B : E →L[ℂ] E} {b : ℝ} {v : E}
    (hv : B v = (b : ℂ) • v) (hv0 : v ≠ 0) : b ∈ spectrum ℝ B := by
  rw [← spectrum.algebraMap_mem_iff ℂ, ContinuousLinearMap.spectrum_eq,
    ← Module.End.hasEigenvalue_iff_mem_spectrum]
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hv, hv0⟩

-- On a finite-dimensional space, `cfc g B` multiplies an eigenvector of a self-adjoint `B` for a
-- real eigenvalue `b` by `g b`, for every `g : ℝ → ℝ`: on the finite spectrum of `B`, `g` agrees
-- with a polynomial.
private lemma cfc_apply_of_apply_eq_smul {B : E →L[ℂ] E} (hB : IsSelfAdjoint B) (g : ℝ → ℝ)
    {b : ℝ} {v : E} (hv : B v = (b : ℂ) • v) : cfc g B v = (g b : ℂ) • v := by
  classical
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have hfin := finite_spectrum_real B
  set p : ℝ[X] := Lagrange.interpolate hfin.toFinset id g
  have hp (x : ℝ) (hx : x ∈ spectrum ℝ B) : p.eval x = g x :=
    Lagrange.eval_interpolate_at_node g (Set.injOn_id _) (hfin.mem_toFinset.mpr hx)
  rw [cfc_congr fun x hx => (hp x hx).symm, cfc_polynomial p B, aeval_apply_of_apply_eq_smul hv,
    hp b (mem_spectrum_of_apply_eq_smul hv hv0)]

/-- **Generalized Klein's inequality** (Nielsen–Chuang, Problem 11.1). Let `A` and `B` be
self-adjoint operators on a finite-dimensional complex inner product space `E`, let `f : ℝ → ℝ`
be convex on a convex set `S` that contains the spectra of `A` and `B`, and let `f' : ℝ → ℝ` give
the derivative of `f` at each point `b` of the spectrum of `B`, `HasDerivAt f (f' b) b`. Then

`re tr((cfc f' B) ∘ (A - B)) ≤ re tr(cfc f A) - re tr(cfc f B)`,

i.e. `tr(f(A) - f(B)) ≥ tr((A - B) f'(B))`. Here `cfc f A` is `f(A)`: the spectrum of `A` is
finite, and `f(A)` multiplies each eigenvector of `A` by `f` of its eigenvalue. The operators `A`,
`B`, `f(A)`, `f(B)` and `f'(B)` are self-adjoint, so the three traces are real, and
`tr(f'(B) (A - B)) = tr((A - B) f'(B))`.

Nielsen and Chuang pose the problem for a convex function `f` from the real numbers to the real
numbers, which induces a function on Hermitian operators as in their Section 2.1.8, and number the
inequality (11.130); the theorem asks for convexity only on a set that contains both spectra.

Source: M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
University Press, 2000, Problem 11.1, p. 525; formalized by Axiomatic AI as
`generalized_klein_inequality` in
`AxQM/ToMathlib/Analysis/InnerProductSpace/GeneralizedKleinInequality.lean` (Axiomatic-AI/AxQM,
branch `independent`, 2ccf167).
-/
theorem generalized_klein_inequality
    {A B : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {S : Set ℝ} {f f' : ℝ → ℝ} (hf : ConvexOn ℝ S f)
    (hAS : spectrum ℝ A ⊆ S) (hBS : spectrum ℝ B ⊆ S)
    (hderiv : ∀ b ∈ spectrum ℝ B, HasDerivAt f (f' b) b) :
    RCLike.re (LinearMap.trace ℂ E ((cfc f' B).toLinearMap ∘ₗ (A - B).toLinearMap)) ≤
      RCLike.re (LinearMap.trace ℂ E (cfc f A).toLinearMap) -
        RCLike.re (LinearMap.trace ℂ E (cfc f B).toLinearMap) := by
  -- An orthonormal basis `v` of eigenvectors of `B`, with eigenvalues `μ` in its spectrum.
  have hBs : (B : E →ₗ[ℂ] E).IsSymmetric := hB.isSymmetric
  set v := hBs.eigenvectorBasis rfl
  set μ := hBs.eigenvalues rfl
  have hv (i) : B (v i) = (μ i : ℂ) • v i := hBs.apply_eigenvectorBasis rfl i
  have hcfc (g : ℝ → ℝ) (i) : cfc g B (v i) = (g (μ i) : ℂ) • v i :=
    cfc_apply_of_apply_eq_smul hB g (hv i)
  have hnorm (i) : ⟪v i, v i⟫_ℂ = 1 := inner_self_eq_one_of_norm_eq_one (v.orthonormal.1 i)
  -- Compute the three traces in the basis `v` and compare them term by term.
  rw [LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ v,
    LinearMap.trace_eq_sum_inner _ v, LinearMap.trace_eq_sum_inner _ v]
  simp only [map_sum, ← Finset.sum_sub_distrib, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  refine Finset.sum_le_sum fun i _ => ?_
  set c := μ i
  have hc : c ∈ spectrum ℝ B := mem_spectrum_of_apply_eq_smul (hv i) (v.orthonormal.ne_zero i)
  -- The tangent line of `f` at `c` lies below `f` on `S`, hence on the spectrum of `A`, so its
  -- functional calculus at `A` is below `f(A)`.
  have hle : cfc (fun x => f c + f' c * (x - c)) A ≤ cfc f A := by
    refine cfc_mono (fun x hx => ?_) (hg := (finite_spectrum_real A).continuousOn f)
    have h := MathlibExt.Analysis.InnerProductSpace.PeierlsKlein.add_deriv_mul_sub_le_of_convexOn
      hf (hderiv c hc).differentiableAt (hBS hc) (hAS hx)
    rwa [(hderiv c hc).deriv] at h
  have hpos := (ContinuousLinearMap.le_def.mp hle).re_inner_nonneg_right (v i)
  have htangent : cfc (fun x => f c + f' c * (x - c)) A =
      algebraMap ℝ (E →L[ℂ] E) (f c) + f' c • (A - algebraMap ℝ (E →L[ℂ] E) c) := by
    rw [cfc_const_add (f c) (fun x => f' c * (x - c)) A, cfc_const_mul (f' c) (fun x => x - c) A,
      cfc_sub (fun x => x) (fun _ => c) A, cfc_id' ℝ A, cfc_const c A]
  have halg (r : ℝ) (x : E) : algebraMap ℝ (E →L[ℂ] E) r x = (r : ℂ) • x := by
    rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, Complex.coe_smul]
  have h1 : ⟪v i, (A - B) (cfc f' B (v i))⟫_ℂ = (f' c : ℂ) * (⟪v i, A (v i)⟫_ℂ - c) := by
    rw [hcfc f' i, map_smul, inner_smul_right, sub_apply, inner_sub_right, hv i,
      inner_smul_right, hnorm i, mul_one]
  have h2 : ⟪v i, cfc f B (v i)⟫_ℂ = f c := by
    rw [hcfc f i, inner_smul_right, hnorm i, mul_one]
  have h3 : ⟪v i, (cfc f A - cfc (fun x => f c + f' c * (x - c)) A) (v i)⟫_ℂ =
      ⟪v i, cfc f A (v i)⟫_ℂ - (f c + f' c * (⟪v i, A (v i)⟫_ℂ - c)) := by
    rw [htangent, sub_apply, add_apply, halg, smul_apply, sub_apply, halg, ← Complex.coe_smul,
      inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, inner_sub_right,
      inner_smul_right, hnorm i]
    ring
  rw [h1, h2]
  rw [h3] at hpos
  simp only [map_sub, map_add, Complex.re_ofReal_mul, Complex.ofReal_re, RCLike.re_to_complex]
    at hpos ⊢
  linarith

end MathlibExt.Analysis.InnerProductSpace.GeneralizedKleinInequality
