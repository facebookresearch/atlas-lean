/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import MathlibExt.Analysis.Complex.ComplexHessian
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A counterexample to plurisubharmonic truncation on neighboring Newton edges

Defines evaluation in `z, z̄, w, w̄`, real-valuedness, plurisubharmonicity through the complex
Hessian, Newton diagrams, extreme edges, truncation, and the neighboring-edge claim.
The globally plurisubharmonic real-valued polynomial `|zw + z³ + w³|²` has two distinct extreme
edges meeting at `(2, 2)`. Its truncation to their union has complex-Hessian determinant
`81t⁸ - 18t⁶` at `(t, -t)`, negative for `0 < t ≤ 1/4`. Such points lie in every neighborhood of
zero, refuting the claim. The Hessian calculation uses real Fréchet derivatives of squared
moduli of holomorphic polynomials.

This development derives the witness `|zw + z³ + w³|²`, its two extreme edges, and the
determinant computation. It is a simpler example than Simon and Stensønes’ example: its
convex-hull truncation is the original plurisubharmonic polynomial. Simon and Stensønes’ §4
is credited for the negative answer to Question 3.6, not for this witness.

Source: AIM workshop Emerging applications of complexity for CR mappings, problem list,
Plurisubharmonic polynomials, https://aimath.org/WWN/crmappings/crmappings.pdf, Problem 2
(B. Stensønes) and its remark; resolution: L. Simon and B. Stensønes, On Newton diagrams of
plurisubharmonic polynomials, J. Geom. Anal. (2018), arXiv:1710.01125, abstract and §4;
Definition 3.1 (Newton diagram, extreme edges), https://doi.org/10.1007/s12220-018-0092-5.
-/

@[expose] public section

namespace MathlibExt.Analysis.NeighboringNewtonEdgesAIMSeveralComplexVariablesProblem29Wanted

/-!
Source: AIM workshop Emerging applications of complexity for CR mappings, problem list,
Plurisubharmonic polynomials, https://aimath.org/WWN/crmappings/crmappings.pdf, Problem 2 (B.
Stensønes) and its remark. UnsolvedMath record UM-20002871 (`AIM-SEVERAL_COMPLEX_VARIABLES-0029`),
dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Polynomials are `MvPolynomial (Fin 4) ℂ` in the variables `z, z̄, w, w̄`, evaluated at `(z, z̄, w,
w̄)`; real-valued means the value is always real, and plurisubharmonic means that the complex
Hessian of the real part (`MetaMathlibExt.complexHessian`) is positive semidefinite everywhere.
Extreme edges follow Simon and Stensønes' Definition 3.1 (at least two points of `N(p)` on a line of
negative slope with every other point strictly above); the list's 'line with no points below' admits
more lines, so this reading makes the claim weaker and its refutation remains valid. The refuted
claim is the problem's remark that `q` is plurisubharmonic, in the local form of the first item of
Simon and Stensønes' Question 3.6 (plurisubharmonic in some neighborhood of the origin, which the
remark's global claim implies). The decomposition question itself is not formalized: Simon and
Stensønes do not state its answer, and deriving it from their example needs a step not printed in
the sources (a sum of plurisubharmonic polynomials is plurisubharmonic).
-/

open MvPolynomial MetaMathlibExt
open scoped ComplexOrder

/-- The value `P(z, z̄, w, w̄)` at `x = (z, w) ∈ ℂ²` of a polynomial `P` in four variables, read
as `z, z̄, w, w̄` (indices `0, 1, 2, 3`). -/
noncomputable def evalZW (P : MvPolynomial (Fin 4) ℂ) (x : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  eval ![x 0, starRingEnd ℂ (x 0), x 1, starRingEnd ℂ (x 1)] P

/-- `P(z, z̄, w, w̄)` is real for every `(z, w) ∈ ℂ²`. -/
def IsRealValued (P : MvPolynomial (Fin 4) ℂ) : Prop :=
  ∀ x : EuclideanSpace ℂ (Fin 2), (evalZW P x).im = 0

/-- A real-valued polynomial `p = ∑ p_{αβγδ} z^α z̄^β w^γ w̄^δ` is plurisubharmonic on `ℂ²`: its
complex Hessian `(∂²p/∂z_j∂z̄_k)` is positive semidefinite at every point. -/
def IsPlurisubharmonic (P : MvPolynomial (Fin 4) ℂ) : Prop :=
  IsRealValued P ∧ ∀ x, (complexHessian (fun y => (evalZW P y).re) x).PosSemidef

/-- For a polynomial `p = ∑ p_{αβγδ} z^α z̄^β w^γ w̄^δ` in `z, z̄, w, w̄` with complex coefficients,
its Newton diagram is `N(p) = {(α + β, γ + δ) ∈ ℕ² : p_{αβγδ} ≠ 0}`. -/
def newtonDiagram (P : MvPolynomial (Fin 4) ℂ) : Set (ℕ × ℕ) :=
  {ab | ∃ m ∈ P.support, (m 0 + m 1, m 2 + m 3) = ab}

/-- An extreme edge of `N(p)` (Simon-Stensønes, Def. 3.1): a set `E ⊆ N(p)` of at least two points
on a line `b = s a + c` of negative slope `s` such that every other point of `N(p)` lies strictly
above the line ("a line in `N(p)` with no points in `N(p)` below"). -/
def IsExtremeEdge (P : MvPolynomial (Fin 4) ℂ) (E : Set (ℕ × ℕ)) : Prop :=
  E ⊆ newtonDiagram P ∧ (∃ e ∈ E, ∃ e' ∈ E, e ≠ e') ∧
    ∃ s c : ℝ, s < 0 ∧ (∀ e ∈ E, (e.2 : ℝ) = s * e.1 + c) ∧
      ∀ e ∈ newtonDiagram P, e ∉ E → s * e.1 + c < e.2

open Classical in
/-- The truncation `p_S = ∑_{(α + β, γ + δ) ∈ S} p_{αβγδ} z^α z̄^β w^γ w̄^δ`. -/
noncomputable def truncation (P : MvPolynomial (Fin 4) ℂ) (S : Set (ℕ × ℕ)) :
    MvPolynomial (Fin 4) ℂ :=
  ∑ m ∈ P.support with (m 0 + m 1, m 2 + m 3) ∈ S, monomial m (P.coeff m)

/-- The problem's remark ("the polynomial `q` is plurisubharmonic"), in the form of
Simon-Stensønes' Question 3.6 (first item), as a claim: for every plurisubharmonic real-valued
polynomial `p` on `ℂ²` and distinct extreme edges `Γ₁, Γ₂` of `N(p)` with `Γ₁ ∩ Γ₂ ≠ ∅`, the
truncation `p_{Γ₁ ∪ Γ₂}` is plurisubharmonic on some neighborhood of the origin. -/
def neighboringEdgesTruncationPsh : Prop :=
  ∀ (P : MvPolynomial (Fin 4) ℂ) (E₁ E₂ : Set (ℕ × ℕ)), IsPlurisubharmonic P →
    IsExtremeEdge P E₁ → IsExtremeEdge P E₂ → E₁ ≠ E₂ → (E₁ ∩ E₂).Nonempty →
      ∃ ε : ℝ, 0 < ε ∧ ∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ < ε →
        (complexHessian (fun y => (evalZW (truncation P (E₁ ∪ E₂)) y).re) x).PosSemidef


private noncomputable def exponent (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b, c, d]

private noncomputable def terms : Finset (Fin 4 →₀ ℕ) :=
  {exponent 1 1 1 1, exponent 3 3 0 0, exponent 0 0 3 3,
    exponent 1 3 1 0, exponent 3 1 0 1, exponent 1 0 1 3,
    exponent 0 1 3 1, exponent 3 0 0 3, exponent 0 3 3 0}

private noncomputable def polynomial : MvPolynomial (Fin 4) ℂ :=
  ∑ m ∈ terms, monomial m 1

private theorem coeff_polynomial (m : Fin 4 →₀ ℕ) :
    polynomial.coeff m = if m ∈ terms then 1 else 0 := by
  classical
  simp [polynomial, coeff_monomial, eq_comm]

private theorem support_polynomial : polynomial.support = terms := by
  classical
  ext m
  simp [MvPolynomial.mem_support_iff, coeff_polynomial]

private theorem diagram_polynomial : newtonDiagram polynomial =
    {(2, 2), (6, 0), (0, 6), (4, 1), (1, 4), (3, 3)} := by
  classical
  ext ab
  simp [newtonDiagram, support_polynomial, terms, exponent, eq_comm]

private def edge₁ : Set (ℕ × ℕ) := {(2, 2), (1, 4), (0, 6)}

private def edge₂ : Set (ℕ × ℕ) := {(2, 2), (4, 1), (6, 0)}

private theorem extreme₁ : IsExtremeEdge polynomial edge₁ := by
  refine ⟨?_, ⟨(2, 2), by simp [edge₁], (1, 4), by simp [edge₁], by decide⟩,
    -2, 6, by norm_num, ?_, ?_⟩
  · intro e he
    simp only [edge₁, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl <;> simp [diagram_polynomial]
  · intro e he
    simp only [edge₁, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl <;> norm_num
  · intro e he hn
    rw [diagram_polynomial] at he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [edge₁] at hn <;> norm_num

private theorem extreme₂ : IsExtremeEdge polynomial edge₂ := by
  refine ⟨?_, ⟨(2, 2), by simp [edge₂], (4, 1), by simp [edge₂], by decide⟩,
    -(1 / 2), 3, by norm_num, ?_, ?_⟩
  · intro e he
    simp only [edge₂, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl <;> simp [diagram_polynomial]
  · intro e he
    simp only [edge₂, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl <;> norm_num
  · intro e he hn
    rw [diagram_polynomial] at he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [edge₂] at hn <;> norm_num

private theorem edges_distinct : edge₁ ≠ edge₂ := by
  intro h
  have he : (1, 4) ∈ edge₁ := by simp [edge₁]
  rw [h] at he
  simp [edge₂] at he

private theorem edges_intersect : (edge₁ ∩ edge₂).Nonempty :=
  ⟨(2, 2), by simp [edge₁, edge₂]⟩

private theorem norm_fderiv_differentiable
    (f : EuclideanSpace ℂ (Fin 2) → ℂ)
    (D : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)
    (hf : ∀ x, HasFDerivAt f (D x) x) (hD : Differentiable ℂ D) :
    Differentiable ℝ (fderiv ℝ (fun y => ‖f y‖ ^ 2)) := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ (EuclideanSpace ℂ (Fin 2)) ℂ ℝ ℝ
  have hR : Differentiable ℝ (fun y => (D y).restrictScalars ℝ) :=
    fun y => R.differentiableAt.comp y ((hD y).restrictScalars ℝ)
  have hF : fderiv ℝ (fun y => ‖f y‖ ^ 2) =
      fun y => 2 • (innerSL ℝ (f y)).comp ((D y).restrictScalars ℝ) := by
    funext y
    exact ((hf y).restrictScalars ℝ).norm_sq.fderiv
  rw [hF]
  have hfr : Differentiable ℝ f := fun y => (hf y).differentiableAt.restrictScalars ℝ
  have hJ : Differentiable ℝ (fun y => innerSL ℝ (f y)) :=
    (innerSL ℝ (E := ℂ)).differentiable.comp hfr
  fun_prop

private theorem holomorphic_norm_hessian
    (f : EuclideanSpace ℂ (Fin 2) → ℂ)
    (D : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)
    (hf : ∀ x, HasFDerivAt f (D x) x) (hD : Differentiable ℂ D)
    (x a b : EuclideanSpace ℂ (Fin 2)) :
    realHessian (fun y => ‖f y‖ ^ 2) x a b =
      2 * (inner ℝ (f x) (fderiv ℂ D x a b) + inner ℝ (D x a) (D x b)) := by
  have hF : fderiv ℝ (fun y => ‖f y‖ ^ 2) =
      fun y => 2 • (innerSL ℝ (f y)).comp ((D y).restrictScalars ℝ) := by
    funext y
    exact ((hf y).restrictScalars ℝ).norm_sq.fderiv
  have hd := norm_fderiv_differentiable f D hf hD
  have he : fderiv ℝ (fun y => fderiv ℝ (fun y => ‖f y‖ ^ 2) y b) x a =
      realHessian (fun y => ‖f y‖ ^ 2) x a b := by
    rw [fderiv_clm_apply (hd x) (differentiableAt_const b)]
    simp [realHessian]
  have hb := ((hD x).hasFDerivAt.clm_apply (hasFDerivAt_const b x)).restrictScalars ℝ
  have hi := ((hf x).restrictScalars ℝ).inner ℝ hb
  have hEvalF : (fun y => fderiv ℝ (fun y => ‖f y‖ ^ 2) y b) =
      (fun y => 2 * inner ℝ (f y) (D y b)) := by
    funext y
    rw [hF]
    simp [two_smul, innerSL_apply_apply, two_mul]
  rw [← he, hEvalF, (hi.const_mul 2).fderiv]
  simp [fderivInnerCLM_apply]

private theorem holomorphic_complex_hessian
    (f : EuclideanSpace ℂ (Fin 2) → ℂ)
    (D : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)
    (hf : ∀ x, HasFDerivAt f (D x) x) (hD : Differentiable ℂ D)
    (x : EuclideanSpace ℂ (Fin 2)) (j k : Fin 2) :
    complexHessian (fun y => ‖f y‖ ^ 2) x j k =
      D x (EuclideanSpace.single j 1) * star (D x (EuclideanSpace.single k 1)) := by
  simp only [complexHessian, holomorphic_norm_hessian f D hf hD,
    map_smul, smul_eq_mul]
  apply Complex.ext <;> simp [Complex.inner, Complex.mul_re, Complex.mul_im] <;> ring

private noncomputable def holomorphic (a b c : ℂ) (x : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  a * x 0 * x 1 + b * x 0 ^ 3 + c * x 1 ^ 3

private noncomputable def derivative (a b c : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
  (a * x 1 + 3 * b * x 0 ^ 2) • EuclideanSpace.proj 0 +
    (a * x 0 + 3 * c * x 1 ^ 2) • EuclideanSpace.proj 1

private theorem holomorphic_hasFDerivAt (a b c : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    HasFDerivAt (holomorphic a b c) (derivative a b c x) x := by
  have h0 :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).hasFDerivAt (x := x)
  have h1 :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).hasFDerivAt (x := x)
  convert (((h0.mul h1).const_mul a).add ((h0.pow 3).const_mul b)).add
    ((h1.pow 3).const_mul c) using 1
  · funext y
    simp [holomorphic, EuclideanSpace.coe_proj]
    ring
  · ext y
    simp [derivative, smul_eq_mul]
    ring

private theorem derivative_differentiable (a b c : ℂ) :
    Differentiable ℂ (derivative a b c) := by
  have h0 : Differentiable ℂ (fun x : EuclideanSpace ℂ (Fin 2) => x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).differentiable
  have h1 : Differentiable ℂ (fun x : EuclideanSpace ℂ (Fin 2) => x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).differentiable
  unfold derivative
  fun_prop

private theorem holomorphic_hessian (a b c : ℂ) (x : EuclideanSpace ℂ (Fin 2))
    (j k : Fin 2) :
    complexHessian (fun y => ‖holomorphic a b c y‖ ^ 2) x j k =
      derivative a b c x (EuclideanSpace.single j 1) *
        star (derivative a b c x (EuclideanSpace.single k 1)) :=
  holomorphic_complex_hessian _ _ (holomorphic_hasFDerivAt a b c)
    (derivative_differentiable a b c) x j k

private theorem eval_polynomial (x : EuclideanSpace ℂ (Fin 2)) :
    evalZW polynomial x = holomorphic 1 1 1 x * star (holomorphic 1 1 1 x) := by
  classical
  simp [polynomial, terms, evalZW, eval_monomial, exponent, Finsupp.prod_fintype,
    Fin.prod_univ_succ, holomorphic]
  ring

private theorem eval_truncation (x : EuclideanSpace ℂ (Fin 2)) :
    evalZW (truncation polynomial (edge₁ ∪ edge₂)) x =
      holomorphic 1 1 0 x * star (holomorphic 1 1 0 x) +
      holomorphic 1 0 1 x * star (holomorphic 1 0 1 x) -
      holomorphic 1 0 0 x * star (holomorphic 1 0 0 x) := by
  classical
  simp [truncation, support_polynomial, Finset.sum_filter, coeff_polynomial, terms, evalZW,
    eval_monomial, exponent, Finsupp.prod_fintype, Finsupp.ext_iff,
    Fin.forall_fin_succ, Fin.prod_univ_succ, edge₁, edge₂, holomorphic]
  ring

private theorem eval_polynomial_re (x : EuclideanSpace ℂ (Fin 2)) :
    (evalZW polynomial x).re = ‖holomorphic 1 1 1 x‖ ^ 2 := by
  rw [eval_polynomial]
  simp [← Complex.normSq_eq_norm_sq, Complex.mul_conj]

private theorem polynomial_psh : IsPlurisubharmonic polynomial := by
  refine ⟨?_, ?_⟩
  · intro x
    rw [eval_polynomial]
    simp [Complex.mul_im]
    ring
  · intro x
    have he : (fun y => (evalZW polynomial y).re) =
        (fun y => ‖holomorphic 1 1 1 y‖ ^ 2) := funext eval_polynomial_re
    rw [he]
    convert Matrix.posSemidef_vecMulVec_self_star
      (fun j => derivative 1 1 1 x (EuclideanSpace.single j 1)) using 1
    ext j k
    exact holomorphic_hessian 1 1 1 x j k

private theorem hessian_combination
    (u v w : EuclideanSpace ℂ (Fin 2) → ℝ)
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (hw : Differentiable ℝ w)
    (hdu : Differentiable ℝ (fderiv ℝ u))
    (hdv : Differentiable ℝ (fderiv ℝ v))
    (hdw : Differentiable ℝ (fderiv ℝ w)) (x : EuclideanSpace ℂ (Fin 2)) :
    complexHessian (fun y => u y + v y - w y) x =
      complexHessian u x + complexHessian v x - complexHessian w x := by
  have hfirst : fderiv ℝ (fun y => u y + v y - w y) =
      fun y => fderiv ℝ u y + fderiv ℝ v y - fderiv ℝ w y := by
    funext y
    exact (((hu y).hasFDerivAt.add (hv y).hasFDerivAt).sub (hw y).hasFDerivAt).fderiv
  have hs := (((hdu x).hasFDerivAt.fun_add (hdv x).hasFDerivAt).fun_sub
    (hdw x).hasFDerivAt).fderiv
  have hr (a b : EuclideanSpace ℂ (Fin 2)) :
      realHessian (fun y => u y + v y - w y) x a b =
        realHessian u x a b + realHessian v x a b - realHessian w x a b := by
    unfold realHessian
    rw [hfirst, hs]
    simp
  ext j k
  simp only [complexHessian, hr, Matrix.add_apply, Matrix.sub_apply,
    Complex.ofReal_add, Complex.ofReal_sub]
  ring

private noncomputable def point (t : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  (t : ℂ) • EuclideanSpace.single 0 1 - (t : ℂ) • EuclideanSpace.single 1 1

private theorem truncated_hessian (x : EuclideanSpace ℂ (Fin 2)) :
    complexHessian (fun y => (evalZW (truncation polynomial (edge₁ ∪ edge₂)) y).re) x =
      complexHessian (fun y => ‖holomorphic 1 1 0 y‖ ^ 2) x +
      complexHessian (fun y => ‖holomorphic 1 0 1 y‖ ^ 2) x -
      complexHessian (fun y => ‖holomorphic 1 0 0 y‖ ^ 2) x := by
  have he : (fun y => (evalZW (truncation polynomial (edge₁ ∪ edge₂)) y).re) =
      (fun y => ‖holomorphic 1 1 0 y‖ ^ 2 + ‖holomorphic 1 0 1 y‖ ^ 2 -
        ‖holomorphic 1 0 0 y‖ ^ 2) := by
    funext y
    rw [eval_truncation]
    simp [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  rw [he]
  apply hessian_combination
  · exact fun y => ((holomorphic_hasFDerivAt 1 1 0 y).restrictScalars ℝ).norm_sq.differentiableAt
  · exact fun y => ((holomorphic_hasFDerivAt 1 0 1 y).restrictScalars ℝ).norm_sq.differentiableAt
  · exact fun y => ((holomorphic_hasFDerivAt 1 0 0 y).restrictScalars ℝ).norm_sq.differentiableAt
  · exact norm_fderiv_differentiable _ _ (holomorphic_hasFDerivAt 1 1 0)
      (derivative_differentiable 1 1 0)
  · exact norm_fderiv_differentiable _ _ (holomorphic_hasFDerivAt 1 0 1)
      (derivative_differentiable 1 0 1)
  · exact norm_fderiv_differentiable _ _ (holomorphic_hasFDerivAt 1 0 0)
      (derivative_differentiable 1 0 0)

private theorem truncated_det (t : ℝ) :
    (complexHessian (fun y => (evalZW (truncation polynomial (edge₁ ∪ edge₂)) y).re)
      (point t)).det = ((81 * t ^ 8 - 18 * t ^ 6 : ℝ) : ℂ) := by
  rw [truncated_hessian, Matrix.det_fin_two]
  simp [holomorphic_hessian, derivative, point, smul_eq_mul]
  ring

private theorem point_norm_le (t : ℝ) (ht : 0 ≤ t) : ‖point t‖ ≤ 2 * t := by
  calc
    ‖point t‖ ≤ ‖(t : ℂ) • EuclideanSpace.single (0 : Fin 2) 1‖ +
        ‖(t : ℂ) • EuclideanSpace.single (1 : Fin 2) 1‖ := norm_sub_le _ _
    _ = 2 * t := by simp [norm_smul, EuclideanSpace.single, Real.norm_of_nonneg ht, two_mul]

private theorem det_negative (t : ℝ) (ht : 0 < t) (hsmall : t ≤ 1 / 4) :
    81 * t ^ 8 - 18 * t ^ 6 < 0 := by
  have ht2 : t ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ ht.le hsmall 2
  have hf : 81 * t ^ 2 - 18 < 0 := by nlinarith
  have he : 81 * t ^ 8 - 18 * t ^ 6 = t ^ 6 * (81 * t ^ 2 - 18) := by ring
  rw [he]
  exact mul_neg_of_pos_of_neg (pow_pos ht 6) hf

/--
Resolved false: the problem's remark fails. Simon and Stensønes' polynomial (two extreme edges `E₁ ≠
E₂` meeting at a vertex) has `P_{E₁ ∪ E₂}` plurisubharmonic in no neighborhood of the origin, the
negative answer to the first item of their Question 3.6. Source: AIM workshop Emerging applications
of complexity for CR mappings, problem list, Plurisubharmonic polynomials,
https://aimath.org/WWN/crmappings/crmappings.pdf, Problem 2 (B. Stensønes) and its remark;
resolution: L. Simon and B. Stensønes, On Newton diagrams of plurisubharmonic polynomials, J. Geom.
Anal. (2018), arXiv:1710.01125, abstract and §4: a plurisubharmonic polynomial P on ℂ² with
precisely two extreme edges E1, E2 such that neither P_{E1 ∪ E2} nor P_{Conv(E1 ∪ E2)} is
plurisubharmonic in any neighborhood of the origin, answering 'no' to Question 3.6 (first two items:
E1 ≠ E2, E1 ∩ E2 ≠ ∅); Definition 3.1 (Newton diagram, extreme edges),
https://doi.org/10.1007/s12220-018-0092-5.
-/
public theorem neighboringEdgesTruncationPsh_refuted : ¬ neighboringEdgesTruncationPsh
    := by
  intro h
  obtain ⟨ε, hε, hlocal⟩ :=
    h polynomial edge₁ edge₂ polynomial_psh extreme₁ extreme₂ edges_distinct edges_intersect
  let t := min (ε / 4) (1 / 4)
  have ht : 0 < t := lt_min (div_pos hε (by norm_num)) (by norm_num)
  have hsmall : t ≤ 1 / 4 := min_le_right _ _
  have hεt : t ≤ ε / 4 := min_le_left _ _
  have hnorm : ‖point t‖ < ε := lt_of_le_of_lt (point_norm_le t ht.le) (by linarith)
  have hdet := (hlocal (point t) hnorm).det_nonneg
  rw [truncated_det] at hdet
  have hnonneg : 0 ≤ 81 * t ^ 8 - 18 * t ^ 6 := (RCLike.nonneg_iff.mp hdet).1
  exact (not_le_of_gt (det_negative t ht hsmall)) hnonneg

end MathlibExt.Analysis.NeighboringNewtonEdgesAIMSeveralComplexVariablesProblem29Wanted
