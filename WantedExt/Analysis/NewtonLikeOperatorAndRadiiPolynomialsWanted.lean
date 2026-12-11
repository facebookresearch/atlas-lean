/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public noncomputable section

namespace WantedExt.Analysis.NewtonLikeOperatorAndRadiiPolynomialsWanted

def weightTerms (ν : ℝ) (c : ℤ → ℝ) : ℤ → ℝ :=
  fun k => |c k| * ν ^ k.natAbs

abbrev weightedL1 (_ν : ℝ) : Type := lp (fun _ : ℤ => ℝ) 1

def coeff (ν : ℝ) (c : weightedL1 ν) (k : ℤ) : ℝ :=
  c k / ν ^ k.natAbs

public theorem coeff_weightTerms (ν : ℝ) (hν : 1 ≤ ν)
    (c : weightedL1 ν) (k : ℤ) : weightTerms ν (coeff ν c) k = |c k| := by
  have hw : 0 < ν ^ k.natAbs := pow_pos (lt_of_lt_of_le zero_lt_one hν) _
  simp only [weightTerms, coeff, abs_div, abs_of_pos hw]
  exact div_mul_cancel₀ _ hw.ne'

public theorem coeff_summable (ν : ℝ) (hν : 1 ≤ ν) (c : weightedL1 ν) :
    Summable (weightTerms ν (coeff ν c)) := by
  have hc : Summable (fun k => |c k|) := by
    simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
      (lp.memℓp c).summable (by simp)
  exact hc.congr (fun k => (coeff_weightTerms ν hν c k).symm)

public theorem norm_eq_weighted (ν : ℝ) (hν : 1 ≤ ν) (c : weightedL1 ν) :
    ‖c‖ = ∑' k, weightTerms ν (coeff ν c) k := by
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one, Real.norm_eq_abs]
  exact tsum_congr (fun k => (coeff_weightTerms ν hν c k).symm)

public theorem weighted_memLp (ν : ℝ) (hν : 1 ≤ ν) (c : ℤ → ℝ)
    (hc : Summable (weightTerms ν c)) : Memℓp (fun k => c k * ν ^ k.natAbs) 1 := by
  change Summable (fun k => |c k| * ν ^ k.natAbs) at hc
  apply memℓp_gen
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, abs_mul,
    abs_pow, abs_of_nonneg (le_trans zero_le_one hν)] using hc

def encode (ν : ℝ) (hν : 1 ≤ ν) (c : ℤ → ℝ)
    (hc : Summable (weightTerms ν c)) : weightedL1 ν :=
  ⟨fun k => c k * ν ^ k.natAbs, weighted_memLp ν hν c hc⟩

public theorem coeff_encode (ν : ℝ) (hν : 1 ≤ ν) (c : ℤ → ℝ)
    (hc : Summable (weightTerms ν c)) (k : ℤ) :
    coeff ν (encode ν hν c hc) k = c k := by
  have hw : ν ^ k.natAbs ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one hν))
  exact mul_div_cancel_right₀ _ hw

abbrev prodSpace (k₁ k₂ : ℕ) (ν : ℝ) : Type :=
  (Fin k₁ → ℝ) × (Fin k₂ → weightedL1 ν)

abbrev ambientSpace (k₁ k₂ : ℕ) : Type :=
  (Fin k₁ → ℝ) × (Fin k₂ → ℤ → ℝ)

def ball (k₁ k₂ : ℕ) (ν r : ℝ) : Set (prodSpace k₁ k₂ ν) :=
  Metric.closedBall 0 r

def shiftBall (k₁ k₂ : ℕ) (ν r : ℝ) (xbar : prodSpace k₁ k₂ ν) :
    Set (prodSpace k₁ k₂ ν) :=
  (fun b => xbar + b) '' ball k₁ k₂ ν r

def admissibleRadius (k₁ k₂ : ℕ) (ν : ℝ) (U : Set (prodSpace k₁ k₂ ν))
    (xbar : prodSpace k₁ k₂ ν) (r : ℝ) : Prop :=
  0 ≤ r ∧ shiftBall k₁ k₂ ν r xbar ⊆ U

def smoothValue (k₁ k₂ : ℕ) (ν : ℝ) (hν : 1 ≤ ν)
    (y : ambientSpace k₁ k₂) (hy : ∀ s, Summable (weightTerms ν (y.2 s))) :
    prodSpace k₁ k₂ ν :=
  (y.1, fun s => encode ν hν (y.2 s) (hy s))

def newtonLike (k₁ k₂ : ℕ) (ν : ℝ) (hν : 1 ≤ ν)
    (E : Type*) [AddCommGroup E] [Module ℝ E]
    (U : Set (prodSpace k₁ k₂ ν)) (F : U → E)
    (A : E →ₗ[ℝ] ambientSpace k₁ k₂)
    (hSmooth : ∀ x : U, ∀ s, Summable (weightTerms ν ((A (F x)).2 s))) :
    U → prodSpace k₁ k₂ ν :=
  fun x => x.val - smoothValue k₁ k₂ ν hν (A (F x)) (hSmooth x)

attribute [local instance] Classical.propDecidable

def extendByZero (k₁ k₂ : ℕ) (ν : ℝ) (U : Set (prodSpace k₁ k₂ ν))
    (T : U → prodSpace k₁ k₂ ν) : prodSpace k₁ k₂ ν → prodSpace k₁ k₂ ν :=
  fun x => if hx : x ∈ U then T ⟨x, hx⟩ else 0

def radiiPolynomial (Y : ℝ) (Z : Polynomial ℝ) : Polynomial ℝ :=
  Z - Polynomial.X + Polynomial.C Y

public theorem radiiPolynomial_eval (Y r : ℝ) (Z : Polynomial ℝ) :
    (radiiPolynomial Y Z).eval r = Z.eval r - r + Y := by
  simp [radiiPolynomial]

/-- **Newton-like fixed-point operator and radii polynomials.** For `ν ≥ 1`,
`ℓ¹_ν = {c : ℤ → ℝ | Summable (fun k => |c k| ν^{|k|})}` has norm
`‖c‖_ν = ∑' k, |c k| ν^{|k|}`. We represent it isometrically by Mathlib's
`ℓ¹(ℤ, ℝ)`: the stored coordinate is `c_k ν^{|k|}`, and `coeff` recovers `c_k`.
Every weighted-summable sequence is represented by `encode`; `coeff_summable`
and `norm_eq_weighted` establish summability and the stated norm.
The product `X = ℝ^{k₁} × (ℓ¹_ν)^{k₂}` inherits the maximum component norm;
an empty family contributes zero. Let `U` be an open subset of `X` containing
a finitely supported approximate zero `xbar`, let `F : U → E` take values in
a real vector space, and let `A : E →ₗ[ℝ] (ℝ^{k₁} × (ℤ → ℝ)^{k₂})` be injective.
Require the sequence blocks of `A F(x)` to be weighted-summable for every `x ∈ U`.
Thus the **Newton-like operator** is `T : U → X`, `T(x) := x - A F(x)`.

Let `DT(x) : X →L[ℝ] X` be the Fréchet derivative of `T` at every `x ∈ U`,
expressed using its zero extension outside `U`. Put `B(r) = {x : ‖x‖ ≤ r}`
and `B_xbar(r) = xbar + B(r)`. Bounds are required for every admissible radius
`r ≥ 0` with `B_xbar(r) ⊆ U`. Let the finite component bounds be real `Yfin`
and polynomial `Zfin`, and let the sequence bounds `Yseq` and `Zseq(r)` lie
in `ℓ¹_ν`. Require the componentwise bounds
`|[T(xbar) - xbar]_j| ≤ Y_j` and
`|[DT(xbar + b)c]_j| ≤ Z_j(r)` for all `b,c ∈ B(r)`, including every integer
coordinate of the sequence blocks. Require scalar bounds
`‖Yseq_j‖_ν ≤ Ybar_j` and `‖Zseq_j(r)‖_ν ≤ Zbar_j(r)` for admissible radii,
with `Zbar_j` polynomial. Polynomial scalar bounds are supplied as data;
no claim that arbitrary bounds are polynomial is made.
The **radii polynomials** are defined by
`p_j = Zfin_j - X + C(Yfin_j)` on the finite components and
`p_j = Zbar_j - X + C(Ybar_j)` on the sequence blocks, equivalently
`p_j(r) = Zfin_j(r) - r + Yfin_j` and `p_j(r) = Zbar_j(r) - r + Ybar_j`.

Sources: A. Hungria, J.-P. Lessard, and J. D. Mireles James, _Rigorous numerics
for analytic solutions of differential equations: the radii polynomial approach_,
Math. Comp. 85(299) (2016), 1427–1459, Section 3, Eqs. (3.3)–(3.10), Definition 1,
[DOI:10.1090/mcom/3046](https://doi.org/10.1090/mcom/3046).
J. B. van den Berg and R. Sheombarsing, _Rigorous numerics for ODEs using Chebyshev
series and domain decomposition_, J. Comput. Dyn. 8(3) (2021), 353–401, Section 3.3,
Definitions 5–6 and Proposition 5,
[DOI:10.3934/jcd.2021015](https://doi.org/10.3934/jcd.2021015). -/
public def_wanted newtonLikeOperatorAndRadiiPolynomials
    (k₁ k₂ : ℕ) (ν : ℝ) (hν : 1 ≤ ν)
    (E : Type*) [AddCommGroup E] [Module ℝ E]
    (U : Set (prodSpace k₁ k₂ ν)) (_hU : IsOpen U) (xbar : U)
    (_hxbar : ∀ s : Fin k₂, {k : ℤ | coeff ν (xbar.val.2 s) k ≠ 0}.Finite)
    (F : U → E) (A : E →ₗ[ℝ] ambientSpace k₁ k₂) (_hA : Function.Injective A)
    (hSmooth : ∀ x : U, ∀ s, Summable (weightTerms ν ((A (F x)).2 s)))
    (DT : prodSpace k₁ k₂ ν → (prodSpace k₁ k₂ ν →L[ℝ] prodSpace k₁ k₂ ν))
    (_hDT : ∀ x ∈ U,
      HasFDerivAt (extendByZero k₁ k₂ ν U (newtonLike k₁ k₂ ν hν E U F A hSmooth))
        (DT x) x)
    (Yfin : Fin k₁ → ℝ) (Zfin : Fin k₁ → Polynomial ℝ)
    (Yseq : Fin k₂ → weightedL1 ν) (Zseq : Fin k₂ → ℝ → weightedL1 ν)
    (Ybar : Fin k₂ → ℝ) (Zbar : Fin k₂ → Polynomial ℝ)
    (_hYfin : ∀ i, |(newtonLike k₁ k₂ ν hν E U F A hSmooth xbar - xbar.val).1 i| ≤
      Yfin i)
    (_hZfin : ∀ i r, admissibleRadius k₁ k₂ ν U xbar.val r →
      ∀ b ∈ ball k₁ k₂ ν r, ∀ c ∈ ball k₁ k₂ ν r,
        |((DT (xbar.val + b)) c).1 i| ≤ (Zfin i).eval r)
    (_hYseq : ∀ s k,
      |coeff ν ((newtonLike k₁ k₂ ν hν E U F A hSmooth xbar - xbar.val).2 s) k| ≤
        coeff ν (Yseq s) k)
    (_hZseq : ∀ s k r, admissibleRadius k₁ k₂ ν U xbar.val r →
      ∀ b ∈ ball k₁ k₂ ν r, ∀ c ∈ ball k₁ k₂ ν r,
        |coeff ν (((DT (xbar.val + b)) c).2 s) k| ≤ coeff ν (Zseq s r) k)
    (_hYbar : ∀ s, ‖Yseq s‖ ≤ Ybar s)
    (_hZbar : ∀ s r, admissibleRadius k₁ k₂ ν U xbar.val r →
      ‖Zseq s r‖ ≤ (Zbar s).eval r) :
    {data : (U → prodSpace k₁ k₂ ν) ×
      ((Fin k₁ → Polynomial ℝ) × (Fin k₂ → Polynomial ℝ)) //
      data.1 = newtonLike k₁ k₂ ν hν E U F A hSmooth ∧
      (∀ i, data.2.1 i = radiiPolynomial (Yfin i) (Zfin i)) ∧
      ∀ s, data.2.2 s = radiiPolynomial (Ybar s) (Zbar s)}

end WantedExt.Analysis.NewtonLikeOperatorAndRadiiPolynomialsWanted
