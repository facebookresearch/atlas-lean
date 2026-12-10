/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section

namespace WantedExt.Biology.JacobianFactorizationThresholdWanted

open Matrix
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- Evaluate rational polynomial parameter coefficients at real parameter values. -/
noncomputable def evaluateFactor {k : ℕ}
    (p : Polynomial (MvPolynomial (Fin k) ℚ)) (a : Fin k → ℝ) : Polynomial ℝ :=
  p.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a)

/-- The evaluated positive terms of an expanded parameter polynomial. The negative terms
are obtained by applying this definition to its negation. -/
noncomputable def positiveTerms {k : ℕ} (p : MvPolynomial (Fin k) ℚ)
    (a : Fin k → ℝ) : ℝ :=
  ∑ m ∈ p.support, max (p.coeff m : ℝ) 0 * ∏ j, a j ^ m j

/-- A nonconstant factor with positive leading coefficient and nonnegative nonconstant
coefficients throughout the parameter domain, whose constant coefficient is negative at
some point of the domain. Zero nonconstant coefficients are allowed. -/
def IsDescartesFactor {k : ℕ} (Ω : Set (Fin k → ℝ))
    (p : Polynomial (MvPolynomial (Fin k) ℚ)) : Prop :=
  (∀ a ∈ Ω, 0 < (evaluateFactor p a).natDegree ∧
    0 < (evaluateFactor p a).leadingCoeff ∧
    ∀ d : ℕ, 0 < d → 0 ≤ (evaluateFactor p a).coeff d) ∧
    ∃ a ∈ Ω, (evaluateFactor p a).coeff 0 < 0

/-- A linear factor with a negative root at every point of the parameter domain.
The root and positive leading coefficient may depend on the parameter point. -/
def HasUniformlyNegativeRoot {k : ℕ} (Ω : Set (Fin k → ℝ))
    (p : Polynomial (MvPolynomial (Fin k) ℚ)) : Prop :=
  ∀ a ∈ Ω, ∃ r : ℝ, r < 0 ∧ ∃ c : ℝ, 0 < c ∧
    evaluateFactor p a = Polynomial.C c * (Polynomial.X - Polynomial.C r)

/-- An admissible symbolic decomposition of the fixed disease block: the expanded entries
of `F` have no negative terms, and `V` is a nonsingular M-matrix on the parameter domain. -/
def IsAdmissible {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (Ω : Set (Fin k → ℝ)) (A F V : Matrix ι ι (MvPolynomial (Fin k) ℚ)) : Prop :=
  F - V = A ∧ (∀ i j m, 0 ≤ (F i j).coeff m) ∧
    ∀ a ∈ Ω, (V.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a)).IsNonsingularMMatrix

/-- **Jacobian factorization threshold and admissible reproduction numbers.**
For a rational polynomial presentation of the parameter dependence, factor the symbolic
DFE characteristic polynomial, normalize to positive leading coefficients, discard linear
factors with negative roots throughout the parameter domain, and select exactly the
Descartes factors whose constant coefficient is negative at some point of the domain.
For each selected factor the ratio of its expanded negative and positive constant terms
exceeds one exactly when its constant coefficient is negative. If their maximum exceeds
one, the full Jacobian has a positive real eigenvalue and the equilibrium is unstable.
Every admissible decomposition of the same disease block then has `R0 > 1`; equivalently,
one admissible decomposition with `R0 ≤ 1` forces the factorization maximum to be at most one.

This states the result at an arbitrary point of a domain of nonnegative parameters.
The block form and Hurwitz condition are the linearization consequences of assumptions
(A1)–(A5). The disease coordinates vanish at the equilibrium. The finite selected family
is assumed nonempty, and the expanded positive constant part is strictly positive at the
evaluation point so that the ratio is defined with positive denominator. The expanded
negative part may be zero there. `C¹` regularity is supplied for nonlinear instability, expressed
by escaping finite-time solution segments. No converse or comparison of numerical values
away from the threshold is asserted. The infected-block spectral threshold is
`MathlibExt.Biology.Epidemiology.NextGenerationMatrix.exists_re_pos_iff_one_lt_R0`.

Source: F. Avram, R. Adenane, L. Basnarkov and M. D. Johnston,
"Algorithmic Approach for a Unique Definition of the Next-Generation Matrix",
Mathematics 12, 27, https://doi.org/10.3390/math12010027;
arXiv:2311.16686 (2023), Jacobian factorization threshold section,
https://doi.org/10.48550/arXiv.2311.16686. -/
public theorem_wanted factorization_threshold
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (k n : ℕ) (Ω : Set (Fin k → ℝ)) (a : Fin k → ℝ)
    (hΩ : ∀ b ∈ Ω, ∀ j, 0 ≤ b j) (ha : a ∈ Ω)
    (J : Matrix (ι ⊕ κ) (ι ⊕ κ) (MvPolynomial (Fin k) ℚ))
    (A : Matrix ι ι (MvPolynomial (Fin k) ℚ))
    (C : Matrix κ ι ℝ) (D : Matrix κ κ ℝ)
    (hblock : J.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a) =
      fromBlocks (A.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a)) 0 C D)
    (hD : D.IsHurwitz)
    (f : (ι ⊕ κ → ℝ) → ι ⊕ κ → ℝ) (xstar : ι ⊕ κ → ℝ)
    (hf : f xstar = 0) (hzero : ∀ i, xstar (Sum.inl i) = 0)
    (hfC1 : ContDiff ℝ 1 f)
    (hfJ : HasFDerivAt f (LinearMap.toContinuousLinearMap
      (Matrix.toLin' (J.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a)))) xstar)
    (p : Fin n → Polynomial (MvPolynomial (Fin k) ℚ))
    (hfactor : J.charpoly = ∏ i, p i)
    (hirreducible : ∀ i, Irreducible (p i))
    (hnormalized : ∀ i, ∀ b ∈ Ω, 0 < (evaluateFactor (p i) b).leadingCoeff)
    (S : Finset (Fin n)) (hS : S.Nonempty)
    (hselected : ∀ i, i ∈ S ↔ IsDescartesFactor Ω (p i) ∧
      ¬ HasUniformlyNegativeRoot Ω (p i))
    (hparts : ∀ i ∈ S, 0 < positiveTerms ((p i).coeff 0) a) :
    let e := MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a
    let ratio : Fin n → ℝ := fun i =>
      positiveTerms (-((p i).coeff 0)) a / positiveTerms ((p i).coeff 0) a
    let RJ := S.sup' hS ratio
    (∀ i ∈ S, 1 < ratio i ↔ (evaluateFactor (p i) a).coeff 0 < 0) ∧
    (1 < RJ →
      (∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ spectrum ℂ ((J.map e).map (algebraMap ℝ ℂ))) ∧
      ∃ ε > 0, ∀ δ > 0, ∃ x₀ : ι ⊕ κ → ℝ, ‖x₀ - xstar‖ < δ ∧
        ∃ T : ℝ, 0 ≤ T ∧ ∃ x : ℝ → ι ⊕ κ → ℝ,
          x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, HasDerivAt x (f (x t)) t) ∧
          ε ≤ ‖x T - xstar‖) ∧
    (1 < RJ → ∀ F V : Matrix ι ι (MvPolynomial (Fin k) ℚ),
      IsAdmissible Ω A F V → 1 < R0 (F.map e) (V.map e)) ∧
    ((∃ F V : Matrix ι ι (MvPolynomial (Fin k) ℚ),
      IsAdmissible Ω A F V ∧ R0 (F.map e) (V.map e) ≤ 1) → RJ ≤ 1)

end WantedExt.Biology.JacobianFactorizationThresholdWanted
