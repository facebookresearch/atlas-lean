/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.ENNReal.Basic
public import MathlibExt.Analysis.InnerProductSpace.ToeplitzHausdorff
public import Batteries.Util.ProofWanted

@[expose] public section

open scoped ENNReal Matrix.Norms.L2Operator NNReal

namespace MathlibExt.Analysis.CrouzeixConstantWanted

noncomputable section

/-- Complex square matrices of natural dimension `n`. -/
abbrev ComplexSquareMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- The source-oriented numerical range `W(A) = {v† A v | ‖v‖ = 1}`.

The canonical continuous-linear-map numerical range uses `inner (A v) v`.
Applying it to the adjoint gives the source's `inner v (A v)` orientation. -/
def matrixNumericalRange {n : ℕ} (A : ComplexSquareMatrix n) : Set ℂ :=
  MathlibExt.Analysis.InnerProductSpace.ToeplitzHausdorffWanted.numericalRange
    (ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) A))

/-- `M` is the attained maximum of `|p|` on the numerical range of `A`. -/
def IsNumericalRangePolynomialMaximum {n : ℕ}
    (A : ComplexSquareMatrix n) (p : Polynomial ℂ) (M : ℝ≥0) : Prop :=
  (∀ z ∈ matrixNumericalRange A, ‖p.eval z‖ ≤ (M : ℝ)) ∧
    ∃ z ∈ matrixNumericalRange A, ‖p.eval z‖ = (M : ℝ)

/-- A finite nonnegative constant satisfying Crouzeix's inequality in every
positive finite dimension. The matrix norm is the Euclidean operator norm. -/
def IsCrouzeixBound (C : ℝ≥0∞) : Prop :=
  C ≠ ⊤ ∧
    ∀ (n : ℕ), 0 < n →
      ∀ (A : ComplexSquareMatrix n) (p : Polynomial ℂ),
        ∃ M : ℝ≥0,
          IsNumericalRangePolynomialMaximum A p M ∧
            ENNReal.ofReal ‖Polynomial.aeval A p‖ ≤ C * (M : ℝ≥0∞)

/-- The Crouzeix constant, totalized as the infimum of all finite admissible
constants. It is `⊤` if there is no finite admissible constant. -/
def crouzeixConstant : ℝ≥0∞ :=
  sInf {C : ℝ≥0∞ | IsCrouzeixBound C}

/-- Exact minimum semantics corresponding to the source's word "smallest". -/
def CrouzeixConstantIsLeast : Prop :=
  IsLeast {C : ℝ≥0∞ | IsCrouzeixBound C} crouzeixConstant

/-- The peer-reviewed lower bound from Crouzeix (2007). -/
def Crouzeix2007LowerBound : Prop :=
  (2 : ℝ≥0∞) ≤ crouzeixConstant

/-- The peer-reviewed historical upper bound of Crouzeix and Palencia (2017). -/
def CrouzeixPalencia2017UpperBound : Prop :=
  crouzeixConstant ≤ ENNReal.ofReal (1 + Real.sqrt 2)

/-- The upper bound claimed by the non-peer-reviewed Jin (2026) preprint. -/
def Jin2026PreprintUpperBoundClaim : Prop :=
  crouzeixConstant ≤ (2 : ℝ≥0∞)

/-- The upper bound claimed by the Lorist-Schwenninger (2026) preprint. -/
def LoristSchwenninger2026PreprintUpperBoundClaim : Prop :=
  crouzeixConstant ≤ (2 : ℝ≥0∞)

/-- Crouzeix's conjectured exact value. -/
def CrouzeixConjecture : Prop :=
  crouzeixConstant = (2 : ℝ≥0∞)

end

/--
The statement that `crouzeixConstant` is the least admissible constant: it is itself admissible, and
it is at most every admissible constant. Here a constant `C` is admissible when `C ≠ ∞` and for
every `n > 0`, every complex `n × n` matrix `A` and every complex polynomial `p`, `|p|` attains a
maximum `M` on the numerical range `W(A) = {v† A v | ‖v‖ = 1}` with `‖p(A)‖ ≤ C * M`, where `‖·‖` is
the Euclidean operator norm; `crouzeixConstant` is the infimum in `[0, ∞]` of the admissible
constants.

Crouzeix and Palencia (2017, abstract) write: "It is shown that the numerical range of a linear
operator on a Hilbert space is a (complete) (1+√2)-spectral set."

Source: M. Crouzeix and C. Palencia, The numerical range is a (1+√2)-spectral set, SIAM J. Matrix
Anal. Appl. 38 (2017), no. 2, 649–655, doi:10.1137/17M1116672.
-/
public theorem_wanted CrouzeixConstantIsLeast_holds : CrouzeixConstantIsLeast

/--
The statement that the Crouzeix constant is at least `2`: `2 ≤ crouzeixConstant`, where
`crouzeixConstant` is the infimum in `[0, ∞]` of the finite constants `C` such that for every
`n > 0`, every complex `n × n` matrix `A` and every complex polynomial `p`, `|p|` attains a maximum
`M` on the numerical range `W(A) = {v† A v | ‖v‖ = 1}` with `‖p(A)‖ ≤ C * M`, where `‖·‖` is the
Euclidean operator norm.

Crouzeix and Palencia (2017, §1; read in arXiv:1702.00668v1, p. 1), whose `C_Ω` is the best constant
of B. and F. Delyon for a convex domain `Ω`, write: "Their work has inspired the conjecture [4]
`Q := sup_Ω C_Ω = 2` and it has been shown in [5] that `2 ≤ Q ≤ 11.08`." There [5] is Crouzeix
(2007).

Source: M. Crouzeix and C. Palencia, The numerical range is a (1+√2)-spectral set, SIAM J. Matrix
Anal. Appl. 38 (2017), no. 2, 649–655, doi:10.1137/17M1116672, §1, read in arXiv:1702.00668v1 (The
numerical range as a spectral set), p. 1; M. Crouzeix, Numerical range and functional calculus in
Hilbert space, J. Funct. Anal. 244 (2007), no. 2, 668–690, doi:10.1016/j.jfa.2006.10.013.
-/
public theorem_wanted Crouzeix2007LowerBound_holds : Crouzeix2007LowerBound

/--
The statement that the Crouzeix constant is at most `1 + √2`: `crouzeixConstant ≤ 1 + √2`, where
`crouzeixConstant` is the infimum in `[0, ∞]` of the finite constants `C` such that for every
`n > 0`, every complex `n × n` matrix `A` and every complex polynomial `p`, `|p|` attains a maximum
`M` on the numerical range `W(A) = {v† A v | ‖v‖ = 1}` with `‖p(A)‖ ≤ C * M`, where `‖·‖` is the
Euclidean operator norm.

Crouzeix and Palencia (2017, abstract) write: "It is shown that the numerical range of a linear
operator on a Hilbert space is a (complete) (1+√2)-spectral set."

Source: M. Crouzeix and C. Palencia, The numerical range is a (1+√2)-spectral set, SIAM J. Matrix
Anal. Appl. 38 (2017), no. 2, 649–655, doi:10.1137/17M1116672.
-/
public theorem_wanted CrouzeixPalencia2017UpperBound_holds : CrouzeixPalencia2017UpperBound

/--
The statement that the Crouzeix constant is at most `2`: `crouzeixConstant ≤ 2`, where
`crouzeixConstant` is the infimum in `[0, ∞]` of the finite constants `C` such that for every
`n > 0`, every complex `n × n` matrix `A` and every complex polynomial `p`, `|p|` attains a maximum
`M` on the numerical range `W(A) = {v† A v | ‖v‖ = 1}` with `‖p(A)‖ ≤ C * M`, where `‖·‖` is the
Euclidean operator norm. This is the upper bound claimed by Jin (2026).

Malman, Mashreghi, O'Loughlin and Ransford (2025, §1.3.2) write: "The standing conjecture of
Crouzeix [...] is that the bound holds with K = 2. This bound is presently known to hold in the case
H being of dimension 2, and has been established by Crouzeix in [2]", their reference [2] being
Crouzeix (2004).

S. Jin, The Numerical Range Is a 2-Spectral Set, Preprints.org 202607.1919 (v1 27 July 2026,
v4 7 August 2026, marked there "This version is not peer-reviewed"), and E. Lorist and F. L.
Schwenninger, A solution to Crouzeix's conjecture, arXiv:2608.03841 (v1 4 August 2026, v2
17 August 2026), claim proofs that the constant is `2`; both are unrefereed.

Source: M. Crouzeix, Bounds for analytical functions of matrices, Integral Equations Operator Theory
48 (2004), no. 4, 461–477, doi:10.1007/s00020-002-1188-6; B. Malman, J. Mashreghi, R. O'Loughlin and
T. Ransford, Double-layer potentials, configuration constants, and applications to numerical ranges,
Int. Math. Res. Not. IMRN 2025, no. 8, rnaf084, doi:10.1093/imrn/rnaf084.
-/
public theorem_wanted Jin2026PreprintUpperBoundClaim_holds : Jin2026PreprintUpperBoundClaim

/--
The statement that the Crouzeix constant is at most `2`: `crouzeixConstant ≤ 2`, where
`crouzeixConstant` is the infimum in `[0, ∞]` of the finite constants `C` such that for every
`n > 0`, every complex `n × n` matrix `A` and every complex polynomial `p`, `|p|` attains a maximum
`M` on the numerical range `W(A) = {v† A v | ‖v‖ = 1}` with `‖p(A)‖ ≤ C * M`, where `‖·‖` is the
Euclidean operator norm. This is the upper bound claimed by Lorist and Schwenninger (2026).

Malman, Mashreghi, O'Loughlin and Ransford (2025, §1.3.2) write: "The standing conjecture of
Crouzeix [...] is that the bound holds with K = 2. This bound is presently known to hold in the case
H being of dimension 2, and has been established by Crouzeix in [2]", their reference [2] being
Crouzeix (2004).

S. Jin, The Numerical Range Is a 2-Spectral Set, Preprints.org 202607.1919 (v1 27 July 2026,
v4 7 August 2026, marked there "This version is not peer-reviewed"), and E. Lorist and F. L.
Schwenninger, A solution to Crouzeix's conjecture, arXiv:2608.03841 (v1 4 August 2026, v2
17 August 2026), claim proofs that the constant is `2`; both are unrefereed.

Source: M. Crouzeix, Bounds for analytical functions of matrices, Integral Equations Operator Theory
48 (2004), no. 4, 461–477, doi:10.1007/s00020-002-1188-6; B. Malman, J. Mashreghi, R. O'Loughlin and
T. Ransford, Double-layer potentials, configuration constants, and applications to numerical ranges,
Int. Math. Res. Not. IMRN 2025, no. 8, rnaf084, doi:10.1093/imrn/rnaf084.
-/
theorem_wanted LoristSchwenninger2026PreprintUpperBoundClaim_holds : LoristSchwenninger2026PreprintUpperBoundClaim

/--
The statement that the Crouzeix constant equals `2`: `crouzeixConstant = 2`, where
`crouzeixConstant` is the infimum in `[0, ∞]` of the finite constants `C` such that for every
`n > 0`, every complex `n × n` matrix `A` and every complex polynomial `p`, `|p|` attains a maximum
`M` on the numerical range `W(A) = {v† A v | ‖v‖ = 1}` with `‖p(A)‖ ≤ C * M`, where `‖·‖` is the
Euclidean operator norm.

Malman, Mashreghi, O'Loughlin and Ransford (2025, §1.3.2) write: "The standing conjecture of
Crouzeix [...] is that the bound holds with K = 2. This bound is presently known to hold in the case
H being of dimension 2, and has been established by Crouzeix in [2]", their reference [2] being
Crouzeix (2004).

S. Jin, The Numerical Range Is a 2-Spectral Set, Preprints.org 202607.1919 (v1 27 July 2026,
v4 7 August 2026, marked there "This version is not peer-reviewed"), and E. Lorist and F. L.
Schwenninger, A solution to Crouzeix's conjecture, arXiv:2608.03841 (v1 4 August 2026, v2
17 August 2026), claim proofs that the constant is `2`; both are unrefereed.

Source: M. Crouzeix, Bounds for analytical functions of matrices, Integral Equations Operator Theory
48 (2004), no. 4, 461–477, doi:10.1007/s00020-002-1188-6; B. Malman, J. Mashreghi, R. O'Loughlin and
T. Ransford, Double-layer potentials, configuration constants, and applications to numerical ranges,
Int. Math. Res. Not. IMRN 2025, no. 8, rnaf084, doi:10.1093/imrn/rnaf084.
-/
public theorem_wanted CrouzeixConjecture_holds : CrouzeixConjecture

end MathlibExt.Analysis.CrouzeixConstantWanted
