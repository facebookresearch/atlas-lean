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

/-- Membership in the matrix numerical range, in the source's `v† A v`
orientation. -/
theorem mem_matrixNumericalRange_iff {n : ℕ} (A : ComplexSquareMatrix n) (z : ℂ) :
    z ∈ matrixNumericalRange A ↔
      ∃ v : EuclideanSpace ℂ (Fin n),
        ‖v‖ = 1 ∧
          inner (𝕜 := ℂ) v (Matrix.toEuclideanCLM (𝕜 := ℂ) A v) = z := by
  simp only [matrixNumericalRange,
    MathlibExt.Analysis.InnerProductSpace.ToeplitzHausdorffWanted.mem_numericalRange_iff,
    ContinuousLinearMap.adjoint_inner_left]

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

/-- Jin's source-reported preprint upper bound gives the conjectured equality
when combined with the peer-reviewed lower bound. This theorem does not assert
either literature input. -/
theorem crouzeixConjecture_of_jin2026PreprintUpperBoundClaim
    (hlower : Crouzeix2007LowerBound)
    (hupper : Jin2026PreprintUpperBoundClaim) :
    CrouzeixConjecture := by
  change (2 : ℝ≥0∞) ≤ crouzeixConstant at hlower
  change crouzeixConstant ≤ (2 : ℝ≥0∞) at hupper
  change crouzeixConstant = (2 : ℝ≥0∞)
  exact le_antisymm hupper hlower

/-- Lorist and Schwenninger's source-reported preprint upper bound gives the
conjectured equality when combined with the peer-reviewed lower bound. This
theorem does not assert either literature input. -/
theorem crouzeixConjecture_of_loristSchwenninger2026PreprintUpperBoundClaim
    (hlower : Crouzeix2007LowerBound)
    (hupper : LoristSchwenninger2026PreprintUpperBoundClaim) :
    CrouzeixConjecture := by
  change (2 : ℝ≥0∞) ≤ crouzeixConstant at hlower
  change crouzeixConstant ≤ (2 : ℝ≥0∞) at hupper
  change crouzeixConstant = (2 : ℝ≥0∞)
  exact le_antisymm hupper hlower

end

/--
Resolved true: Two independent proofs, expert verification including Crouzeix, and a
machine-checked proof of a stronger (matrix-valued) statement; every registered target is a true
inequality or equality under these results. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target holds: Registered target
CrouzeixConstantIsLeast: Target: scalar polynomials, n x n complex matrices, all n > 0,
Euclidean operator norm, attained max over W(A), ENNReal inf of admissible constants. Sources
prove ||p(A)|| <= 2 max_{W(A)} |p| for every bounded Hilbert-space operator (hence all
matrices); the 2x2 nilpotent Jordan block with p(z)=z gives the classical lower bound 2, so 2 is
admissible and least. Two independent proofs, expert verification including Crouzeix, and a
machine-checked proof of a stronger (matrix-valued) statement; every registered target is a true
inequality or equality under these results. Does not rest on the Lean proof: named experts
including Crouzeix verified Jin's proof and an independent human proof exists. The formalization
retains its partial-scope classification. Source: E. Lorist, F. L. Schwenninger, A solution to
Crouzeix's conjecture, arXiv:2608.03841 (v2, 17 Aug 2026); S. Jin, The Numerical Range Is a
2-Spectral Set, Preprints.org 202607.1919 (v4), https://arxiv.org/abs/2608.03841; Published Lean
statement and solution interface for CrouzeixConstant,
https://raw.githubusercontent.com/openai/math/main/lean/ComparatorChallenges/CompleteCrouzeix.lean;
SIAM News, Townsend and Greenbaum, The Neurosurgery Resident Who Proved Crouzeix's Conjecture,
https://www.siam.org/publications/siam-news/articles/the-neurosurgery-resident-who-proved-crouzeix-s-conjecture/;
Wikipedia, Crouzeix's conjecture, https://en.wikipedia.org/wiki/Crouzeix%27s_conjecture. Moved
from `OpenConjectures/Analysis/CrouzeixConstant`.
-/
public theorem_wanted CrouzeixConstantIsLeast_holds : CrouzeixConstantIsLeast

/--
Resolved true: Two independent proofs, expert verification including Crouzeix, and a
machine-checked proof of a stronger (matrix-valued) statement; every registered target is a true
inequality or equality under these results. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target holds: Registered target
Crouzeix2007LowerBound: Target: scalar polynomials, n x n complex matrices, all n > 0, Euclidean
operator norm, attained max over W(A), ENNReal inf of admissible constants. Sources prove
||p(A)|| <= 2 max_{W(A)} |p| for every bounded Hilbert-space operator (hence all matrices); the
2x2 nilpotent Jordan block with p(z)=z gives the classical lower bound 2, so 2 is admissible and
least. Two independent proofs, expert verification including Crouzeix, and a machine-checked
proof of a stronger (matrix-valued) statement; every registered target is a true inequality or
equality under these results. Does not rest on the Lean proof: named experts including Crouzeix
verified Jin's proof and an independent human proof exists. The formalization retains its
partial-scope classification. Source: E. Lorist, F. L. Schwenninger, A solution to Crouzeix's
conjecture, arXiv:2608.03841 (v2, 17 Aug 2026); S. Jin, The Numerical Range Is a 2-Spectral Set,
Preprints.org 202607.1919 (v4), https://arxiv.org/abs/2608.03841; Published Lean statement and
solution interface for CrouzeixConstant,
https://raw.githubusercontent.com/openai/math/main/lean/ComparatorChallenges/CompleteCrouzeix.lean;
SIAM News, Townsend and Greenbaum, The Neurosurgery Resident Who Proved Crouzeix's Conjecture,
https://www.siam.org/publications/siam-news/articles/the-neurosurgery-resident-who-proved-crouzeix-s-conjecture/;
Wikipedia, Crouzeix's conjecture, https://en.wikipedia.org/wiki/Crouzeix%27s_conjecture. Moved
from `OpenConjectures/Analysis/CrouzeixConstant`.
-/
public theorem_wanted Crouzeix2007LowerBound_holds : Crouzeix2007LowerBound

/--
Resolved true: Two independent proofs, expert verification including Crouzeix, and a
machine-checked proof of a stronger (matrix-valued) statement; every registered target is a true
inequality or equality under these results. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target holds: Registered target
CrouzeixPalencia2017UpperBound: Target: scalar polynomials, n x n complex matrices, all n > 0,
Euclidean operator norm, attained max over W(A), ENNReal inf of admissible constants. Sources
prove ||p(A)|| <= 2 max_{W(A)} |p| for every bounded Hilbert-space operator (hence all
matrices); the 2x2 nilpotent Jordan block with p(z)=z gives the classical lower bound 2, so 2 is
admissible and least. Two independent proofs, expert verification including Crouzeix, and a
machine-checked proof of a stronger (matrix-valued) statement; every registered target is a true
inequality or equality under these results. Does not rest on the Lean proof: named experts
including Crouzeix verified Jin's proof and an independent human proof exists. The formalization
retains its partial-scope classification. Source: E. Lorist, F. L. Schwenninger, A solution to
Crouzeix's conjecture, arXiv:2608.03841 (v2, 17 Aug 2026); S. Jin, The Numerical Range Is a
2-Spectral Set, Preprints.org 202607.1919 (v4), https://arxiv.org/abs/2608.03841; Published Lean
statement and solution interface for CrouzeixConstant,
https://raw.githubusercontent.com/openai/math/main/lean/ComparatorChallenges/CompleteCrouzeix.lean;
SIAM News, Townsend and Greenbaum, The Neurosurgery Resident Who Proved Crouzeix's Conjecture,
https://www.siam.org/publications/siam-news/articles/the-neurosurgery-resident-who-proved-crouzeix-s-conjecture/;
Wikipedia, Crouzeix's conjecture, https://en.wikipedia.org/wiki/Crouzeix%27s_conjecture. Moved
from `OpenConjectures/Analysis/CrouzeixConstant`.
-/
public theorem_wanted CrouzeixPalencia2017UpperBound_holds : CrouzeixPalencia2017UpperBound

/--
Resolved true: Two independent proofs, expert verification including Crouzeix, and a
machine-checked proof of a stronger (matrix-valued) statement; every registered target is a true
inequality or equality under these results. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target holds: Registered target
Jin2026PreprintUpperBoundClaim: Target: scalar polynomials, n x n complex matrices, all n > 0,
Euclidean operator norm, attained max over W(A), ENNReal inf of admissible constants. Sources
prove ||p(A)|| <= 2 max_{W(A)} |p| for every bounded Hilbert-space operator (hence all
matrices); the 2x2 nilpotent Jordan block with p(z)=z gives the classical lower bound 2, so 2 is
admissible and least. Two independent proofs, expert verification including Crouzeix, and a
machine-checked proof of a stronger (matrix-valued) statement; every registered target is a true
inequality or equality under these results. Does not rest on the Lean proof: named experts
including Crouzeix verified Jin's proof and an independent human proof exists. The formalization
retains its partial-scope classification. Source: E. Lorist, F. L. Schwenninger, A solution to
Crouzeix's conjecture, arXiv:2608.03841 (v2, 17 Aug 2026); S. Jin, The Numerical Range Is a
2-Spectral Set, Preprints.org 202607.1919 (v4), https://arxiv.org/abs/2608.03841; Published Lean
statement and solution interface for CrouzeixConstant,
https://raw.githubusercontent.com/openai/math/main/lean/ComparatorChallenges/CompleteCrouzeix.lean;
SIAM News, Townsend and Greenbaum, The Neurosurgery Resident Who Proved Crouzeix's Conjecture,
https://www.siam.org/publications/siam-news/articles/the-neurosurgery-resident-who-proved-crouzeix-s-conjecture/;
Wikipedia, Crouzeix's conjecture, https://en.wikipedia.org/wiki/Crouzeix%27s_conjecture. Moved
from `OpenConjectures/Analysis/CrouzeixConstant`.
-/
public theorem_wanted Jin2026PreprintUpperBoundClaim_holds : Jin2026PreprintUpperBoundClaim

/--
Resolved true: Two independent proofs, expert verification including Crouzeix, and a
machine-checked proof of a stronger (matrix-valued) statement; every registered target is a true
inequality or equality under these results. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target holds: Registered target
LoristSchwenninger2026PreprintUpperBoundClaim: Target: scalar polynomials, n x n complex
matrices, all n > 0, Euclidean operator norm, attained max over W(A), ENNReal inf of admissible
constants. Sources prove ||p(A)|| <= 2 max_{W(A)} |p| for every bounded Hilbert-space operator
(hence all matrices); the 2x2 nilpotent Jordan block with p(z)=z gives the classical lower bound
2, so 2 is admissible and least. Two independent proofs, expert verification including Crouzeix,
and a machine-checked proof of a stronger (matrix-valued) statement; every registered target is
a true inequality or equality under these results. Does not rest on the Lean proof: named
experts including Crouzeix verified Jin's proof and an independent human proof exists. The
formalization retains its partial-scope classification. Source: E. Lorist, F. L. Schwenninger, A
solution to Crouzeix's conjecture, arXiv:2608.03841 (v2, 17 Aug 2026); S. Jin, The Numerical
Range Is a 2-Spectral Set, Preprints.org 202607.1919 (v4), https://arxiv.org/abs/2608.03841;
Published Lean statement and solution interface for CrouzeixConstant,
https://raw.githubusercontent.com/openai/math/main/lean/ComparatorChallenges/CompleteCrouzeix.lean;
SIAM News, Townsend and Greenbaum, The Neurosurgery Resident Who Proved Crouzeix's Conjecture,
https://www.siam.org/publications/siam-news/articles/the-neurosurgery-resident-who-proved-crouzeix-s-conjecture/;
Wikipedia, Crouzeix's conjecture, https://en.wikipedia.org/wiki/Crouzeix%27s_conjecture. Moved
from `OpenConjectures/Analysis/CrouzeixConstant`.
-/
theorem_wanted LoristSchwenninger2026PreprintUpperBoundClaim_holds : LoristSchwenninger2026PreprintUpperBoundClaim

/--
Resolved true: Two independent proofs, expert verification including Crouzeix, and a
machine-checked proof of a stronger (matrix-valued) statement; every registered target is a true
inequality or equality under these results. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target holds: Registered target
CrouzeixConjecture: Target: scalar polynomials, n x n complex matrices, all n > 0, Euclidean
operator norm, attained max over W(A), ENNReal inf of admissible constants. Sources prove
||p(A)|| <= 2 max_{W(A)} |p| for every bounded Hilbert-space operator (hence all matrices); the
2x2 nilpotent Jordan block with p(z)=z gives the classical lower bound 2, so 2 is admissible and
least. Two independent proofs, expert verification including Crouzeix, and a machine-checked
proof of a stronger (matrix-valued) statement; every registered target is a true inequality or
equality under these results. Does not rest on the Lean proof: named experts including Crouzeix
verified Jin's proof and an independent human proof exists. The formalization retains its
partial-scope classification. Source: E. Lorist, F. L. Schwenninger, A solution to Crouzeix's
conjecture, arXiv:2608.03841 (v2, 17 Aug 2026); S. Jin, The Numerical Range Is a 2-Spectral Set,
Preprints.org 202607.1919 (v4), https://arxiv.org/abs/2608.03841; Published Lean statement and
solution interface for CrouzeixConstant,
https://raw.githubusercontent.com/openai/math/main/lean/ComparatorChallenges/CompleteCrouzeix.lean;
SIAM News, Townsend and Greenbaum, The Neurosurgery Resident Who Proved Crouzeix's Conjecture,
https://www.siam.org/publications/siam-news/articles/the-neurosurgery-resident-who-proved-crouzeix-s-conjecture/;
Wikipedia, Crouzeix's conjecture, https://en.wikipedia.org/wiki/Crouzeix%27s_conjecture. Moved
from `OpenConjectures/Analysis/CrouzeixConstant`.
-/
public theorem_wanted CrouzeixConjecture_holds : CrouzeixConjecture

end MathlibExt.Analysis.CrouzeixConstantWanted
