/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.BidimensionalFactorization
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Structured nuclear-norm decomposition of bidimensionally linked matrices

The model allows arbitrary prescribed rectangles. The identification result instead uses
all nonempty rectangle pairs as distinct, fixed labels and their square-root size weights.
It identifies component matrices, not a choice of basis inside a singular space.

Source: E. F. Lock, J. Y. Park and K. A. Hoadley, *Bidimensional linked matrix factorization
for pan-omics pan-cancer analysis*, Ann. Appl. Stat. 16 (2022), 193–215,
https://doi.org/10.1214/21-aoas1495 (section numbering as in arXiv:2002.02601).
-/

@[expose] public noncomputable section

namespace Domains.Biology.Omics.BidimensionalFactorization

open Matrix ProbabilityTheory MeasureTheory
open MathlibExt.LinearAlgebra.Matrix.LowRankRecovery (nuclearNorm)
open scoped BigOperators Matrix.Norms.Frobenius NNReal

variable {I J : ℕ} {κ : Type*} [Fintype κ] {m : Fin I → ℕ} {n : Fin J → ℕ}

/-- Counting all pairs of nonempty group subsets gives the size of the default dictionary. -/
theorem_wanted card_rectangle (I J : ℕ) :
    Fintype.card (Rectangle I J) = (2 ^ I - 1) * (2 ^ J - 1)

/-- For fixed module rectangles `P` and fixed positive weights `w`, equation (7) of the
published article has a global minimizer over the supported component matrices. -/
theorem_wanted exists_estimate (P : κ → Rectangle I J) (X : DataMatrix m n)
    (w : κ → ℝ) (hw : ∀ k, 0 < w k) : ∃ S, IsEstimate P X w S

/-- Nested supports (Proposition 1, first condition). Unless the containing module is strictly
more expensive, any fitted component of the inner module can be moved into it without raising
the objective. At a tie it is the existence of an optimum omitting the inner module that matters. -/
theorem_wanted weight_lt_of_nested_required (P : κ → Rectangle I J) (w : κ → ℝ)
    (hw : ∀ k, 0 < w k) {l k : κ} (hne : l ≠ k)
    (hrow : (P l).1.val ⊆ (P k).1.val) (hcol : (P l).2.val ⊆ (P k).2.val)
    (hrequired : CanBeRequired m n P w l) : w l < w k

/-- Cover comparison for a uniform cover of the actual blocks. Each participating restriction
is a row and column projection of the target matrix, and their sum divided by the common
multiplicity reconstructs it. This is a block-cover version, not necessity under separate
row and column coverage. -/
theorem_wanted weight_lt_sum_of_blockCover_required (P : κ → Rectangle I J) (w : κ → ℝ)
    (hw : ∀ k, 0 < w k) {k : κ} {s : Finset κ} (hc : BlockCover P k s)
    (hrequired : CanBeRequired m n P w k) : w k < ∑ l ∈ s, w l

/-- The square-root size weights grow strictly under proper inclusion, and are strictly
subadditive over the separate row and column covers of Proposition 4. Distinct labels name
distinct supports and each group contributes at least one coordinate. -/
theorem_wanted sizeWeight_inequalities (P : κ → Rectangle I J) (hinj : Function.Injective P)
    (hm : ∀ i, 0 < m i) (hn : ∀ j, 0 < n j) :
    (∀ l k, l ≠ k → (P l).1.val ⊆ (P k).1.val → (P l).2.val ⊆ (P k).2.val →
      sizeWeight m n (P l) < sizeWeight m n (P k)) ∧
    (∀ k s, MarginalCover P k s → sizeWeight m n (P k) < ∑ l ∈ s, sizeWeight m n (P l))

/-- Singular-value soft thresholding (Proposition 2). A compact SVD suffices: directions with
singular value at or below the threshold go to zero. The displayed matrix is the unique
unconstrained minimizer, including when the threshold is zero. -/
theorem_wanted softThreshold_minimizes_iff {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (X : Matrix a b ℝ) (D : CompactSVD X) (w : ℝ) (hw : 0 ≤ w) (A : Matrix a b ℝ) :
    (∀ B : Matrix a b ℝ, ‖X - A‖ ^ 2 / 2 + w * nuclearNorm A ≤
      ‖X - B‖ ^ 2 / 2 + w * nuclearNorm B) ↔
    A = D.left * diagonal (fun t => max (D.value t - w) 0) * D.rightᵀ

/-- Finite-dimensional Gaussian part of Proposition 3: the expectation of the largest singular
value is bounded by `σ (√a + √b)`. The product measure is the independent entry law, not a
hypothesis about the distribution of the largest singular value. -/
theorem_wanted integral_gaussian_largestSingularValue_le (a b : ℕ) (σ : ℝ≥0) :
    (∫ x : Fin a × Fin b → ℝ,
      (Matrix.toEuclideanLin (Matrix.of fun i j => x (i, j))).singularValues 0
      ∂(Measure.pi fun _ : Fin a × Fin b => gaussianReal 0 (σ ^ 2))) ≤
      (σ : ℝ) * (Real.sqrt a + Real.sqrt b)

/-- Section 7, Theorem 1: at most one decomposition of a given signal satisfies all three
identifying properties. Both competitors minimize the same size-weighted penalty and both
pass the two within-group independence tests (Appendix B.4). Zero components are allowed. -/
theorem_wanted eq_of_minimal_independent_decompositions
    (m : Fin I → ℕ) (n : Fin J → ℕ) (hm : ∀ i, 0 < m i) (hn : ∀ j, 0 < n j)
    (Y : DataMatrix m n) (S T : Rectangle I J → DataMatrix m n)
    (D : (k : Rectangle I J) → CompactSVD (S k)) (F : (k : Rectangle I J) → CompactSVD (T k))
    (hS : IsLeastPenalty id Y (sizeWeight m n) S) (hT : IsLeastPenalty id Y (sizeWeight m n) T)
    (hD : IndependentDirections id D) (hF : IndependentDirections id F) : S = T

/-- For a supported signal, minimizing the weighted factor penalty at fixed component
matrices gives exactly the structured penalty. The least value is attained, not just an
infimum. Widths need only realize the ranks of these particular matrices. -/
theorem_wanted isLeast_factorPenalty (P : κ → Rectangle I J) (q : κ → ℕ) (w : κ → ℝ)
    (hw : ∀ k, 0 < w k) (S : κ → DataMatrix m n) (hs : Supported P S)
    (hq : ∀ k, (S k).rank ≤ q k) :
    IsLeast {v : ℝ | ∃ f : (k : κ) → Factors m n (P k) (q k),
      (∀ k, (f k).component = S k) ∧
      v = ∑ k, w k * (‖(f k).left‖ ^ 2 + ‖(f k).right‖ ^ 2) / 2} (penalty w S)

/-- When the widths do not impose a rank restriction, the product of a global ridge minimizer
solves the unrestricted convex program (Proposition 6). This does not assert that every
factorization of a convex optimum is a ridge optimum. -/
theorem_wanted isEstimate_of_minimal_ridge (P : κ → Rectangle I J) (q : κ → ℕ) (w : κ → ℝ)
    (hw : ∀ k, 0 < w k) (X : DataMatrix m n)
    (hq : ∀ k, min (Fintype.card (Active m (P k).1.val))
      (Fintype.card (Active n (P k).2.val)) ≤ q k)
    (f : (k : κ) → Factors m n (P k) (q k))
    (hf : ∀ g : (k : κ) → Factors m n (P k) (q k),
      ridgeObjective (P := P) (q := q) X w f ≤ ridgeObjective (P := P) (q := q) X w g) :
    IsEstimate P X w (fun k => (f k).component)

/-- For fixed precisions and widths the negative log joint density differs from the
half-scaled ridge objective by a constant independent of the free factors and the data.
The posterior-mode statement is conditional on the observed data (Proposition 7). -/
theorem_wanted gaussian_joint_ridge_eq_and_mode (P : κ → Rectangle I J) (q : κ → ℕ)
    (w : κ → ℝ≥0) (hw : ∀ k, 0 < w k) :
    (∃ c : ℝ, ∀ (X : DataMatrix m n) (f : (k : κ) → Factors m n (P k) (q k)),
      -Real.log (jointDensity (P := P) (q := q) X w f) =
        c + ridgeObjective (P := P) (q := q) X (fun k => (w k : ℝ)) f) ∧
    (∀ (X : DataMatrix m n) (f : (k : κ) → Factors m n (P k) (q k)),
      (∀ g : (k : κ) → Factors m n (P k) (q k),
        ridgeObjective (P := P) (q := q) X (fun k => (w k : ℝ)) f ≤
        ridgeObjective (P := P) (q := q) X (fun k => (w k : ℝ)) g) ↔
      (∀ g : (k : κ) → Factors m n (P k) (q k),
        jointDensity (P := P) (q := q) X w g ≤ jointDensity (P := P) (q := q) X w f))

/-- The conditional update in Section 6.2 is a soft threshold of the partial residual
restricted to the module rectangle. The other component matrices are held fixed. For an
arbitrary supported replacement `A`, optimality is equivalent to the displayed SVD formula. -/
theorem_wanted coordinate_minimizes_iff [DecidableEq κ] (P : κ → Rectangle I J)
    (X : DataMatrix m n) (w : κ → ℝ) (hw : ∀ l, 0 ≤ w l)
    (S : κ → DataMatrix m n) (hs : Supported P S) (k : κ) (A : DataMatrix m n)
    (ha : Supported P (Function.update S k A))
    (D : CompactSVD
      (Matrix.of fun (a : Active m (P k).1.val) (b : Active n (P k).2.val) =>
        X a.val b.val - ∑ l ∈ Finset.univ.erase k, S l a.val b.val)) :
    (∀ B : DataMatrix m n, Supported P (Function.update S k B) →
      objective X w (Function.update S k A) ≤ objective X w (Function.update S k B)) ↔
    (Matrix.of fun (a : Active m (P k).1.val) (b : Active n (P k).2.val) => A a.val b.val) =
      D.left * diagonal (fun t => max (D.value t - w k) 0) * D.rightᵀ

/-- Missing-data update in Section 9. For fixed fitted components, the unique minimizing
completion keeps each observed value and fills every missing entry with the corresponding
entry of the total fitted signal. The observation mask may omit whole blocks. This is a
coordinate minimizer, not a claim that missing observations are exactly recoverable. -/
theorem_wanted completion_minimizes_iff (X : DataMatrix m n) (w : κ → ℝ)
    (S : κ → DataMatrix m n) (obs : Finset (Coord m × Coord n)) (Y : DataMatrix m n) :
    ((∀ a b, (a, b) ∈ obs → Y a b = X a b) ∧
      ∀ Z : DataMatrix m n, (∀ a b, (a, b) ∈ obs → Z a b = X a b) →
        objective Y w S ≤ objective Z w S) ↔
    Y = Matrix.of fun a b => if (a, b) ∈ obs then X a b else ∑ k, S k a b

end Domains.Biology.Omics.BidimensionalFactorization
