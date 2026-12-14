/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Small triangles in the unit disk
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Geometry.SmallTrianglesUnitDiskWanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`GREEN-050`), CC BY 4.0. -/

noncomputable section

/-- Points of the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- The `i`-th Cartesian coordinate of `p`. -/
def coord (p : Point) (i : Fin 2) : ℝ :=
  (WithLp.ofLp p) i

/-- The ordinary unsigned Euclidean area of the triangle with vertices `a`,
`b`, and `c`. -/
def triangleArea (a b c : Point) : ℝ :=
  |(coord b 0 - coord a 0) * (coord c 1 - coord a 1) -
    (coord b 1 - coord a 1) * (coord c 0 - coord a 0)| / 2

/-- `p` lies in the closed unit disk, `‖p‖ ≤ 1`. -/
def InUnitDisk (p : Point) : Prop :=
  ‖p‖ ≤ 1

/-- For every positive `ε`, every sufficiently large `n`-point subset of the
closed Euclidean unit disk determines a triangle with three distinct vertices of area at most
`n ^ (-2 + ε)`. -/
def conjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ threshold : ℕ, ∀ n : ℕ, threshold ≤ n →
    ∀ P : Finset Point, P.card = n → (∀ p ∈ P, InUnitDisk p) →
      ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          triangleArea a b c ≤ Real.rpow (n : ℝ) (-2 + ε)

/-- `p` lies in the closed unit square `[0, 1]²`. -/
def InUnitSquare (p : Point) : Prop :=
  ∀ i, 0 ≤ coord p i ∧ coord p i ≤ 1

/-- **The almost-quadratic Heilbronn conjecture.** For every `ε > 0`, there is a
real constant `Cε` such that, for every `n ≥ 3` and every `n`-point subset of the
closed unit square, three pairwise distinct points span a triangle of area at most
`Cε * n ^ (-2 + ε)`.

Source: [D. Zakharov, *Small triangles* (§§1, 3, 6)][zakharov2026small].
-/
def almostQuadraticHeilbronnConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ n : ℕ, 3 ≤ n →
    ∀ P : Finset Point, P.card = n → (∀ p ∈ P, InUnitSquare p) →
      ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          triangleArea a b c ≤ Cε * Real.rpow (n : ℝ) (-2 + ε)

end

/--
The negation of `conjecture`, as a statement: there is `ε > 0` such that, for infinitely many `n`,
some set of `n` points in the closed unit disk determines no triangle, with three distinct vertices
among the points, of area at most `n ^ (-2 + ε)`.

Zakharov (2026, §3 and §6) presents its form for `n` points in the unit square,
`Δ(n) ≤ C_ε n^(-2+ε)` for every `ε > 0`, where `Δ(n)` is the largest possible smallest triangle
area, as a conjecture: "many believe … that it is 'almost' true" (§3), and "the conjectured
`Δ(N) ≲ N^(-2+o(1))`" (§6): D. Zakharov, *Small triangles*, J. London Math. Soc. 113 (2026), no. 3,
e70447.

OpenAI's preprint *A power improvement in the Heilbronn triangle lower bound* (OpenAI Math Release,
25 September 2026), an unrefereed manuscript, claims in its Theorem 1.1 absolute constants
`η, c₁ > 0` and an integer `n₀ ≥ 3` such that, for every `n ≥ n₀`, some `n` points in the unit
square determine only triangles of area at least `c₁ n^(-2+η)`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Geometry.SmallTrianglesUnitDiskWanted
