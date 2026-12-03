/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Proofs of ten conjectures from the OEIS

Statements from Sela Fried, "Proofs of Ten Conjectures From the OEIS", *Journal of Integer
Sequences* 29 (2026), Article 26.1.8
(<https://cs.uwaterloo.ca/journals/JIS/VOL29/Fried/fried21.html>).

Stated: Theorem 5 (arithmetic progressions of `[n]`),
Theorem 6 (digit insertion and the digit sum), Theorem 8
(the Bala-Somos parity conjectures from A067567 and A305123), Lemmas 9-11 and Theorem 12 (the
ceiling of `cot (π / (2m))`), Theorem 14 and Corollary 15 (cevians), and Theorem 16 and
Corollaries 17 and 21 (intersections and regions in the two-fan construction). Theorems 18 and 20
and Corollary 19 stay blocked (see the source audit table).

Proved in `MathlibExt.Combinatorics.Enumerative.FriedAlternatingBinomialIdentity`, which this
module imports: Lemma 1 (`fried_alternating_binomial_identity`) and Theorem 2
(`coeff_diag_trinomial_product_eq_franel`).
Theorem 7 (a binomial sum modulo `4`, `bala_binomial_sum_odd_imp_mod_four`) is proved in
`MathlibExt.Combinatorics.Enumerative.TenOeisConjecturesBalaBinomialSumOddImpModFour`, which this
module imports.
Lemma 11 is proved in `MathlibExt.Combinatorics.Enumerative.CeilCotSingleton`.
Theorem 13 (A285273) is proved in `MathlibExt.Combinatorics.Enumerative.RepeatingDecimalRatio`.
`exists_sq_near_triangular_beatty_sqrt_two` (triangular numbers near squares along `⌊n√2⌋`) is
proved in `MathlibExt.Combinatorics.Enumerative.TriangularNearSquareBeattySqrtTwo`, which this
module imports.
-/
module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Topology.Connected.Clopen
public import MathlibExt.Combinatorics.AP.Basic
public import MathlibExt.Combinatorics.Enumerative.ArithProgCountDivisorSummatory
public import MathlibExt.Combinatorics.Enumerative.CeilCotSingleton
public import MathlibExt.Combinatorics.Enumerative.FriedAlternatingBinomialIdentity
public import MathlibExt.Combinatorics.Enumerative.RepeatingDecimalRatio
public import MathlibExt.Combinatorics.Enumerative.TriangularNearSquareBeattySqrtTwo
public import MathlibExt.Combinatorics.Enumerative.TenOeisConjecturesBalaBinomialSumOddImpModFour
public import MathlibExt.NumberTheory.Digits.DecimalDigitInsertion
public import MathlibExt.Combinatorics.Enumerative.TwoFanIntersections

namespace MetaMathlibExt

@[expose] public section

/-- **Zakharov's conjecture on regions cut by cevians.** Let $A$, $B$, $C$ be affinely independent
points of $\mathbb{R}^2$ and $T$ the triangle they span; a cevian is a segment joining a vertex
of $T$ to a point of the open side opposite it. The regions cut out by cevians
$c_1, \dots, c_n$ are the connected components of the interior of $T$ minus
$c_1 \cup \dots \cup c_n$. Then for every $n \ge 0$, the maximum number of regions cut out by
$n$ cevians (not necessarily distinct) is $\lceil (n+1)(n+2)/3 \rceil$ (A007980).

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Theorem 14 (`jis-2026-26.1.8-thm-14`). -/
public theorem_wanted cevian_max_regions (A B C : ℝ × ℝ) (hT : AffineIndependent ℝ ![A, B, C])
    (n : ℕ) :
    let T := convexHull ℝ {A, B, C}
    let IsCevian : Set (ℝ × ℝ) → Prop := fun c =>
      (∃ P ∈ openSegment ℝ B C, c = segment ℝ A P) ∨ (∃ P ∈ openSegment ℝ C A, c = segment ℝ B P) ∨
        ∃ P ∈ openSegment ℝ A B, c = segment ℝ C P
    IsGreatest {r : ℕ | ∃ c : Fin n → Set (ℝ × ℝ), (∀ i, IsCevian (c i)) ∧
        Nat.card (ConnectedComponents ↥(interior T \ ⋃ i, c i)) = r}
      ⌈((n + 1) * (n + 2) : ℚ) / 3⌉₊

/-- **Zakharov's conjecture on intersection points of cevians.** Let $A$, $B$, $C$ be affinely
independent points of $\mathbb{R}^2$ and $T$ the triangle they span; a cevian is a segment
joining a vertex of $T$ to a point of the open side opposite it. Let $n \ge 0$ and let
$c_1, \dots, c_n$ be cevians such that the interior of $T$ minus $c_1 \cup \dots \cup c_n$ has
exactly $\lceil (n+1)(n+2)/3 \rceil$ connected components. Then the number of points of the
interior of $T$ that lie on $c_i$ and on $c_j$ for some $i \ne j$ is $\lfloor n^2/3 \rfloor$
(A000212).

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Corollary 15 (`jis-2026-26.1.8-cor-15`). -/
public theorem_wanted cevian_max_regions_intersection_count (A B C : ℝ × ℝ)
    (hT : AffineIndependent ℝ ![A, B, C]) (n : ℕ) :
    let T := convexHull ℝ {A, B, C}
    let IsCevian : Set (ℝ × ℝ) → Prop := fun c =>
      (∃ P ∈ openSegment ℝ B C, c = segment ℝ A P) ∨ (∃ P ∈ openSegment ℝ C A, c = segment ℝ B P) ∨
        ∃ P ∈ openSegment ℝ A B, c = segment ℝ C P
    ∀ c : Fin n → Set (ℝ × ℝ), (∀ i, IsCevian (c i)) →
      Nat.card (ConnectedComponents ↥(interior T \ ⋃ i, c i)) = ⌈((n + 1) * (n + 2) : ℚ) / 3⌉₊ →
        {X | X ∈ interior T ∧ ∃ i j, i ≠ j ∧ X ∈ c i ∧ X ∈ c j}.ncard = n ^ 2 / 3

/-- **Blomberg's conjecture on intersection points of two equal fans.** Let $n \ge 1$,
$P = (-1, 0)$ and $Q = (1, 0)$. From $P$ draw the $n$ closed rays at angles $\pi - 2\pi s/n$ for
$0 \le s < n$, and from $Q$ the $n$ closed rays at angles $2\pi t/n$ for $0 \le t < n$. Then the
number of points that are $P$, $Q$, or a point off the $x$-axis lying on a ray from $P$ and on a
ray from $Q$ is $(n^2 + 7)/4$ for odd $n$ and $(n^2 - 6n + 16)/4$ for even $n$ (A338042).

Off the $x$-axis these are exactly the points where two rays meet; on the axis, rays meet only at
$P$, $Q$ or along overlapping segments, which are not counted.

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Corollary 17 (`jis-2026-26.1.8-cor-17`). -/
public theorem_wanted two_fan_ray_intersection_count_diag (n : ℕ) (hn : 1 ≤ n) :
    let rayP : ℕ → Set (ℝ × ℝ) := fun s => {X | ∃ r : ℝ, 0 ≤ r ∧
      X = (-1 + r * Real.cos (Real.pi - 2 * Real.pi * s / n), r * Real.sin (Real.pi - 2 * Real.pi * s / n))}
    let rayQ : ℕ → Set (ℝ × ℝ) := fun t => {X | ∃ r : ℝ, 0 ≤ r ∧
      X = (1 + r * Real.cos (2 * Real.pi * t / n), r * Real.sin (2 * Real.pi * t / n))}
    let pts : Set (ℝ × ℝ) := {(-1, 0), (1, 0)} ∪
      {X | X.2 ≠ 0 ∧ ∃ s < n, ∃ t < n, X ∈ rayP s ∧ X ∈ rayQ t}
    (pts.ncard : ℚ) = if Odd n then ((n : ℚ) ^ 2 + 7) / 4 else ((n : ℚ) ^ 2 - 6 * n + 16) / 4

/-- **Blomberg's conjecture on regions cut out by two equal fans.** Let $n \ge 3$, $P = (-1, 0)$
and $Q = (1, 0)$. From $P$ draw the $n$ closed rays at angles $\pi - 2\pi s/n$ for $0 \le s < n$,
and from $Q$ the $n$ closed rays at angles $2\pi t/n$ for $0 \le t < n$, and let $U$ be the union
of these rays. Then there is a real $R_0$ such that for every real $R \ge R_0$, if $K_R$ is the
convex hull of the points of $U$ on the circle $x^2 + y^2 = R^2$, the interior of $K_R$ minus $U$
has $(n^2 + 8n - 5)/4$ connected components for odd $n$ and $(n^2 + 2n)/4$ for even $n$
(A338041).

The points lie on the circle, so $K_R$ is the polygon joining consecutive points, and the
connected components are the regions into which the rays cut it.

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Corollary 21 (`jis-2026-26.1.8-cor-21`). -/
public theorem_wanted two_fan_region_count_diag (n : ℕ) (hn : 3 ≤ n) :
    let rayP : ℕ → Set (ℝ × ℝ) := fun s => {X | ∃ r : ℝ, 0 ≤ r ∧
      X = (-1 + r * Real.cos (Real.pi - 2 * Real.pi * s / n), r * Real.sin (Real.pi - 2 * Real.pi * s / n))}
    let rayQ : ℕ → Set (ℝ × ℝ) := fun t => {X | ∃ r : ℝ, 0 ≤ r ∧
      X = (1 + r * Real.cos (2 * Real.pi * t / n), r * Real.sin (2 * Real.pi * t / n))}
    let rays : Set (ℝ × ℝ) := (⋃ s ∈ Finset.range n, rayP s) ∪ ⋃ t ∈ Finset.range n, rayQ t
    ∃ R₀ : ℝ, ∀ R ≥ R₀,
      (Nat.card (ConnectedComponents
          ↥(interior (convexHull ℝ {X | X.1 ^ 2 + X.2 ^ 2 = R ^ 2 ∧ X ∈ rays}) \ rays)) : ℚ) =
        if Odd n then ((n : ℚ) ^ 2 + 8 * n - 5) / 4 else ((n : ℚ) ^ 2 + 2 * n) / 4

end

end MetaMathlibExt
