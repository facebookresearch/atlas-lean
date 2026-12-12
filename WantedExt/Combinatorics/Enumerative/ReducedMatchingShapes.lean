/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import Batteries.Util.ProofWanted
import Mathlib.Data.Nat.Choose.Basic
import MathlibExt.Combinatorics.Enumerative.ReducedMatchingSeries

/-!
# Enumeration of reduced shapes of noncrossing matchings

Source: C. M. Reidys and R. R. Wang, J. Comput. Biol. 17 (2010), 1575–1590,
doi:10.1089/cmb.2010.0006; arXiv:0906.3999, §2, Lemma 2.2 and §3,
Theorems 3.1 and 3.2. Pair counts and ambient vertex counts index different
series. The algebraic identities have no upper bound on the crossing or stack
parameters. The shape asymptotics below have the finite parameter ranges of
the source's singularity analysis.
-/

namespace ReducedMatchingShape

open PowerSeries
open scoped BigOperators

/-- Section 2: differential finiteness, the unique dominant singularity of the
ordinary matching series, and the matching coefficient asymptotic. -/
theorem_wanted matchingSeries_properties (k : ℕ) (hk : 2 ≤ k) :
    IsDFinite (ordinary (matchingCount k)) ∧
    UniqueDominant (ordinary (matchingCount k)) (rho k ^ 2) ∧
    HasShapeAsymptotic (matchingCount k) k (rho k ^ 2)

/-- Lemma 2.2: mark a short arc in a perfect matching. The last coefficient is
a natural subtraction because `m ≤ n`. -/
theorem_wanted markedMatching_recurrence (k n m : ℕ) (hk : 2 ≤ k) (hm : m ≤ n) :
    (m + 1) * markedMatchingCount k (n + 1) (m + 1) =
      (m + 1) * markedMatchingCount k n (m + 1) + (2 * n + 1 - m) * markedMatchingCount k n m

/-- The bivariate ordinary series in Lemma 2.2 and its specialization at `u=1`. -/
theorem_wanted markedMatching_series (k : ℕ) (hk : 2 ≤ k) :
    let x : PowerSeries (Polynomial ℚ) := X
    let v := (1 + x - marker * x).invOfUnit 1
    marked (markedMatchingCount k) = v * subst (x * v ^ 2) (ordinary (matchingCount k)) ∧
      PowerSeries.map (Polynomial.evalRingHom 1) (marked (markedMatchingCount k)) =
        ordinary (matchingCount k)

/-- After deletion and contraction the output is a reduced perfect matching.
Conversely every such matching is its own core (`shape_eq_self`). -/
theorem_wanted shape_mem_shapes (k n : ℕ) (hk : 2 ≤ k) {a : Finset Arc}
    (ha : a ∈ diagrams k n 1) :
    let d := shape ⟨n, a⟩
    d.arcs ∈ shapes k d.size

/-- Inflating the arcs of a reduced perfect matching into nonempty stacks
recovers perfect matchings without changing the number of short arcs. -/
theorem_wanted matching_core_fibres (k n m : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) (hm : m ≤ n) :
    markedMatchingCount k n m = ∑ b ∈ Finset.range (n - m + 1),
      (n - 1).choose b * markedShapeCount k (n - b) m

/-- Realizability at exact length: each shape arc requires a stack of `σ`
arcs, and each short shape arc requires one additional interior vertex. -/
theorem_wanted realized_iff_minLength (k σ n s : ℕ) (hk : 2 ≤ k) (hσ : 1 ≤ σ)
    {a : Finset Arc} (ha : a ∈ shapes k (2 * s)) :
    (⟨2 * s, a⟩ : Diagram) ∈ realized k σ n ↔ 2 * σ * s + shortArcs a ≤ n

/-- Reidys–Wang Theorems 3.1 and 3.2. In (3.1) outer degree counts shape
arcs; the second variable marks short arcs. In (3.2) it counts all original
vertices, and the coefficient counts *distinct* shapes. The least positive
root, unique dominant singularity and ratio limits below are asserted in the
stated asymptotic ranges. -/
theorem_wanted reducedMatchingShapeEnumeration (k : ℕ) (hk : 2 ≤ k) :
    let F := ordinary (matchingCount k)
    let I := marked (markedShapeCount k)
    let z : PowerSeries (Polynomial ℚ) := X
    let x : PowerSeries ℚ := X
    I = (1 + z) * denomInv z marker * subst (inner z marker) F ∧
    PowerSeries.map (Polynomial.evalRingHom 1) I = ordinary (shapeCount k) ∧
    ordinary (shapeCount k) = subst (x * (1 + x)⁻¹) F ∧
    (k ≤ 9 → IsLeast {r : ℝ | 0 < r ∧ r / (1 + r) = rho k ^ 2} (mu k) ∧
      UniqueDominant (ordinary (shapeCount k)) (mu k) ∧
      HasShapeAsymptotic (shapeCount k) k (mu k)) ∧
    ∀ σ : ℕ, 1 ≤ σ →
      let t := x ^ (2 * σ)
      ordinary (realizedCount k σ) =
        (1 - x)⁻¹ * (1 + t) * denomInv t x * subst (inner t x) F ∧
      (k ≤ 9 → σ ≤ 10 → ∃ ζ : ℝ, IsLeast (lengthRoots k σ) ζ ∧
        UniqueDominant (ordinary (realizedCount k σ)) ζ ∧
        HasShapeAsymptotic (realizedCount k σ) k ζ)

end ReducedMatchingShape
