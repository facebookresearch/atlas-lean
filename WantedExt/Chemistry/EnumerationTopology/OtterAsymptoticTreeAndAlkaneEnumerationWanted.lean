/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.EnumerationTopology.AlkaneTrees
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Otter's asymptotic enumeration of trees and alkanes -/

@[expose] public section

namespace WantedExt.Chemistry.EnumerationTopology

open Domains.Chemistry.EnumerationTopology

/-- `r n`: isomorphism classes of unlabeled rooted trees with `n` vertices (root-preserving
isomorphisms). -/
noncomputable def rootedTreeCount (n : ℕ) : ℕ :=
  Nat.card (Quot fun p q : {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree} =>
    ∃ e : SimpleGraph.Iso p.1.1 q.1.1, e p.1.2 = q.1.2)

/-- `t n`: isomorphism classes of unlabeled (unrooted) trees with `n` vertices. -/
noncomputable def treeCount (n : ℕ) : ℕ :=
  Nat.card (Quot fun G H : {G : SimpleGraph (Fin n) // G.IsTree} =>
    Nonempty (SimpleGraph.Iso G.1 H.1))

/-- The real generating function `x ↦ ∑' n, c n * x ^ n`. -/
noncomputable def seriesVal (c : ℕ → ℕ) (x : ℝ) : ℝ := ∑' n, (c n : ℝ) * x ^ n

/-- `∑ c n xⁿ` has radius of convergence `ρ`: it converges absolutely for `|x| < ρ` and
diverges for `|x| > ρ`. -/
def HasRadius (c : ℕ → ℕ) (ρ : ℝ) : Prop :=
  (∀ x : ℝ, |x| < ρ → Summable fun n => (c n : ℝ) * |x| ^ n) ∧
    ∀ x : ℝ, ρ < |x| → ¬ Summable fun n => (c n : ℝ) * x ^ n

/-- Square-root singularity at `ρ`: near `ρ` from the left, the sum equals
`g x - h x * √(1 - x / ρ)` with `g`, `h` real-analytic at `ρ` and `h ρ ≠ 0`. -/
def HasSqrtSingularity (c : ℕ → ℕ) (ρ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ g h : ℝ → ℝ, AnalyticAt ℝ g ρ ∧ AnalyticAt ℝ h ρ ∧ h ρ ≠ 0 ∧
    ∀ x : ℝ, ρ - δ < x → x < ρ → seriesVal c x = g x - h x * Real.sqrt (1 - x / ρ)

/-- Otter: (1) `t = r - ½(r² - r(x²))` formally, and `r(x) = x exp(∑_{k ≥ 1} r(xᵏ)/k)` on the
disk of convergence; (2) `r` has radius `ρ = 1/α`, `r(ρ) = 1`, a square-root singularity at `ρ`,
`rₙ ∼ b αⁿ n^{-3/2}` and `tₙ ∼ 2π b³ αⁿ n^{-5/2}`, `α = 2.95576528565…`, `b = 0.43992401257…`;
(3) the alkyl-radical series `A` has radius `1/β` with a square-root singularity, and
`aₙ ∼ b₄ βⁿ n^{-3/2}`, `t⁽⁴⁾ₙ ∼ c₄ βⁿ n^{-5/2}`, `β = 2.81546…`.

Sources: R. Otter, *The Number of Trees*, Ann. of Math. 49 (1948), 583–599,
https://doi.org/10.2307/1969046; G. Pólya and R. C. Read, *Combinatorial Enumeration of Groups,
Graphs, and Chemical Compounds*, Springer, 1987, https://doi.org/10.1007/978-1-4612-4664-0. -/
public theorem_wanted otter_asymptotic_tree_and_alkane_enumeration :
    let r : ℕ → ℚ := fun n => (rootedTreeCount n : ℚ)
    2 * PowerSeries.mk (fun n => (treeCount n : ℚ)) =
      2 * PowerSeries.mk r - (PowerSeries.mk r ^ 2 - PowerSeries.mk (expandSeq 2 r)) ∧
    ∃ α b : ℝ, 2.95576528565 ≤ α ∧ α < 2.95576528566 ∧ 0.43992401257 ≤ b ∧ b < 0.43992401258 ∧
      HasRadius rootedTreeCount α⁻¹ ∧
      Summable (fun n => (rootedTreeCount n : ℝ) * α⁻¹ ^ n) ∧
      seriesVal rootedTreeCount α⁻¹ = 1 ∧ HasSqrtSingularity rootedTreeCount α⁻¹ ∧
      (∀ x : ℝ, |x| < α⁻¹ → seriesVal rootedTreeCount x =
        x * Real.exp (∑' k : ℕ, seriesVal rootedTreeCount (x ^ (k + 1)) / ((k : ℝ) + 1))) ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (rootedTreeCount n : ℝ))
        (fun n : ℕ => b * α ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (treeCount n : ℝ))
        (fun n : ℕ => 2 * Real.pi * b ^ 3 * α ^ n * (n : ℝ) ^ (-(5 / 2 : ℝ))) ∧
      ∃ β b₄ c₄ : ℝ, 2.81546 ≤ β ∧ β < 2.81547 ∧ 0 < b₄ ∧ 0 < c₄ ∧
        HasRadius alkylRadicalCount β⁻¹ ∧ HasSqrtSingularity alkylRadicalCount β⁻¹ ∧
        Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (alkylRadicalCount n : ℝ))
          (fun n : ℕ => b₄ * β ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
        Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (alkaneTreeCount n : ℝ))
          (fun n : ℕ => c₄ * β ^ n * (n : ℝ) ^ (-(5 / 2 : ℝ)))

end WantedExt.Chemistry.EnumerationTopology
