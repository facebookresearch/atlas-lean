/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.HierarchicalPartition
public import MathlibExt.Topology.MetricSpace.SemiMetric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Order.Filter.Extr

/-!
# The assumptions of deterministic optimistic optimization

The loss bounds of the algorithms DOO and SOO hold for a function `f : X → ℝ`, a semi-metric
`ℓ` on `X` and a hierarchical partition `P` of `X` under assumptions on them: a function `δ`
bounds the diameters of the cells of `P`, the cells are well shaped for `ℓ` and `δ`, `f` is
locally smooth around a maximizer with respect to `ℓ`, and `f` satisfies a near-optimality
condition, which defines its near-optimality dimension when a smallest exponent exists.

## Main definitions

* `HierarchicalPartition.BoundsDiameters P ℓ δ`: `δ` is positive and nonincreasing, and
  `ℓ (P.center h i) x ≤ δ h` for every node `(h, i)` and every `x ∈ P.cell h i`.
* `HierarchicalPartition.WellShaped P ℓ δ ν`: every cell contains the open ball of radius
  `ν * δ h` centered at its center.
* `IsLocallySmoothAroundMax ℓ f`: some `x*` maximizes `f` and `f x* - f x ≤ ℓ x x*` for all `x`.
* `epsilonOptimalSet f ε`: the `ε`-optimal points, `{x | f x ≥ f* - ε}`, with `f* = ⨆ y, f y`.
* `NearOptimalityCondition ℓ f η ε₀ d C`: for `0 < ε ≤ ε₀`, every finite set of `ε`-optimal
  points whose open balls of radius `η * ε` are pairwise disjoint has at most `C * ε ^ (-d)`
  elements.
* `IsNearOptimalityDimension ℓ f η d`: `d` is the smallest `d ≥ 0` for which some `ε₀ > 0` and
  `C > 0` satisfy the condition.

## Conventions

The definitions take their parameters without the positivity hypotheses of the sources
(`δ h > 0` and `ν > 0` for well-shaped cells; `ε > 0` for the set of `ε`-optimal points; `η > 0`,
`ε₀ > 0`, `d ≥ 0` and `C > 0` for the near-optimality condition) and without the hypothesis that
`f` attains its maximum: they are stated for all values, as an extension, and each docstring says
so. The maximum `f*` is `⨆ y, f y`, the supremum of `ℝ` as a conditionally complete lattice, as in
`loss`: it is `f x₀` when `f` attains its maximum at `x₀`, that is `IsMaxOn f univ x₀`
(`iSup_eq_of_isMaxOn`).

## References

* R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its
  smoothness*, Advances in Neural Information Processing Systems 24 (NeurIPS 2011),
  Assumptions 2–4 and Definition 1.
* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning 7(1), 2014, 1–129,
  Section 3.2.2, Assumptions 2–4, and Section 3.3.1, Definition 3.1 and Remark 3.3.
-/

@[expose] public section

open Set

namespace Cslib.MachineLearning.OptimisticOptimization

variable {X : Type*} {K : ℕ}

namespace HierarchicalPartition

variable (P : HierarchicalPartition X K) (ℓ : SemiMetric X)

/-- **Bounded diameters of the cells.** For a hierarchical partition `P` of `X` and a semi-metric
`ℓ` on `X`, a function `δ : ℕ → ℝ` bounds the diameters of the cells if `0 < δ h` and
`δ (h + 1) ≤ δ h` for every `h : ℕ`, and `ℓ (P.center h i) x ≤ δ h` for every node `(h, i)` and
every `x ∈ P.cell h i`. -/
def BoundsDiameters (δ : ℕ → ℝ) : Prop :=
  (∀ h, 0 < δ h) ∧ (∀ h, δ (h + 1) ≤ δ h) ∧
    ∀ h (i : Fin (K ^ h)), ∀ x ∈ P.cell h i, ℓ (P.center h i) x ≤ δ h

/-- **Well-shaped cells.** For a hierarchical partition `P` of `X`, a semi-metric `ℓ` on `X`, a
function `δ : ℕ → ℝ` and a constant `ν`, the cells are well shaped for `ℓ` and `δ` with constant
`ν` if every cell contains the open ball of radius `ν * δ h` centered at its center:
`ℓ.ball (P.center h i) (ν * δ h) ⊆ P.cell h i` for every node `(h, i)`.

Well-shaped cells are defined for a function `δ` with `δ h > 0` for every `h` and a constant
`ν > 0`; this definition is stated for every `δ` and `ν`, as an extension. -/
def WellShaped (δ : ℕ → ℝ) (ν : ℝ) : Prop :=
  ∀ h (i : Fin (K ^ h)), ℓ.ball (P.center h i) (ν * δ h) ⊆ P.cell h i

end HierarchicalPartition

/-- **Local smoothness around a maximizer.** For a semi-metric `ℓ` on `X`, a function
`f : X → ℝ` is locally smooth around a maximizer with respect to `ℓ` if there is a point
`x* : X` such that, for every `x : X`, `f x ≤ f x*` and `f x* - f x ≤ ℓ x x*`. -/
def IsLocallySmoothAroundMax (ℓ : SemiMetric X) (f : X → ℝ) : Prop :=
  ∃ xstar, ∀ x, f x ≤ f xstar ∧ f xstar - f x ≤ ℓ x xstar

/-- **Set of ε-optimal points.** For a function `f : X → ℝ` that attains its maximum `f*` and
`ε > 0`, the set of `ε`-optimal points of `f` is `{x | f x ≥ f* - ε}`. Here `f*` is
`⨆ y, f y`, which is `f x₀` when `f` attains its maximum at `x₀` (`iSup_eq_of_isMaxOn`).

The set of `ε`-optimal points is defined for a function that attains its maximum and for
`ε > 0`; this definition is stated for every `f` and every `ε : ℝ`, as an extension, with
`⨆ y, f y` the supremum of `ℝ` as a conditionally complete lattice, which is `0` when `f` is not
bounded above. -/
def epsilonOptimalSet (f : X → ℝ) (ε : ℝ) : Set X := {x | (⨆ y, f y) - ε ≤ f x}

/-- **Near-optimality condition.** For a semi-metric `ℓ` on `X`, a function `f : X → ℝ` and real
numbers `η`, `ε₀`, `d` and `C`, `d` and `C` satisfy the `η`-near-optimality condition up to `ε₀`
for `f` if, for every `ε` with `0 < ε ≤ ε₀`, every finite set `S ⊆ epsilonOptimalSet f ε` whose
open balls `ℓ.ball x (η * ε)`, `x ∈ S`, are pairwise disjoint has at most `C * ε ^ (-d)`
elements: `(S.card : ℝ) ≤ C * ε ^ (-d)`, with `ε ^ (-d)` a real power and the number of elements
compared as a real number.

The condition is defined for a function that attains its maximum and for `η > 0`, `ε₀ > 0`,
`d ≥ 0` and `C > 0`; this definition is stated for every `f`, `η`, `ε₀`, `d` and `C`, as an
extension, and none of these hypotheses is part of it. -/
def NearOptimalityCondition (ℓ : SemiMetric X) (f : X → ℝ) (η ε₀ d C : ℝ) : Prop :=
  ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ S : Finset X, (S : Set X) ⊆ epsilonOptimalSet f ε →
    (S : Set X).PairwiseDisjoint (fun x ↦ ℓ.ball x (η * ε)) → (S.card : ℝ) ≤ C * ε ^ (-d)

/-- **Near-optimality dimension.** For a semi-metric `ℓ` on `X`, a function `f : X → ℝ` and a
real number `η`, the `η`-near-optimality dimension of `f` is defined when the set of real numbers
`d ≥ 0` for which some `ε₀ > 0` and `C > 0` satisfy the `η`-near-optimality condition up to `ε₀`
(`NearOptimalityCondition ℓ f η ε₀ d C`) has a smallest element, and it is then that smallest
element. `IsNearOptimalityDimension ℓ f η d`: that set has the smallest element `d`.

The dimension is defined for a function that attains its maximum and for `η > 0`; this definition
is stated for every `f` and `η`, as an extension. -/
def IsNearOptimalityDimension (ℓ : SemiMetric X) (f : X → ℝ) (η d : ℝ) : Prop :=
  IsLeast {d | 0 ≤ d ∧ ∃ ε₀ > 0, ∃ C > 0, NearOptimalityCondition ℓ f η ε₀ d C} d

theorem mem_epsilonOptimalSet {f : X → ℝ} {ε : ℝ} {x : X} :
    x ∈ epsilonOptimalSet f ε ↔ (⨆ y, f y) - ε ≤ f x := Iff.rfl

theorem iSup_eq_of_isMaxOn {f : X → ℝ} {x₀ : X} (hx₀ : IsMaxOn f univ x₀) :
    (⨆ y, f y) = f x₀ :=
  have : Nonempty X := ⟨x₀⟩
  have h : ∀ y, f y ≤ f x₀ := isMaxOn_univ_iff.1 hx₀
  le_antisymm (ciSup_le h) (le_ciSup ⟨f x₀, forall_mem_range.2 h⟩ x₀)

theorem mem_epsilonOptimalSet_of_isMaxOn {f : X → ℝ} {x₀ : X} (hx₀ : IsMaxOn f univ x₀)
    {ε : ℝ} {x : X} : x ∈ epsilonOptimalSet f ε ↔ f x₀ - ε ≤ f x := by
  rw [mem_epsilonOptimalSet, iSup_eq_of_isMaxOn hx₀]

theorem IsLocallySmoothAroundMax.exists_max {ℓ : SemiMetric X} {f : X → ℝ}
    (hf : IsLocallySmoothAroundMax ℓ f) : ∃ x₀, IsMaxOn f univ x₀ :=
  hf.imp fun _ h ↦ isMaxOn_univ_iff.2 fun y ↦ (h y).1

theorem NearOptimalityCondition.mono {ℓ : SemiMetric X} {f : X → ℝ} {η ε₀ ε₁ d C : ℝ}
    (h : NearOptimalityCondition ℓ f η ε₀ d C) (h₁ : ε₁ ≤ ε₀) :
    NearOptimalityCondition ℓ f η ε₁ d C :=
  fun ε hε hε₁ ↦ h ε hε (hε₁.trans h₁)

theorem IsNearOptimalityDimension.unique {ℓ : SemiMetric X} {f : X → ℝ} {η d d' : ℝ}
    (h : IsNearOptimalityDimension ℓ f η d) (h' : IsNearOptimalityDimension ℓ f η d') : d = d' :=
  IsLeast.unique h h'

end Cslib.MachineLearning.OptimisticOptimization
