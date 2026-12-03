/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.Assumptions

/-!
# The number of near-optimal cells at a given depth

For a hierarchical partition `P` of `X`, a function `f : X → ℝ` and `δ : ℕ → ℝ`, the cells of
depth `h` whose center `x_{h,i}` satisfies `f(x_{h,i}) + δ(h) ≥ f*` are near-optimal, where
`f* = ⨆ y, f y` as in `epsilonOptimalSet`. When the cells are well shaped for a semi-metric `ℓ` and
`δ` with constant `ν`, and `d` and `C` satisfy the `ν`-near-optimality condition up to `δ(0)` for
`f`, there are at most `C δ(h)^{-d}` of them at every depth `h` with `0 < δ(h) ≤ δ(0)`. The
analysis of DOO and SOO counts the nodes they expand with this bound.

## Main statements

* `HierarchicalPartition.card_nearOptimalCells_le`: for a depth `h` with `0 < δ h ≤ δ 0`, the
  number of near-optimal cells of depth `h` is at most `C * δ h ^ (-d)`.
* `HierarchicalPartition.card_nearOptimalCells_le_of_isMaxOn`: the same, for a depth `h` with
  `0 < δ h ≤ δ 0`, with `f*` the value `f x₀` at a maximizer `x₀`.

## Implementation notes

The value `f*` is `⨆ y, f y`, the supremum of `ℝ` as a conditionally complete lattice, as in
`epsilonOptimalSet`: it is `f x₀` when `f` attains its maximum at `x₀` (`iSup_eq_of_isMaxOn`), the
least upper bound of the values of `f` when they are bounded above, and `0` when they are not. The
bound is written `C * Real.rpow (δ h) (-d)`, which is `C * δ h ^ (-d)`.

## References

* R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its
  smoothness*, Advances in Neural Information Processing Systems 24 (NeurIPS 2011), Lemma 1.
* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning 7(1), 2014, 1–129,
  Section 3.3.1, Lemma 3.1.
-/

@[expose] public section

open Set

namespace Cslib.MachineLearning.OptimisticOptimization

namespace HierarchicalPartition

variable {X : Type*} {K : ℕ}

/-- **Number of near-optimal cells at a given depth.** Let `P` be a hierarchical partition of `X`
with branching factor `K`, `ℓ` a semi-metric on `X`, `f : X → ℝ` a function and
`f* = ⨆ y, f y`, the supremum of `ℝ` as a conditionally complete lattice, as in
`epsilonOptimalSet`: it is the maximum of `f` when `f` attains it (`iSup_eq_of_isMaxOn`), the least
upper bound of the values of `f` when they are bounded above, and `0` when they are not. Let
`δ : ℕ → ℝ`, and let `ν`, `d` and `C` be real numbers such that the cells are well shaped for `ℓ`
and `δ` with constant `ν` (`P.WellShaped ℓ δ ν`) and `d` and `C` satisfy the `ν`-near-optimality
condition up to `δ 0` for `f` (`NearOptimalityCondition ℓ f ν (δ 0) d C`). For a depth `h` with
`0 < δ h` and `δ h ≤ δ 0`, let `I_h = {i : Fin (K ^ h) | f (P.center h i) + δ h ≥ f*}`. Then
`|I_h| ≤ C * δ h ^ (-d)`, with `|I_h|` (`Finset.card`) compared as a real number and
`δ h ^ (-d)` a real power (`Real.rpow`).

In particular, the bound holds at every depth `h` when `f` attains its maximum, `δ h > 0` and
`δ (h + 1) ≤ δ h` for every `h`, which give `0 < δ h` and `δ h ≤ δ 0`, and `ν > 0`, `d ≥ 0` and
`C > 0`. -/
theorem card_nearOptimalCells_le (P : HierarchicalPartition X K) (ℓ : SemiMetric X) (f : X → ℝ)
    {δ : ℕ → ℝ} {ν d C : ℝ} (hshape : P.WellShaped ℓ δ ν)
    (hcond : NearOptimalityCondition ℓ f ν (δ 0) d C) {h : ℕ} (hδ : 0 < δ h) (hδ₀ : δ h ≤ δ 0) :
    ((Finset.univ.filter fun i : Fin (K ^ h) ↦ (⨆ y, f y) ≤ f (P.center h i) + δ h).card : ℝ) ≤
      C * Real.rpow (δ h) (-d) := by
  set I := Finset.univ.filter fun i : Fin (K ^ h) ↦ (⨆ y, f y) ≤ f (P.center h i) + δ h
  classical
  -- Two indices whose centers are equal are equal: each center lies in its own cell, and a point
  -- lies in exactly one cell of depth `h`.
  have hinj : InjOn (P.center h) I := fun i _ j _ hij ↦
    (P.existsUnique_mem_cell h (P.center h i)).unique (P.center_mem h i) (hij ▸ P.center_mem h j)
  let S := I.image (P.center h)
  have hcard : I.card ≤ S.card :=
    Finset.card_le_card_of_injOn (P.center h) (fun i hi ↦ Finset.mem_image_of_mem _ hi) hinj
  -- By the definition of `I`, the centers of its cells are `δ h`-optimal.
  have hS : (S : Set X) ⊆ epsilonOptimalSet f (δ h) := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [mem_epsilonOptimalSet]
    linarith [(Finset.mem_filter.1 hi).2]
  -- As the cells are well shaped (`hshape`), the balls of radius `ν * δ h` about these centers lie
  -- in their cells, and the cells of depth `h` are pairwise disjoint, so the balls are too.
  have hdisj : (S : Set X).PairwiseDisjoint fun x ↦ ℓ.ball x (ν * δ h) := by
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    refine Set.disjoint_left.2 fun z hzi hzj ↦ hxy ?_
    rw [(P.existsUnique_mem_cell h z).unique (hshape h i hzi) (hshape h j hzj)]
  calc (I.card : ℝ) ≤ S.card := by exact_mod_cast hcard
    _ ≤ C * δ h ^ (-d) := hcond (δ h) hδ hδ₀ S hS hdisj

/- Under the hypotheses of `card_nearOptimalCells_le`, and for a maximizer `x₀` of `f`
(`IsMaxOn f univ x₀`), the same bound with `f*` the value `f x₀`. -/
theorem card_nearOptimalCells_le_of_isMaxOn (P : HierarchicalPartition X K) (ℓ : SemiMetric X)
    {f : X → ℝ} {x₀ : X} (hx₀ : IsMaxOn f univ x₀) {δ : ℕ → ℝ} {ν d C : ℝ}
    (hshape : P.WellShaped ℓ δ ν) (hcond : NearOptimalityCondition ℓ f ν (δ 0) d C) {h : ℕ}
    (hδ : 0 < δ h) (hδ₀ : δ h ≤ δ 0) :
    ((Finset.univ.filter fun i : Fin (K ^ h) ↦ f x₀ ≤ f (P.center h i) + δ h).card : ℝ) ≤
      C * Real.rpow (δ h) (-d) := by
  have := P.card_nearOptimalCells_le ℓ f hshape hcond hδ hδ₀
  rwa [iSup_eq_of_isMaxOn hx₀] at this

end HierarchicalPartition

end Cslib.MachineLearning.OptimisticOptimization
