/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthTree
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Felsenstein's phylogenetically independent contrasts

A continuous character evolves along the branches of a known rooted binary tree with branch
lengths (`Cslib.Bioinformatics.Phylogenetics.BranchLengthTree`) by independent Brownian
motions with rate `σ²`, starting from a value `μ` at the root. Felsenstein (1985) computes one
contrast per internal node by pruning: at a node whose two children carry the values
`X̂₁, X̂₂` at effective branch lengths `v₁, v₂`, the standardized contrast is
`(X̂₁ - X̂₂) / √(v₁ + v₂)`; the node then carries the weighted average
`(v₂ X̂₁ + v₁ X̂₂) / (v₁ + v₂)`, and the branch above it is lengthened by `v₁ v₂ / (v₁ + v₂)`.
He showed that the contrasts are independent normal variables with mean `0` and variance `σ²`.

Leaf values are numbered from left to right, the leaves of the left subtree of a node first.

## Main definitions

* `leafCount`, `internalCount`: the numbers of leaves and of internal nodes.
* `centeredLeafLaw`, `leafLaw`: the law of the leaf values under Brownian motion on the tree.
* `extraLength`, `rootEstimate`, `contrasts`: Felsenstein's pruning recursion.

## Main statements

* `map_contrasts_leafLaw`: the contrasts are independent `N(0, σ²)` variables.

## References

* J. Felsenstein, *Phylogenies and the comparative method*, Amer. Nat. 125 (1985), 1–15,
  https://doi.org/10.1086/284325.
* T. Garland and A. R. Ives, *Using the past to predict the present: confidence intervals for
  regression equations in phylogenetic comparative methods*, Amer. Nat. 155 (2000), 346–364.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WantedExt.Biology.PhylogeneticComparativeMethodsWanted

open Cslib.Bioinformatics.Phylogenetics (BranchLengthTree)

variable {Lf : Type*}

/-- The number of leaves of a rooted binary tree. -/
def leafCount : BranchLengthTree Lf → ℕ
  | .leaf _ => 1
  | .node _ l _ r => leafCount l + leafCount r

/-- The number of internal nodes of a rooted binary tree. -/
def internalCount : BranchLengthTree Lf → ℕ
  | .leaf _ => 0
  | .node _ l _ r => internalCount l + internalCount r + 1

/-- The law of the leaf values of `T`, numbered from left to right, minus the value at the root
of `T`, when a character evolves along every branch by an independent Brownian motion with
rate `σ²`: the branch of length `a` from a node to a child adds to the value at the node an
independent normal increment with mean `0` and variance `σ² a`. Lengths enter through
`Real.toNNReal`, the identity on positive lengths. -/
noncomputable def centeredLeafLaw (σ2 : ℝ≥0) :
    (T : BranchLengthTree Lf) → Measure (Fin (leafCount T) → ℝ)
  | .leaf _ => Measure.dirac 0
  | .node a l b r =>
      (((gaussianReal 0 (σ2 * a.toNNReal)).prod (centeredLeafLaw σ2 l)).prod
        ((gaussianReal 0 (σ2 * b.toNNReal)).prod (centeredLeafLaw σ2 r))).map
        fun p => Fin.append (fun i => p.1.1 + p.1.2 i) (fun i => p.2.1 + p.2.2 i)

/-- The law of the leaf values of `T`, numbered from left to right, when a character evolves
along every branch by an independent Brownian motion with rate `σ²` starting from the value
`μ` at the root. -/
noncomputable def leafLaw (σ2 : ℝ≥0) (μ : ℝ) (T : BranchLengthTree Lf) :
    Measure (Fin (leafCount T) → ℝ) :=
  (centeredLeafLaw σ2 T).map fun x i => μ + x i

/-- Felsenstein's lengthening of the branch above the root of `T` (step (4) of his algorithm):
`0` at a leaf, and `v₁ v₂ / (v₁ + v₂)` at a node whose children lie at the effective branch
lengths `v₁ = a + extraLength l` and `v₂ = b + extraLength r`. -/
noncomputable def extraLength : BranchLengthTree Lf → ℝ
  | .leaf _ => 0
  | .node a l b r =>
      (a + extraLength l) * (b + extraLength r) / (a + extraLength l + (b + extraLength r))

/-- Felsenstein's value at the root of `T` computed from the leaf values `x` (step (3) and
equation (3) of his algorithm): the leaf value at a leaf, and at a node the average of the
values `X̂₁, X̂₂` of its children weighted by the inverses of their effective branch lengths
`v₁ = a + extraLength l` and `v₂ = b + extraLength r`, that is
`(v₂ X̂₁ + v₁ X̂₂) / (v₁ + v₂)`. -/
noncomputable def rootEstimate : (T : BranchLengthTree Lf) → (Fin (leafCount T) → ℝ) → ℝ
  | .leaf _, x => x ⟨0, Nat.zero_lt_one⟩
  | .node a l b r, x =>
      let x₁ : Fin (leafCount l) → ℝ := fun i => x (Fin.castAdd (leafCount r) i)
      let x₂ : Fin (leafCount r) → ℝ := fun i => x (Fin.natAdd (leafCount l) i)
      let v₁ := a + extraLength l
      let v₂ := b + extraLength r
      (v₂ * rootEstimate l x₁ + v₁ * rootEstimate r x₂) / (v₁ + v₂)

/-- Felsenstein's standardized contrasts of the leaf values `x` on `T`, one per internal node,
in postorder: those of the left subtree, then those of the right subtree, then that of the
root. At a node whose children carry the values `X̂₁, X̂₂` (`rootEstimate`) at the effective
branch lengths `v₁ = a + extraLength l` and `v₂ = b + extraLength r`, the contrast is
`(X̂₁ - X̂₂) / √(v₁ + v₂)`. -/
noncomputable def contrasts :
    (T : BranchLengthTree Lf) → (Fin (leafCount T) → ℝ) → Fin (internalCount T) → ℝ
  | .leaf _, _ => fun _ => 0
  | .node a l b r, x =>
      let x₁ : Fin (leafCount l) → ℝ := fun i => x (Fin.castAdd (leafCount r) i)
      let x₂ : Fin (leafCount r) → ℝ := fun i => x (Fin.natAdd (leafCount l) i)
      let v₁ := a + extraLength l
      let v₂ := b + extraLength r
      Fin.append (Fin.append (contrasts l x₁) (contrasts r x₂)) fun _ : Fin 1 =>
        (rootEstimate l x₁ - rootEstimate r x₂) / Real.sqrt (v₁ + v₂)

/-- **Felsenstein's phylogenetically independent contrasts.** Let `T` be a rooted binary tree
whose branch lengths are all positive, and let a continuous character evolve along its
branches by independent Brownian motions with rate `σ²`, starting from the value `μ` at the
root, so that the leaf values have law `leafLaw σ² μ T`. Then Felsenstein's standardized
contrasts (`contrasts T`), one per internal node, are independent normal variables with mean
`0` and variance `σ²`: their joint law is the product over the internal nodes of
`N(0, σ²)`. The source takes `σ² > 0`; the statement also covers `σ² = 0`.

Source: J. Felsenstein, *Phylogenies and the comparative method*, Amer. Nat. 125 (1985),
1–15, pp. 8–10, steps (1)–(4) and equation (3), https://doi.org/10.1086/284325. -/
theorem_wanted map_contrasts_leafLaw (T : BranchLengthTree Lf) (hT : T.LengthsPos)
    (σ2 : ℝ≥0) (μ : ℝ) :
    (leafLaw σ2 μ T).map (contrasts T) =
      Measure.pi fun _ : Fin (internalCount T) => gaussianReal 0 σ2

end WantedExt.Biology.PhylogeneticComparativeMethodsWanted
