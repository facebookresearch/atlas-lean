/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthTree
public import MathlibExt.GameTheory.ShapleyValueFormula
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Versions of the phylogenetic Shapley value can differ arbitrarily -/

@[expose] public section

namespace WantedExt.Biology.PhylogeneticShapleyVersionsWanted

open Cslib.Bioinformatics.Phylogenetics
open MathlibExt.GameTheory.ShapleyValue
open scoped BigOperators Topology

/-- The leaf labels, retaining repetitions so that distinctness can be required. -/
def leafLabels : BranchLengthTree (Fin 4) → List (Fin 4)
  | .leaf a => [a]
  | .node _ l _ r => leafLabels l ++ leafLabels r

/-- Exactly the four taxa, each occurring at one leaf. -/
def WellFormed (T : BranchLengthTree (Fin 4)) : Prop :=
  (leafLabels T).Nodup ∧ (leafLabels T).toFinset = Finset.univ

/-- Each edge's length and its descendant taxa, with no edge above the root. -/
def edgeCuts : BranchLengthTree (Fin 4) → List (ℝ × Finset (Fin 4))
  | .leaf _ => []
  | .node a l b r =>
      (a, (leafLabels l).toFinset) :: (b, (leafLabels r).toFinset) ::
        (edgeCuts l ++ edgeCuts r)

/-- Rooted phylogenetic diversity: the length of the union of root-to-coalition paths.
An edge belongs precisely when a coalition member descends from it. -/
noncomputable def rootedGame (T : BranchLengthTree (Fin 4)) : CoopGame (Fin 4) := by
  classical
  exact
    { charFun := fun S =>
        ((edgeCuts T).map fun e => if ∃ a ∈ S, a ∈ e.2 then e.1 else 0).sum
      empty := by simp }

/-- Unrooted phylogenetic diversity on the same tree after forgetting its root.
The minimal connecting subtree contains an edge precisely when the coalition meets both
sides of its cut. Suppressing the degree-two root preserves this sum; singleton diversity
is zero. -/
noncomputable def unrootedGame (T : BranchLengthTree (Fin 4)) : CoopGame (Fin 4) := by
  classical
  exact
    { charFun := fun S =>
        ((edgeCuts T).map fun e =>
          if (∃ a ∈ S, a ∈ e.2) ∧ (∃ b ∈ S, b ∉ e.2) then e.1 else 0).sum
      empty := by simp }

/-- The ordinary Shapley value of rooted phylogenetic diversity. -/
noncomputable def rootedShapley (T : BranchLengthTree (Fin 4)) (a : Fin 4) : ℝ :=
  shapleyFormula (rootedGame T) a

/-- The rooted Shapley sum restricted to coalitions containing `a` of size at least two,
with the original four-player weights. -/
noncomputable def modifiedRootedShapley (T : BranchLengthTree (Fin 4)) (a : Fin 4) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (fun S => a ∈ S ∧ 2 ≤ S.card),
    shapleyWeight 4 S.card *
      ((rootedGame T).charFun ↑S - (rootedGame T).charFun ↑(S.erase a))

/-- The unrooted Shapley value on a rooted tree is the ordinary Shapley value of its
unrooted phylogenetic-diversity game. -/
noncomputable def unrootedShapley (T : BranchLengthTree (Fin 4)) (a : Fin 4) : ℝ :=
  shapleyFormula (unrootedGame T) a

/-- There is a family of rooted binary phylogenetic trees on exactly four distinct taxa,
with every edge length positive for every positive parameter, and one fixed taxon whose
original-minus-modified rooted Shapley value is `1 / (4 * ε) + ε / 4`, tending to positive
infinity as `ε → 0⁺`, while its unrooted-minus-modified rooted Shapley value is `ε / 2`,
tending to zero. The games use root-to-leaf path unions for rooted diversity and the minimal
connecting subtree, with singleton diversity zero, for unrooted diversity.

Source: Kristina Wicke and Mareike Fischer, "Comparing the rankings obtained from two
biodiversity indices: the Fair Proportion Index and the Shapley Value", Journal of
Theoretical Biology 430 (2017), 207–214, https://doi.org/10.1016/j.jtbi.2017.07.010;
https://arxiv.org/abs/1507.08620v4, Definitions 1, 3, 4, 5 and the Remark after Example 5
(Figure 2). -/
public theorem_wanted exists_four_taxon_shapley_versions_family :
    ∃ (T : ℝ → BranchLengthTree (Fin 4)) (A : Fin 4),
      (∀ ε : ℝ, 0 < ε →
        WellFormed (T ε) ∧ (T ε).LengthsPos ∧
          rootedShapley (T ε) A - modifiedRootedShapley (T ε) A =
            1 / (4 * ε) + ε / 4 ∧
          unrootedShapley (T ε) A - modifiedRootedShapley (T ε) A = ε / 2) ∧
      Filter.Tendsto
        (fun ε => rootedShapley (T ε) A - modifiedRootedShapley (T ε) A)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
      Filter.Tendsto
        (fun ε => unrootedShapley (T ε) A - modifiedRootedShapley (T ε) A)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)

end WantedExt.Biology.PhylogeneticShapleyVersionsWanted
