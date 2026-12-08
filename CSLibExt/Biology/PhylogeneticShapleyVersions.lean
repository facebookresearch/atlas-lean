/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthTree
public import MathlibExt.GameTheory.ShapleyValueFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum


/-! # Versions of the phylogenetic Shapley value can differ arbitrarily

Rooted and unrooted diversity games, their Shapley values, and a positive four-taxon
family whose rooted-minus-modified value diverges while its unrooted-minus-modified
value tends to zero.

Source: Kristina Wicke and Mareike Fischer, "Comparing the rankings obtained from two
biodiversity indices: the Fair Proportion Index and the Shapley Value", Journal of
Theoretical Biology 430 (2017), 207–214, https://doi.org/10.1016/j.jtbi.2017.07.010;
https://arxiv.org/abs/1507.08620v4, Definitions 1, 3, 4, 5 and the Remark after Example 5
(Figure 2).
-/

@[expose] public section

namespace WantedExt.Biology.PhylogeneticShapleyVersionsWanted

open Cslib.Bioinformatics.Phylogenetics
open MathlibExt.GameTheory.ShapleyValue
open scoped BigOperators Topology

/-- The leaf labels, retaining repetitions so that distinctness can be required. -/
def leafLabels : BranchLengthTree (Fin 4) → List (Fin 4)
  | .leaf a => [a]
  | .node _ l _ r => leafLabels l ++ leafLabels r

/-- **Well-formed four-taxon tree.** Exactly the four taxa, each occurring at one leaf. -/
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
An edge counts precisely when a coalition member descends from it and another coalition
member does not; singleton diversity is zero. -/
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

private def fourTaxonTree (a b : ℝ) : BranchLengthTree (Fin 4) :=
  .node b (.node a (.leaf 0) b (.leaf 1)) b (.node b (.leaf 2) b (.leaf 3))

private theorem coalitions :
    (Finset.univ : Finset (Finset (Fin 4))).filter (fun S => (0 : Fin 4) ∈ S) =
      {{0}, {0, 1}, {0, 2}, {0, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 1, 2, 3}} := by
  decide

private theorem modifiedCoalitions :
    (Finset.univ : Finset (Finset (Fin 4))).filter
        (fun S => (0 : Fin 4) ∈ S ∧ 2 ≤ S.card) =
      {{0, 1}, {0, 2}, {0, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 1, 2, 3}} := by
  decide

private theorem values (a b : ℝ) :
    rootedShapley (fourTaxonTree a b) 0 = a + b / 2 ∧
      modifiedRootedShapley (fourTaxonTree a b) 0 = 3 * a / 4 + b / 4 ∧
      unrootedShapley (fourTaxonTree a b) 0 = 3 * a / 4 + 3 * b / 4 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rw [rootedShapley, shapleyFormula_apply, coalitions]
    repeat rw [Finset.sum_insert (by decide)]
    norm_num [fourTaxonTree, rootedGame, edgeCuts, leafLabels, shapleyWeight,
      Nat.factorial, Finset.sum_insert, and_or_left, or_and_right, exists_or]
    ring
  · unfold modifiedRootedShapley
    rw [modifiedCoalitions]
    repeat rw [Finset.sum_insert (by decide)]
    norm_num [fourTaxonTree, rootedGame, edgeCuts, leafLabels, shapleyWeight,
      Nat.factorial, Finset.sum_insert, and_or_left, or_and_right, exists_or]
    ring
  · rw [unrootedShapley, shapleyFormula_apply, coalitions]
    repeat rw [Finset.sum_insert (by decide)]
    norm_num [fourTaxonTree, unrootedGame, edgeCuts, leafLabels, shapleyWeight,
      Nat.factorial, Finset.sum_insert, and_or_left, or_and_right, exists_or]
    ring

private theorem family_spec (ε : ℝ) (hε : 0 < ε) :
    WellFormed (fourTaxonTree (1 / ε) ε) ∧ (fourTaxonTree (1 / ε) ε).LengthsPos ∧
      rootedShapley (fourTaxonTree (1 / ε) ε) 0 -
          modifiedRootedShapley (fourTaxonTree (1 / ε) ε) 0 = 1 / (4 * ε) + ε / 4 ∧
      unrootedShapley (fourTaxonTree (1 / ε) ε) 0 -
          modifiedRootedShapley (fourTaxonTree (1 / ε) ε) 0 = ε / 2 := by
  have hw : WellFormed (fourTaxonTree (1 / ε) ε) := by
    change ([0, 1, 2, 3] : List (Fin 4)).Nodup ∧
      ({0, 1, 2, 3} : Finset (Fin 4)) = Finset.univ
    decide
  have hp : (fourTaxonTree (1 / ε) ε).LengthsPos := by
    simp [fourTaxonTree, BranchLengthTree.LengthsPos, hε]
  obtain ⟨hr, hm, hu⟩ := values (1 / ε) ε
  refine ⟨hw, hp, ?_, ?_⟩
  · rw [hr, hm]
    field_simp [hε.ne']
    ring
  · rw [hu, hm]
    ring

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
public theorem exists_four_taxon_shapley_versions_family :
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
    := by
  refine ⟨fun ε => fourTaxonTree (1 / ε) ε, 0, family_spec, ?_, ?_⟩
  · have hid : Filter.Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      continuous_id.continuousWithinAt.tendsto
    have hinv := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 4)
    have hlim : Filter.Tendsto (fun ε : ℝ => 1 / (4 * ε) + ε / 4)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
      simpa only [one_div, mul_inv_rev, mul_comm] using hinv.atTop_add (hid.div_const 4)
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (family_spec ε hε).2.2.1.symm
  · have hid : Filter.Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      continuous_id.continuousWithinAt.tendsto
    have hlim : Filter.Tendsto (fun ε : ℝ => ε / 2)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa using hid.div_const 2
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (family_spec ε hε).2.2.2.symm

end WantedExt.Biology.PhylogeneticShapleyVersionsWanted
