/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.AncestralConfigurationLattice

/-!
# Tests for the lattice of root ancestral configurations

On Lappo and Rosenberg's examples: the labeled topology `(((a, b), c), (d, e))` of their Figure 3
has `6` root configurations, least element the five leaf lineages and greatest element the two
root children, and labeled histories such as `(f, g, h)` (here with the root last); the balanced
tree on eight leaves of their Figure 4 has `25` root configurations. Coalescence steps join
sibling lineages only. The boundary case of two leaves has a single root configuration; for a
single leaf the construction gives one empty configuration and one empty labeled history.
-/

@[expose] public section

namespace DomainsTest.Biology.PopulationGenetics.AncestralConfigurationLattice

open Domains.Biology.PopulationGenetics.AncestralConfiguration
open MathlibExt.Biology.Phylogenetics.TreeCount MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree

/-- The labeled topology `(((a, b), c), (d, e))` of Lappo and Rosenberg's Figure 3: `a, b, c, d,
e` are at the addresses `[0, 0, 0], [0, 0, 1], [0, 1], [1, 0], [1, 1]` (`false = 0`), and its
internal nodes `f, g, h` and the root at `[0, 0], [0], [1], []`. -/
abbrev fig3 : PlaneTree (Fin 5) :=
  .node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2)) (.node (.leaf 3) (.leaf 4))

/-- The balanced labeled topology on eight leaves of Lappo and Rosenberg's Figure 4. -/
abbrev fig4 : PlaneTree (Fin 8) :=
  .node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3)))
    (.node (.node (.leaf 4) (.leaf 5)) (.node (.leaf 6) (.leaf 7)))

/-- A cherry: two leaves. -/
abbrev cherry : PlaneTree (Fin 2) :=
  .node (.leaf 0) (.leaf 1)

example : leafNodes fig3 =
    {[false, false, false], [false, false, true], [false, true], [true, false], [true, true]} := by
  decide

example : internalNodes fig3 = {[], [false], [false, false], [true]} := by
  decide

/-- The least root configuration of Figure 3 is the configuration `{a, b, c, d, e}` of all leaf
lineages, and the greatest is the configuration `{g, h}` of the two root children. -/
example : (⊥ : RootConfig fig3).1 =
      {[false, false, false], [false, false, true], [false, true], [true, false], [true, true]} ∧
    (⊤ : RootConfig fig3).1 = {[false], [true]} := by
  obtain ⟨-, -, hbot, htop, -⟩ := rootConfig_lattice_maxChains_labeledHistories
    (.node (.node (.leaf (0 : Fin 5)) (.leaf 1)) (.leaf 2)) (.node (.leaf 3) (.leaf 4))
  exact ⟨hbot.trans (by decide), htop⟩

/-- Coalescing `a` and `b` into `f` is a coalescence step from `{a, b, c, d, e}` to
`{f, c, d, e}`. -/
example : CoalescenceStep fig3
    {[false, false, false], [false, false, true], [false, true], [true, false], [true, true]}
    {[false, false], [false, true], [true, false], [true, true]} := by
  decide

/-- Lineages that are not siblings do not coalesce: `b` and `c` cannot be joined. -/
example : ¬ CoalescenceStep fig3
    {[false, false, false], [false, false, true], [false, true], [true, false], [true, true]}
    {[false, false, false], [false], [true, false], [true, true]} := by
  decide

/-- Lower sets of a finite partial order, as finsets closed downwards. -/
noncomputable def lowerSetEquiv (P : Type*) [PartialOrder P] [Fintype P] [DecidableEq P] :
    LowerSet P ≃ {s : Finset P // ∀ a ∈ s, ∀ b, b ≤ a → b ∈ s} := by
  classical
  exact
  { toFun D := ⟨(D : Set P).toFinset, fun a ha b hba => by
      simpa using D.lower hba (by simpa using ha)⟩
    invFun s := ⟨(s.1 : Set P), fun a b hba ha => s.2 a ha b hba⟩
    left_inv D := by ext; simp
    right_inv s := Subtype.ext (Finset.ext fun a => by
      simp only [Set.mem_toFinset]
      exact Iff.rfl) }

/-- Figure 3 has `c(S) = 6` root configurations. -/
example : Nat.card (RootConfig fig3) = 6 := by
  rw [Nat.card_congr ((RootConfig.orderIso fig3).toEquiv.trans (lowerSetEquiv _)),
    Nat.card_eq_fintype_card]
  decide

/-- The balanced tree on eight leaves of Figure 4 has `c(S) = 25` root configurations. -/
example : Nat.card (RootConfig fig4) = 25 := by
  rw [Nat.card_congr ((RootConfig.orderIso fig4).toEquiv.trans (lowerSetEquiv _)),
    Nat.card_eq_fintype_card]
  decide

/-- Three labeled histories of Figure 3, as examples: `f, g, h`, `f, h, g` and `h, f, g`, followed
by the root; each node comes after its descendants. -/
example : [⟨[false, false], by decide⟩, ⟨[false], by decide⟩, ⟨[true], by decide⟩, ⟨[], by decide⟩]
      ∈ labeledHistories fig3 ∧
    [⟨[false, false], by decide⟩, ⟨[true], by decide⟩, ⟨[false], by decide⟩, ⟨[], by decide⟩]
      ∈ labeledHistories fig3 ∧
    [⟨[true], by decide⟩, ⟨[false, false], by decide⟩, ⟨[false], by decide⟩, ⟨[], by decide⟩]
      ∈ labeledHistories fig3 := by
  decide

/-- `g` before its descendant `f` is not a labeled history, and neither is a list missing the
root. -/
example : [⟨[false], by decide⟩, ⟨[false, false], by decide⟩, ⟨[true], by decide⟩, ⟨[], by decide⟩]
      ∉ labeledHistories fig3 ∧
    [⟨[false, false], by decide⟩, ⟨[false], by decide⟩, ⟨[true], by decide⟩]
      ∉ labeledHistories fig3 := by
  decide

/-- Boundary case: a cherry has a single root configuration, the two leaf lineages, which is both
the least and the greatest element. -/
example : (⊥ : RootConfig cherry) = ⊤ := by
  obtain ⟨-, -, hbot, htop, -⟩ :=
    rootConfig_lattice_maxChains_labeledHistories (.leaf (0 : Fin 2)) (.leaf 1)
  exact RootConfig.ext (hbot.trans (htop.trans (by decide)).symm)

/-- Boundary case: for a single leaf the construction gives one root configuration, the empty one
(`{∅}`, not the empty set of configurations that Disanto and Rosenberg use at a leaf). -/
example : rootConfigs (PlaneTree.leaf (0 : Fin 1)) = {∅} := by
  ext c
  rw [mem_rootConfigs_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨D, rfl⟩
    ext x
    simp only [mem_cutOf, nodes, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨h, h', -⟩
    exact h' h
  · rintro rfl
    refine ⟨⊥, Finset.ext fun x => ?_⟩
    simp only [mem_cutOf, nodes, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨h, h', -⟩
    exact h' h

/-- Boundary case: a single leaf has one labeled history, the empty list, which has no root to
end with. -/
example : labeledHistories (PlaneTree.leaf (0 : Fin 1)) = {[]} := by
  ext h
  rw [Set.mem_singleton_iff]
  constructor
  · intro _
    cases h with
    | nil => rfl
    | cons u _ => exact absurd u.2 (by simp [internalNodes])
  · rintro rfl
    decide

end DomainsTest.Biology.PopulationGenetics.AncestralConfigurationLattice
