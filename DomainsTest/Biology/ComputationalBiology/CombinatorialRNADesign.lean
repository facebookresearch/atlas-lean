/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.CombinatorialRNADesign
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

/-! # Trees, natural labellings and designs of combinatorial RNA design -/

@[expose] public section

open Cslib.Algorithms.Lean Cslib.Bioinformatics.RNA.Nussinov
open Domains.Biology.ComputationalBiology.CombinatorialRNADesign
open Domains.Biology.Omics.MiRNADuplexScore (Base)

namespace DomainsTest.Biology.ComputationalBiology.CombinatorialRNADesign

/-- An unpaired base: a leaf with one dot. -/
private abbrev dot : EulerTourTree.Tree Bool := .node false []

/-- A base pair with the given children: a vertex with two dots. -/
private abbrev pair (cs : List (EulerTourTree.Tree Bool)) : EulerTourTree.Tree Bool := .node true cs

/-- The P-unsaturated perfect floral tree of height `3` of Figure 2 of Jedwab, Petrie and Simon,
whose four vertices of depth `2` have `2`, `2`, `2` and `3` unpaired children. -/
private abbrev fig2 : EulerTourTree.Tree Bool :=
  pair [pair [pair [dot, dot], pair [dot, dot]], pair [pair [dot, dot], pair [dot, dot, dot]]]

/-- **Figure 2 of the source.** The tree is P-unsaturated and perfect floral, so it satisfies the
hypotheses of part 1 of the designability theorem. -/
example : fig2.root = true ∧ IsPUnsaturated fig2 ∧ IsPerfectFloral fig2 ∧ IsFloral fig2 := by
  decide

/-- **Figure 2 of the source.** Its natural labelling reads `AGACCUUCCACCACCUUCCCAGU`, the
sequence of Figure 2 of Jedwab, Petrie and Simon, on its `23` positions. -/
example : sequence (naturalLabelling fig2) =
    [.A, .G, .A, .C, .C, .U, .U, .C, .C, .A, .C, .C, .A, .C, .C, .U, .U, .C, .C, .C, .A, .G, .U] ∧
    numPositions fig2 = 23 := by
  decide

/-- **Figure 2 of the source.** Its secondary structure has the seven base pairs of Figure 2, with
positions numbered from `0`, and its height is `3`. -/
example : arcs fig2 = {(0, 22), (1, 10), (2, 5), (6, 9), (11, 21), (12, 15), (16, 20)} ∧
    height fig2 = 3 := by
  decide

/-- The P-unsaturated floral tree `T` of Figure 10 of the source: the root has a child with one
child that has three unpaired children, and a child with no children. -/
private abbrev fig10 : EulerTourTree.Tree Bool :=
  pair [pair [pair [dot, dot, dot]], pair []]

/-- The smallest perfect floral tree `T'` containing `fig10` (Figure 10 of the source). -/
private abbrev fig10' : EulerTourTree.Tree Bool :=
  pair [pair [pair [], pair [dot, dot, dot]], pair [pair [], pair []]]

/-- **Figure 10 of the source.** `T` is P-unsaturated and floral but not perfect floral, and `T'`
is P-unsaturated and perfect floral. -/
example : IsPUnsaturated fig10 ∧ IsFloral fig10 ∧ ¬ IsPerfectFloral fig10 ∧
    IsPUnsaturated fig10' ∧ IsPerfectFloral fig10' := by
  decide

/-- **Figure 10 of the source.** The natural labelling of `T'` reads `AGAUUCCCACCAUUAGU`. -/
example : sequence (naturalLabelling fig10') =
    [.A, .G, .A, .U, .U, .C, .C, .C, .A, .C, .C, .A, .U, .U, .A, .G, .U] := by
  decide

/-- The labelled subtree `τ` of the natural labelling of `T'` whose unlabelled tree is `T`. -/
private abbrev tau : EulerTourTree.Tree (Base × Option Base) :=
  .node (.A, some .U) [.node (.G, some .C) [.node (.U, some .A)
    [.node (.C, none) [], .node (.C, none) [], .node (.C, none) []]], .node (.C, some .G) []]

/-- The fold of a tree applies `f` to the root label and the folds of the children. -/
private theorem foldTree_node {α β : Type} (f : α → List β → β) (a : α)
    (cs : List (EulerTourTree.Tree α)) : foldTree f (.node a cs) = f a (cs.map (foldTree f)) := by
  have h : ∀ cs : List (EulerTourTree.Tree α),
      EulerTourTree.Tree.rec_1 (motive_1 := fun _ => β) (motive_2 := fun _ => List β)
        (fun a _ bs => f a bs) [] (fun _ _ b bs => b :: bs) cs = cs.map (foldTree f) := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c cs ih => exact congrArg (foldTree f c :: ·) ih
  exact congrArg (f a) (h cs)

/-- A pruning of a tree keeps its root label, and its child subtrees are prunings of some of the
child subtrees of the tree, in order. -/
private theorem isPruning_node {α : Type} (τ : EulerTourTree.Tree α) (a : α)
    (es : List (EulerTourTree.Tree α)) :
    IsPruning τ (.node a es) ↔ τ.root = a ∧ ∃ qs : List (EulerTourTree.Tree α → Prop),
      qs.Sublist (es.map fun e τ => IsPruning τ e) ∧
        List.Forall₂ (fun c q => q c) τ.children qs := by
  unfold IsPruning
  rw [foldTree_node]

/-- The natural labelling of `T'`, written out. -/
private theorem naturalLabelling_fig10' : naturalLabelling fig10' =
    .node (.A, some .U) [.node (.G, some .C) [.node (.A, some .U) [], .node (.U, some .A)
      [.node (.C, none) [], .node (.C, none) [], .node (.C, none) []]],
      .node (.C, some .G) [.node (.A, some .U) [], .node (.U, some .A) []]] :=
  rfl

/-- An unpaired base is a pruning of itself. -/
private theorem isPruning_leaf (b : Base) :
    IsPruning (.node (b, none) []) (.node (b, none) [] : EulerTourTree.Tree (Base × Option Base)) :=
  (isPruning_node _ _ _).mpr ⟨rfl, [], List.Sublist.slnil, List.Forall₂.nil⟩

/-- **Figure 10 of the source.** `τ` is a pruning of the natural labelling of `T'`, its unlabelled
tree is `T`, and its sequence is `AGUCCCACCGU`, the design `S` for the structure of `T` given by
Jedwab, Petrie and Simon. These are the witnesses of part 2 of the designability theorem. -/
example : IsPruning tau (naturalLabelling fig10') ∧ shape tau = fig10 ∧
    sequence tau = [.A, .G, .U, .C, .C, .C, .A, .C, .C, .G, .U] ∧ numPositions fig10 = 11 := by
  refine ⟨?_, rfl, by decide, by decide⟩
  rw [naturalLabelling_fig10', isPruning_node]
  refine ⟨rfl, _, List.Sublist.refl _, .cons ?_ (.cons ?_ .nil)⟩
  · beta_reduce
    rw [isPruning_node]
    refine ⟨rfl, _, List.Sublist.cons _ (List.Sublist.refl _), .cons ?_ .nil⟩
    beta_reduce
    rw [isPruning_node]
    exact ⟨rfl, _, List.Sublist.refl _,
      .cons (isPruning_leaf _) (.cons (isPruning_leaf _) (.cons (isPruning_leaf _) .nil))⟩
  · beta_reduce
    rw [isPruning_node]
    exact ⟨rfl, [], List.nil_sublist _, .nil⟩

/-- The tree of Figure 8 of the source: the root has four children with two dots, two of them with
an unpaired child. It is P-unsaturated but not floral, since its root keeps four children once the
unpaired bases are deleted. -/
example : IsPUnsaturated (pair [pair [dot], pair [dot], pair [], pair []]) ∧
    ¬ IsFloral (pair [pair [dot], pair [dot], pair [], pair []]) := by
  decide

/-- The pair `{G, U}` is allowed only in the wobble model; `{A, U}` and `{G, C}` in both. -/
example : allowedPair true .G .U ∧ ¬ allowedPair false .U .G ∧ allowedPair false .U .A ∧
    allowedPair false .C .G ∧ ¬ allowedPair true .A .C := by
  decide

/-- The sequence `ACU` has a pair only at its ends. -/
private theorem subset_of_isStructure {w : Bool} {Q : Finset (ℕ × ℕ)}
    (hQ : IsStructure (allowedPair w) 0 [.A, .C, .U] Q) : Q ⊆ {(0, 2)} := by
  rintro ⟨i, j⟩ hp
  obtain ⟨a, b, ha, hb, hab⟩ := hQ.compl _ hp
  have hij := hQ.loop _ hp
  simp only at ha hb hab hij
  have hi : i < 3 := (List.getElem?_eq_some_iff.mp ha).choose
  have hj : j < 3 := (List.getElem?_eq_some_iff.mp hb).choose
  rw [Finset.mem_singleton]
  interval_cases i <;> interval_cases j <;> simp at ha hb hij ⊢ <;> subst ha hb <;>
    cases w <;> simp [allowedPair] at hab

private theorem isStructure_end (w : Bool) :
    IsStructure (allowedPair w) 0 [.A, .C, .U] {(0, 2)} where
  loop := by simp
  compl := by simp [allowedPair]
  disjoint := by simp
  noncrossing := by simp

/-- **Smallest instance of part 1.** The tree whose root has one unpaired child is P-unsaturated
and perfect floral of height `1`; its natural labelling reads `ACU`, which is a design for its
structure `{(0, 2)}` in both models: `{(0, 2)}` is the unique maximum-size arc set of `ACU`. -/
example (w : Bool) : IsPUnsaturated (pair [dot]) ∧ IsPerfectFloral (pair [dot]) ∧
    sequence (naturalLabelling (pair [dot])) = [.A, .C, .U] ∧ arcs (pair [dot]) = {(0, 2)} ∧
    IsDesignFor (allowedPair w) [.A, .C, .U] {(0, 2)} ∧
    IsDesignable (allowedPair w) (numPositions (pair [dot])) (arcs (pair [dot])) := by
  have hdesign : IsDesignFor (allowedPair w) [.A, .C, .U] {(0, 2)} := by
    intro P
    constructor
    · rintro ⟨hP, hmax⟩
      have hsub := subset_of_isStructure hP
      have hcard := hmax _ (isStructure_end w)
      exact Finset.eq_of_subset_of_card_le hsub hcard
    · rintro rfl
      exact ⟨isStructure_end w, fun Q hQ => Finset.card_le_card (subset_of_isStructure hQ)⟩
  have harcs : arcs (pair [dot]) = {(0, 2)} := by decide
  refine ⟨by decide, by decide, by decide, harcs, hdesign, [.A, .C, .U], by decide, ?_⟩
  rw [harcs]
  exact hdesign

end DomainsTest.Biology.ComputationalBiology.CombinatorialRNADesign
