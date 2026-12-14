/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Propositional.SemanticTableau

/-!
# Tableau expansion preserves satisfiability

A finite set of propositional formulas is satisfiable if and only if the set of formulas on some
branch of a finite tableau for it is satisfiable
(`Cslib.Logic.PL.Tableau.satisfiable_iff_exists_branch_satisfiable`).

## Main results

* `Cslib.Logic.PL.Tableau.satisfiable_iff_exists_branch_satisfiable`: for a finite tableau `T` of
  `propositionalTableau` for a set `Γ`, some valuation satisfies `Γ` if and only if some valuation
  satisfies the formulas on some branch of `T`.
* `Cslib.Logic.PL.Tableau.tableau_soundness`: a set with a closed finite tableau is
  unsatisfiable, and a formula with a tableau proof is valid.

## Implementation notes

The nodes of a finite tableau are closed under prefixes, and each of them is a prefix of the last
address of the initial chain or extends it. So every branch, finite or infinite, runs through the
whole initial chain and contains the input formulas, which gives one direction. For the other, a
valuation that satisfies the input set satisfies the formulas on the path to the last node of the
initial chain, and each expansion step keeps a leaf whose path it satisfies: a step at another leaf
leaves that path as it was, and a step at that leaf adds the conclusions of a premise on its path,
all of which hold on one of the new paths. These two directions are `branch_has_input`, which
holds for every rule table, and `exists_leaf_satisfied`.

## References

* U. Waldmann, *Automated Reasoning I*, lecture notes, Max Planck Institute for Informatics,
  winter term 2019/2020, https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf,
  Section 3.18, Theorem 3.51 and its proof, p. 97.
-/

@[expose] public section

namespace Cslib.Logic.PL.Tableau

variable {Atom : Type*}

namespace Tree

/-! ### Nodes of initial chains and grafts -/

-- The nodes of the initial chain for `xs` are the addresses of at most `xs.length` false bits.
theorem isNode_seed (xs : List (Formula Atom)) (q : List Bool) :
    (seed xs).IsNode q ↔ ∃ k ≤ xs.length, q = List.replicate k false := by
  constructor
  · rintro (rfl | ⟨F, i, hq, hi⟩)
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · exact ⟨i + 1, (List.getElem?_eq_some_iff.mp hi).1, hq⟩
  · rintro ⟨k, hk, rfl⟩
    cases k with
    | zero => exact .inl rfl
    | succ i => exact .inr ⟨xs[i], i, rfl, List.getElem?_eq_getElem hk⟩

-- The nodes of a graft are the old nodes and the addresses of the new conclusions.
theorem isNode_graft (T : Tree Atom) (p : List Bool) (F : Formula Atom) (r : Rule Atom)
    (q : List Bool) :
    (T.graft p F r).IsNode q ↔ T.IsNode q ∨ match r with
      | .unary _ => q = p ++ [false]
      | .alpha _ _ => q = p ++ [false] ∨ q = p ++ [false, false]
      | .beta _ _ => q = p ++ [false] ∨ q = p ++ [true] := by
  cases r <;>
    simp only [IsNode, labels_graft, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq] <;>
    constructor <;>
    rintro (h | ⟨G, h | h⟩) <;> aesop

-- A graft keeps the old labels.
theorem labels_subset_graft (T : Tree Atom) (p : List Bool) (F : Formula Atom) (r : Rule Atom) :
    T.labels ⊆ (T.graft p F r).labels := by
  rw [labels_graft]
  exact Set.subset_union_left

-- A graft keeps the old nodes.
theorem IsNode.graft {T : Tree Atom} {q : List Bool} (h : T.IsNode q) (p : List Bool)
    (F : Formula Atom) (r : Rule Atom) : (T.graft p F r).IsNode q :=
  h.imp id fun ⟨G, hG⟩ => ⟨G, T.labels_subset_graft p F r hG⟩

-- A node of the initial chain is a node of every tree that keeps the chain's labels.
theorem isNode_of_seed {xs : List (Formula Atom)} {T : Tree Atom} {q : List Bool}
    (hq : (seed xs).IsNode q) (hsub : (seed xs).labels ⊆ T.labels) : T.IsNode q :=
  hq.imp id fun ⟨G, hG⟩ => ⟨G, hsub hG⟩

-- In a graft at a node `p` of a tree whose nodes are closed under prefixes, the nodes are again
-- closed under prefixes.
theorem graft_prefix_closed {T : Tree Atom}
    (hpre : ∀ p q, T.IsNode p → q <+: p → T.IsNode q) {p : List Bool} (hp : T.IsNode p)
    (F : Formula Atom) (r : Rule Atom) :
    ∀ q' q, (T.graft p F r).IsNode q' → q <+: q' → (T.graft p F r).IsNode q := by
  intro q' q hq' hq
  have old : q <+: p → (T.graft p F r).IsNode q := fun h => (hpre p q hp h).graft p F r
  cases r with
  | unary G =>
    simp only [isNode_graft] at hq' ⊢
    rcases hq' with hq' | rfl
    · exact .inl (hpre _ _ hq' hq)
    · rcases List.prefix_concat_iff.mp hq with rfl | h
      · exact .inr rfl
      · simpa [isNode_graft] using old h
  | alpha G H =>
    simp only [isNode_graft] at hq' ⊢
    rcases hq' with hq' | rfl | rfl
    · exact .inl (hpre _ _ hq' hq)
    · rcases List.prefix_concat_iff.mp hq with rfl | h
      · exact .inr (.inl rfl)
      · simpa [isNode_graft] using old h
    · rw [show p ++ [false, false] = (p ++ [false]) ++ [false] by simp] at hq
      rcases List.prefix_concat_iff.mp hq with rfl | h
      · exact .inr (.inr (by simp))
      · rcases List.prefix_concat_iff.mp h with rfl | h
        · exact .inr (.inl rfl)
        · simpa [isNode_graft] using old h
  | beta G H =>
    simp only [isNode_graft] at hq' ⊢
    rcases hq' with hq' | rfl | rfl
    · exact .inl (hpre _ _ hq' hq)
    · rcases List.prefix_concat_iff.mp hq with rfl | h
      · exact .inr (.inl rfl)
      · simpa [isNode_graft] using old h
    · rcases List.prefix_concat_iff.mp hq with rfl | h
      · exact .inr (.inr rfl)
      · simpa [isNode_graft] using old h

end Tree

/-! ### The shape of a finite tableau -/

namespace Calculus

variable (C : Calculus Atom)

-- A finite tableau grown from the initial chain for `xs` keeps the chain's labels, its nodes are
-- closed under prefixes, and each of them is a prefix of the last address of the chain or extends
-- it.
theorem shape_of_reflTransGen {xs : List (Formula Atom)} {T : Tree Atom}
    (hT : Relation.ReflTransGen C.Step (Tree.seed xs) T) :
    (Tree.seed xs).labels ⊆ T.labels ∧ (∀ p q, T.IsNode p → q <+: p → T.IsNode q) ∧
      ∀ p, T.IsNode p → p <+: List.replicate xs.length false ∨
        List.replicate xs.length false <+: p := by
  induction hT with
  | refl =>
    refine ⟨subset_rfl, fun p q hp hq => ?_, fun p hp => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := (Tree.isNode_seed xs p).mp hp
      obtain ⟨hlen, hq⟩ := List.prefix_replicate_iff.mp hq
      exact (Tree.isNode_seed xs q).mpr ⟨q.length, by omega, hq⟩
    · obtain ⟨k, hk, rfl⟩ := (Tree.isNode_seed xs p).mp hp
      exact .inl (List.prefix_replicate_iff.mpr ⟨by simpa using hk, by simp⟩)
  | tail _ hstep ih =>
    obtain ⟨hsub, hpre, hcmp⟩ := ih
    obtain ⟨p, F, r, ⟨hp, hpf, -⟩, -, -, rfl⟩ := hstep
    -- The expanded leaf extends the last address of the initial chain.
    have hsp : List.replicate xs.length false <+: p := by
      rcases hcmp p hp with h | h
      · obtain ⟨hlen, hpeq⟩ := List.prefix_replicate_iff.mp h
        generalize hk : p.length = k at hlen hpeq
        subst hpeq
        rcases Nat.lt_or_ge k xs.length with hlt | hge
        · exfalso
          apply hpf
          rw [← List.replicate_succ']
          exact Tree.isNode_of_seed ((Tree.isNode_seed xs _).mpr ⟨k + 1, hlt, rfl⟩) hsub
        · rw [le_antisymm hlen hge]
      · exact h
    refine ⟨hsub.trans (Tree.labels_subset_graft _ p F r), Tree.graft_prefix_closed hpre hp F r,
      fun q hq => ?_⟩
    have hext : ∀ l, List.replicate xs.length false <+: p ++ l := fun l =>
      hsp.trans (List.prefix_append p l)
    cases r <;> simp only [Tree.isNode_graft] at hq
    · rcases hq with hq | rfl
      · exact hcmp q hq
      · exact .inr (hext _)
    · rcases hq with hq | rfl | rfl
      · exact hcmp q hq
      · exact .inr (hext _)
      · exact .inr (hext _)
    · rcases hq with hq | rfl | rfl
      · exact hcmp q hq
      · exact .inr (hext _)
      · exact .inr (hext _)

-- Every branch of a finite tableau for `Γ` contains every formula of `Γ`.
theorem branch_has_input {Γ : Set (Formula Atom)} {T : Tree Atom} (hT : C.IsTableau Γ T)
    {path : Set (List Bool)} (hpath : T.IsBranch path) {F : Formula Atom} (hF : F ∈ Γ) :
    T.HasOn path F := by
  obtain ⟨xs, -, hmem, hreach⟩ := hT
  obtain ⟨hsub, -, hcmp⟩ := C.shape_of_reflTransGen hreach
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hmem F).mp hF)
  refine ⟨List.replicate (i + 1) false, ?_, hsub ⟨i, rfl, List.getElem?_eq_getElem hi⟩⟩
  have hseed : ∀ k ≤ xs.length, T.IsNode (List.replicate k false) := fun k hk =>
    Tree.isNode_of_seed ((Tree.isNode_seed xs _).mpr ⟨k, hk, rfl⟩) hsub
  have hpre : List.replicate (i + 1) false <+: List.replicate xs.length false :=
    List.prefix_replicate_iff.mpr ⟨by simp; omega, by simp⟩
  rcases hpath with ⟨p, ⟨hp, hpf, -⟩, rfl⟩ | ⟨b, hb, rfl⟩
  · -- A finite branch: its leaf extends the last address of the initial chain.
    change List.replicate (i + 1) false <+: p
    rcases hcmp p hp with h | h
    · obtain ⟨hlen, hpeq⟩ := List.prefix_replicate_iff.mp h
      generalize hk : p.length = k at hlen hpeq
      subst hpeq
      rcases Nat.lt_or_ge k xs.length with hlt | hge
      · exact absurd (by rw [← List.replicate_succ']; exact hseed _ hlt) hpf
      · rwa [le_antisymm hlen hge]
    · exact hpre.trans h
  · -- An infinite branch: its first `xs.length` bits are false.
    have heq : (List.ofFn fun j : Fin xs.length => b j) = List.replicate xs.length false := by
      rcases hcmp _ (hb xs.length) with h | h
      · exact h.eq_of_length (by simp)
      · exact (h.eq_of_length (by simp)).symm
    have hfalse : ∀ j < xs.length, b j = false := by
      intro j hj
      simpa [hj] using congrArg (fun l => l[j]?) heq
    refine ⟨i + 1, ?_⟩
    change (List.ofFn fun j : Fin (i + 1) => b j) = List.replicate (i + 1) false
    refine List.ext_getElem (by simp) fun j h1 _ => ?_
    simp only [List.length_ofFn] at h1
    rw [List.getElem_ofFn, List.getElem_replicate]
    exact hfalse j (by omega)

end Calculus

namespace Tree

/-! ### Paths to new leaves -/

-- The formulas on the path to `p ++ [c]` are those on the path to `p` and the label of `p ++ [c]`.
theorem hasOn_prefix_concat (T : Tree Atom) (p : List Bool) (c : Bool) (G : Formula Atom) :
    T.HasOn {q | q <+: p ++ [c]} G ↔ T.HasOn {q | q <+: p} G ∨ (p ++ [c], G) ∈ T.labels := by
  constructor
  · rintro ⟨q, hq, hG⟩
    rcases List.prefix_concat_iff.mp hq with rfl | hq
    · exact .inr hG
    · exact .inl ⟨q, hq, hG⟩
  · rintro (⟨q, hq, hG⟩ | hG)
    · exact ⟨q, hq.trans (List.prefix_append p [c]), hG⟩
    · exact ⟨p ++ [c], List.prefix_refl _, hG⟩

-- Below a leaf of a tree whose nodes are closed under prefixes there is no node.
theorem not_prefix_of_isLeaf {T : Tree Atom} (hpre : ∀ p q, T.IsNode p → q <+: p → T.IsNode q)
    {p : List Bool} (hp : T.IsLeaf p) (c : Bool) {q : List Bool} (hq : T.IsNode q) :
    ¬ p ++ [c] <+: q := fun h => by
  cases c
  · exact hp.2.1 (hpre q _ hq h)
  · exact hp.2.2 (hpre q _ hq h)

-- A graft at a leaf adds no formula on the path to that leaf.
theorem hasOn_graft_prefix {T : Tree Atom} {p : List Bool} (F : Formula Atom) (r : Rule Atom)
    (G : Formula Atom) :
    (T.graft p F r).HasOn {q | q <+: p} G ↔ T.HasOn {q | q <+: p} G := by
  constructor
  · rintro ⟨q, hq, hG⟩
    refine ⟨q, hq, ?_⟩
    have hlen := hq.length_le
    cases r <;> simp only [labels_graft, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq] at hG <;>
      rcases hG with hG | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      first
      | exact hG
      | (simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega)
  · rintro ⟨q, hq, hG⟩
    exact ⟨q, hq, T.labels_subset_graft p F r hG⟩

variable {T : Tree Atom} {p : List Bool}

-- A label of a graft at an address that is not a node of the old tree is a new conclusion.
theorem mem_labels_graft_of_not_isNode {F : Formula Atom} {r : Rule Atom} {q : List Bool}
    {H : Formula Atom} (hH : (q, H) ∈ (T.graft p F r).labels) (hq : ¬ T.IsNode q) :
    match r with
    | .unary G => q = p ++ [false] ∧ H = G
    | .alpha G K => (q = p ++ [false] ∧ H = G) ∨ (q = p ++ [false, false] ∧ H = K)
    | .beta G K => (q = p ++ [false] ∧ H = G) ∨ (q = p ++ [true] ∧ H = K) := by
  have hold : (q, H) ∉ T.labels := fun h => hq (.inr ⟨H, h⟩)
  cases r <;> simp only [labels_graft, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq] at hH <;> simpa [hold] using hH

-- A new address of a graft at a leaf `p` has no node of the old tree below it.
theorem not_isNode_append (hpre : ∀ p q, T.IsNode p → q <+: p → T.IsNode q) (hp : T.IsLeaf p)
    (c : Bool) (l : List Bool) : ¬ T.IsNode (p ++ c :: l) := fun h =>
  not_prefix_of_isLeaf hpre hp c h (by simp)

variable (hpre : ∀ p q, T.IsNode p → q <+: p → T.IsNode q) (hp : T.IsLeaf p)
include hpre hp

-- After a unary graft at a leaf `p`, `p ++ [false]` is a leaf, and the formulas on its path are
-- those on the path to `p` and the conclusion.
theorem graft_unary_leaf (F G : Formula Atom) :
    (T.graft p F (.unary G)).IsLeaf (p ++ [false]) ∧
      ∀ H, (T.graft p F (.unary G)).HasOn {q | q <+: p ++ [false]} H →
        T.HasOn {q | q <+: p} H ∨ H = G := by
  refine ⟨⟨(isNode_graft ..).mpr (.inr rfl), ?_, ?_⟩, fun H hH => ?_⟩
  all_goals first
    | (rw [hasOn_prefix_concat, hasOn_graft_prefix] at hH
       rcases hH with hH | hH
       · exact .inl hH
       · exact .inr (mem_labels_graft_of_not_isNode hH (not_isNode_append hpre hp
          false [])).2)
    | (rw [isNode_graft]
       rintro (h | h)
       · exact not_isNode_append hpre hp false _ (by simpa using h)
       · simpa using congrArg List.length h)

-- After an alpha graft at a leaf `p`, `p ++ [false, false]` is a leaf, and the formulas on its
-- path are those on the path to `p` and the two conclusions.
theorem graft_alpha_leaf (F G K : Formula Atom) :
    (T.graft p F (.alpha G K)).IsLeaf (p ++ [false, false]) ∧
      ∀ H, (T.graft p F (.alpha G K)).HasOn {q | q <+: p ++ [false, false]} H →
        T.HasOn {q | q <+: p} H ∨ H = G ∨ H = K := by
  have hpp : p ++ [false, false] = p ++ [false] ++ [false] := by simp
  refine ⟨⟨(isNode_graft ..).mpr (.inr (.inr rfl)), ?_, ?_⟩, fun H hH => ?_⟩
  · rw [isNode_graft]
    rintro (h | h | h)
    · exact not_isNode_append hpre hp false _ (by simpa using h)
    · simpa using congrArg List.length h
    · simpa using congrArg List.length h
  · rw [isNode_graft]
    rintro (h | h | h)
    · exact not_isNode_append hpre hp false _ (by simpa using h)
    · simpa using congrArg List.length h
    · simpa using congrArg List.length h
  · rw [hpp, hasOn_prefix_concat, hasOn_prefix_concat, hasOn_graft_prefix] at hH
    rcases hH with (hH | hH) | hH
    · exact .inl hH
    · rcases mem_labels_graft_of_not_isNode hH (not_isNode_append hpre hp false [])
        with ⟨-, rfl⟩ | ⟨h, -⟩
      · exact .inr (.inl rfl)
      · simpa using congrArg List.length h
    · rcases mem_labels_graft_of_not_isNode hH
        (by simpa using not_isNode_append hpre hp false [false]) with ⟨h, -⟩ | ⟨-, rfl⟩
      · simpa using congrArg List.length h
      · exact .inr (.inr rfl)

-- After a beta graft at a leaf `p`, `p ++ [false]` is a leaf, and the formulas on its path are
-- those on the path to `p` and the first conclusion.
theorem graft_beta_leaf_false (F G K : Formula Atom) :
    (T.graft p F (.beta G K)).IsLeaf (p ++ [false]) ∧
      ∀ H, (T.graft p F (.beta G K)).HasOn {q | q <+: p ++ [false]} H →
        T.HasOn {q | q <+: p} H ∨ H = G := by
  refine ⟨⟨(isNode_graft ..).mpr (.inr (.inl rfl)), ?_, ?_⟩, fun H hH => ?_⟩
  · rw [isNode_graft]
    rintro (h | h | h)
    · exact not_isNode_append hpre hp false _ (by simpa using h)
    · simpa using congrArg List.length h
    · simpa using congrArg List.length h
  · rw [isNode_graft]
    rintro (h | h | h)
    · exact not_isNode_append hpre hp false _ (by simpa using h)
    · simpa using congrArg List.length h
    · simpa using congrArg List.length h
  · rw [hasOn_prefix_concat, hasOn_graft_prefix] at hH
    rcases hH with hH | hH
    · exact .inl hH
    · rcases mem_labels_graft_of_not_isNode hH (not_isNode_append hpre hp false [])
        with ⟨-, rfl⟩ | ⟨h, -⟩
      · exact .inr rfl
      · simp at h

-- After a beta graft at a leaf `p`, `p ++ [true]` is a leaf, and the formulas on its path are
-- those on the path to `p` and the second conclusion.
theorem graft_beta_leaf_true (F G K : Formula Atom) :
    (T.graft p F (.beta G K)).IsLeaf (p ++ [true]) ∧
      ∀ H, (T.graft p F (.beta G K)).HasOn {q | q <+: p ++ [true]} H →
        T.HasOn {q | q <+: p} H ∨ H = K := by
  refine ⟨⟨(isNode_graft ..).mpr (.inr (.inr rfl)), ?_, ?_⟩, fun H hH => ?_⟩
  · rw [isNode_graft]
    rintro (h | h | h)
    · exact not_isNode_append hpre hp true _ (by simpa using h)
    · simpa using congrArg List.length h
    · simpa using congrArg List.length h
  · rw [isNode_graft]
    rintro (h | h | h)
    · exact not_isNode_append hpre hp true _ (by simpa using h)
    · simpa using congrArg List.length h
    · simpa using congrArg List.length h
  · rw [hasOn_prefix_concat, hasOn_graft_prefix] at hH
    rcases hH with hH | hH
    · exact .inl hH
    · rcases mem_labels_graft_of_not_isNode hH (not_isNode_append hpre hp true [])
        with ⟨h, -⟩ | ⟨-, rfl⟩
      · simp at h
      · exact .inr rfl

end Tree

/-! ### Satisfiable paths -/

-- In a finite tableau of `propositionalTableau` grown from the initial chain for `xs`, a valuation
-- that satisfies the formulas of `xs` satisfies the formulas on the path to some leaf.
theorem exists_leaf_satisfied {xs : List (Formula Atom)} {T : Tree Atom}
    (hT : Relation.ReflTransGen (propositionalTableau Atom).Step (Tree.seed xs) T)
    {v : Atom → Bool} (hv : ∀ F ∈ xs, F.evalBool v = true) :
    ∃ p, T.IsLeaf p ∧ ∀ F, T.HasOn {q | q <+: p} F → F.evalBool v = true := by
  induction hT with
  | refl =>
    refine ⟨List.replicate xs.length false, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (Tree.isNode_seed xs _).mpr ⟨_, le_rfl, rfl⟩
    · rw [Tree.isNode_seed]
      rintro ⟨k, hk, hq⟩
      have := congrArg List.length hq
      simp only [List.length_append, List.length_replicate, List.length_cons,
        List.length_nil] at this
      omega
    · rw [Tree.isNode_seed]
      rintro ⟨k, -, hq⟩
      have : true ∈ List.replicate k false := hq ▸ by simp
      simp at this
    · rintro F ⟨q, -, i, -, hi⟩
      exact hv F (List.mem_of_getElem? hi)
  | @tail T' U hreach hstep ih =>
    obtain ⟨p0, hp0, hsat⟩ := ih
    obtain ⟨-, hpre, -⟩ := (propositionalTableau Atom).shape_of_reflTransGen hreach
    obtain ⟨p, F, r, hp, hF, hr, rfl⟩ := hstep
    by_cases hpp : p0 = p
    · -- A step at that leaf: the premise holds, and so do its conclusions on one new path.
      subst hpp
      have hFv := hsat F hF
      rw [propositionalTableau_rule_eq_some_iff] at hr
      cases r with
      | unary G =>
        obtain ⟨hleaf, hon⟩ := Tree.graft_unary_leaf hpre hp0 F G
        refine ⟨_, hleaf, fun H hH => ?_⟩
        rcases hon H hH with hH | rfl
        · exact hsat H hH
        · rcases hr with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa using hFv
          · simp at hFv
          · simp
      | alpha G K =>
        obtain ⟨hleaf, hon⟩ := Tree.graft_alpha_leaf hpre hp0 F G K
        have hGK : G.evalBool v = true ∧ K.evalBool v = true := by
          rcases hr with rfl | ⟨A, B, rfl, rfl, rfl⟩ | ⟨B, rfl, rfl⟩ <;> simpa using hFv
        refine ⟨_, hleaf, fun H hH => ?_⟩
        rcases hon H hH with hH | rfl | rfl
        · exact hsat H hH
        · exact hGK.1
        · exact hGK.2
      | beta G K =>
        have hGK : G.evalBool v = true ∨ K.evalBool v = true := by
          rcases hr with ⟨A, B, rfl, rfl, rfl⟩ | rfl | ⟨A, rfl, rfl⟩ <;> simpa using hFv
        rcases hGK with hG | hK
        · obtain ⟨hleaf, hon⟩ := Tree.graft_beta_leaf_false hpre hp0 F G K
          refine ⟨_, hleaf, fun H hH => ?_⟩
          rcases hon H hH with hH | rfl
          · exact hsat H hH
          · exact hG
        · obtain ⟨hleaf, hon⟩ := Tree.graft_beta_leaf_true hpre hp0 F G K
          refine ⟨_, hleaf, fun H hH => ?_⟩
          rcases hon H hH with hH | rfl
          · exact hsat H hH
          · exact hK
    · -- A step at another leaf: `p0` stays a leaf, with the same formulas on its path.
      have hnew : ∀ c l, ¬ p ++ c :: l <+: p0 := fun c l h =>
        Tree.not_isNode_append hpre hp c l (hpre p0 _ hp0.1 h)
      have hchild : ∀ c, ¬ (T'.graft p F r).IsNode (p0 ++ [c]) := by
        intro c h
        rw [Tree.isNode_graft] at h
        rcases h with h | h
        · cases c
          · exact hp0.2.1 h
          · exact hp0.2.2 h
        · cases r with
          | unary G => exact hpp (List.append_inj' h rfl).1
          | alpha G K =>
            rcases h with h | h
            · exact hpp (List.append_inj' h rfl).1
            · have h' := h.trans (show p ++ [false, false] = p ++ [false] ++ [false] by simp)
              exact hnew false [] (by rw [(List.append_inj' h' rfl).1])
          | beta G K =>
            rcases h with h | h <;> exact hpp (List.append_inj' h rfl).1
      refine ⟨p0, ⟨hp0.1.graft p F r, hchild false, hchild true⟩, fun H ⟨q, hq, hH⟩ => ?_⟩
      have hq0 : q <+: p0 := hq
      refine hsat H ⟨q, hq, ?_⟩
      by_contra hold
      cases r <;> simp only [Tree.labels_graft, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Prod.mk.injEq] at hH <;>
        rcases hH with hH | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        first
        | exact hold hH
        | exact hnew _ _ hq0

/-- **Tableau expansion preserves satisfiability.** Let `T` be a finite tableau of the propositional
semantic tableau `propositionalTableau` for a set `Γ` of formulas (`Calculus.IsTableau`, which lists
`Γ` without repetitions, so `Γ` is finite). Then `Γ` is satisfiable, that is some valuation
`v : Atom → Bool` makes every formula of `Γ` evaluate to `true` under `Formula.evalBool`, if and
only if for some branch of `T` (`Tree.IsBranch`) the set of formulas on that branch
(`Tree.HasOn`) is satisfiable.

Source: U. Waldmann, *Automated Reasoning I*, lecture notes, Max Planck Institute for
Informatics, winter term 2019/2020, https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf,
Section 3.18, Theorem 3.51 and its proof, p. 97. -/
theorem satisfiable_iff_exists_branch_satisfiable {Γ : Set (Formula Atom)} {T : Tree Atom}
    (hT : (propositionalTableau Atom).IsTableau Γ T) :
    (∃ v : Atom → Bool, ∀ F ∈ Γ, F.evalBool v = true) ↔
      ∃ path, T.IsBranch path ∧
        ∃ v : Atom → Bool, ∀ F, T.HasOn path F → F.evalBool v = true := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨xs, -, hmem, hreach⟩ := hT
    obtain ⟨p, hp, hsat⟩ := exists_leaf_satisfied hreach fun F hF => hv F ((hmem F).mpr hF)
    exact ⟨{q | q <+: p}, .inl ⟨p, hp, rfl⟩, v, hsat⟩
  · rintro ⟨path, hpath, v, hv⟩
    exact ⟨v, fun F hF => hv F ((propositionalTableau Atom).branch_has_input hT hpath hF)⟩

/-- **Soundness of propositional tableaux.** For the propositional semantic tableau
`propositionalTableau`:
* if `T` is a finite tableau for a set `Γ` of formulas (`Calculus.IsTableau`, which lists `Γ`
  without repetitions, so `Γ` is finite) and `T` is closed (`Tree.Closed`: every branch contains
  `⊥`, or a formula together with its syntactic negation), then `Γ` is unsatisfiable: no valuation
  `v : Atom → Bool` makes every formula of `Γ` evaluate to `true` under `Formula.evalBool`;
* in particular, if `T` is a tableau proof of a formula `F` (`Calculus.IsProof`: a closed finite
  tableau for `{¬F}`), then `F` is valid: it evaluates to `true` under every valuation.

Source: derived here from `satisfiable_iff_exists_branch_satisfiable` (U. Waldmann, *Automated
Reasoning I*, lecture notes, Max Planck Institute for Informatics, winter term 2019/2020,
https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf, Section 3.18, Theorem 3.51, p. 97). -/
theorem tableau_soundness :
    (∀ {Γ : Set (Formula Atom)} {T : Tree Atom}, (propositionalTableau Atom).IsTableau Γ T →
      T.Closed → ¬ ∃ v : Atom → Bool, ∀ F ∈ Γ, F.evalBool v = true) ∧
    ∀ {F : Formula Atom} {T : Tree Atom}, (propositionalTableau Atom).IsProof F T →
      ∀ v : Atom → Bool, F.evalBool v = true := by
  have hunsat : ∀ {Γ : Set (Formula Atom)} {T : Tree Atom},
      (propositionalTableau Atom).IsTableau Γ T → T.Closed →
        ¬ ∃ v : Atom → Bool, ∀ F ∈ Γ, F.evalBool v = true := by
    intro Γ T hT hc hsat
    obtain ⟨path, hpath, v, hv⟩ := (satisfiable_iff_exists_branch_satisfiable hT).1 hsat
    rcases hc path hpath with hbot | ⟨F, hF, hnF⟩
    · exact absurd (hv _ hbot) (by simp)
    · have hpos := hv F hF
      have hneg := hv _ hnF
      simp [hpos] at hneg
  refine ⟨hunsat, fun {F} {T} hP v => ?_⟩
  by_contra hF
  exact hunsat hP.1 hP.2 ⟨v, fun G hG => by
    rw [Set.mem_singleton_iff.mp hG]
    simpa using hF⟩

end Cslib.Logic.PL.Tableau
