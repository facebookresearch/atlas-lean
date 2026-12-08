/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.ExistsUnique
public import Mathlib.Basic.PEquiv
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.Disjoint
public import Mathlib.Order.SetNotation

@[expose] public section

namespace WantedExt.GameTheory.ObviouslyStrategyProofMatchingWanted

abbrev PrefList (W : Type*) := { l : List W // l.Nodup }

abbrev Profile (M W : Type*) := M → PrefList W

abbrev MatchingRule (M W : Type*) := Profile M W → (M ≃. W)

def WeakPref {W : Type*} [DecidableEq W] (l : PrefList W) (x y : Option W) : Prop :=
  match x, y with
  | some w1, some w2 =>
    if w1 ∈ l.1 then
      if w2 ∈ l.1 then
        l.1.findIdx (fun w' => decide (w' = w1)) ≤
          l.1.findIdx (fun w' => decide (w' = w2))
      else True
    else
      if w2 ∈ l.1 then False else True
  | some w1, none => w1 ∈ l.1
  | none, some w2 => w2 ∉ l.1
  | none, none => True

inductive IsStrictAncestor {Node : Type*} (children : Node → Finset Node) :
    Node → Node → Prop where
  | direct {a n : Node} (h : n ∈ children a) : IsStrictAncestor children a n
  | step {a c n : Node} (h : c ∈ children a)
    (t : IsStrictAncestor children c n) : IsStrictAncestor children a n

def IsAncestor {Node : Type*} (children : Node → Finset Node) (a n : Node) : Prop :=
  a = n ∨ IsStrictAncestor children a n

structure Mechanism (M W : Type*) [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] where
  Node : Type 0
  fintypeNode : Fintype Node
  decNode : DecidableEq Node
  root : Node
  children : Node → Finset Node
  parent : Node → Option Node
  parent_root : parent root = none
  parent_children : ∀ n p, parent n = some p ↔ n ∈ children p
  root_ancestor : ∀ n, IsAncestor children root n
  X : {n : Node // children n = ∅} → (M ≃. W)
  Q : {n : Node // children n ≠ ∅} → M
  A : (n : Node) → (h : children n ≠ ∅) → {c : Node // c ∈ children n} →
    Set (PrefList W)
  A_nonempty : ∀ n h c, (A n h c).Nonempty
  disjoint : ∀ n h (c₁ c₂ : {c : Node // c ∈ children n}),
    c₁ ≠ c₂ → Disjoint (A n h c₁) (A n h c₂)
  union : ∀ (n : Node) (h : children n ≠ ∅), letI := decNode;
    (∃ (a₀ : Node) (_ : IsStrictAncestor children a₀ n)
      (c₀ : {c : Node // c ∈ children a₀}),
      IsAncestor children c₀.1 n ∧
      Q ⟨a₀, Finset.ne_empty_of_mem c₀.2⟩ = Q ⟨n, h⟩ ∧
      (∀ (a' : Node) (_ : IsStrictAncestor children a' n)
        (_ : IsStrictAncestor children a₀ a')
        (c' : {c : Node // c ∈ children a'})
        (_ : IsAncestor children c'.1 n),
        Q ⟨a', Finset.ne_empty_of_mem c'.2⟩ ≠ Q ⟨n, h⟩) ∧
      (⋃ c : {c : Node // c ∈ children n}, A n h c) =
        A a₀ (Finset.ne_empty_of_mem c₀.2) c₀) ∨
    ((∀ (a : Node) (_ : IsStrictAncestor children a n)
      (c : {c : Node // c ∈ children a})
      (_ : IsAncestor children c.1 n),
      Q ⟨a, Finset.ne_empty_of_mem c.2⟩ ≠ Q ⟨n, h⟩) ∧
    (⋃ c : {c : Node // c ∈ children n}, A n h c) =
      (Set.univ : Set (PrefList W)))
  uniqueLeaf : ∀ (p : Profile M W), letI := decNode;
    ∃! (l : {n : Node // children n = ∅}),
      ∀ (a : Node) (_ : IsStrictAncestor children a l.1)
        (c : {c : Node // c ∈ children a}),
        IsAncestor children c.1 l.1 →
        p (Q ⟨a, Finset.ne_empty_of_mem c.2⟩) ∈
          A a (Finset.ne_empty_of_mem c.2) c

def PassesThrough {M W : Type*} [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W]
    (I : Mechanism M W) (p : Profile M W) (n : I.Node) : Prop :=
  letI := I.decNode
  ∀ (a : I.Node) (_ : IsStrictAncestor I.children a n)
    (c : {c : I.Node // c ∈ I.children a}),
    IsAncestor I.children c.1 n →
    p (I.Q ⟨a, Finset.ne_empty_of_mem c.2⟩) ∈
      I.A a (Finset.ne_empty_of_mem c.2) c

noncomputable def ImplementedRule {M W : Type*} [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W]
    (I : Mechanism M W) : MatchingRule M W :=
  fun p => I.X
    (Classical.indefiniteDescription _ (ExistsUnique.exists (I.uniqueLeaf p))).1

def Diverge {M W : Type*} [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W]
    (I : Mechanism M W) (n : I.Node) (h : I.children n ≠ ∅)
    (T₁ T₂ : PrefList W) : Prop :=
  ∃ (c₁ c₂ : {c : I.Node // c ∈ I.children n}),
    c₁ ≠ c₂ ∧ T₁ ∈ I.A n h c₁ ∧ T₂ ∈ I.A n h c₂

structure Predicates (M W : Type*) [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] where
  IsOSPFor : Mechanism M W → M → Prop
  IsOSP : Mechanism M W → Prop
  IsOSPImplementable : MatchingRule M W → Prop
  ospFor_iff : ∀ (I : Mechanism M W) (m : M), IsOSPFor I m ↔
    ∀ (n : I.Node) (h : I.children n ≠ ∅), I.Q ⟨n, h⟩ = m →
      ∀ (pbar pbar' : Profile M W),
        PassesThrough I pbar n → PassesThrough I pbar' n →
        Diverge I n h (pbar m) (pbar' m) →
        WeakPref (pbar m) ((ImplementedRule I pbar) m)
          ((ImplementedRule I pbar') m)
  osp_iff : ∀ (I : Mechanism M W), IsOSP I ↔ ∀ (m : M), IsOSPFor I m
  impl_iff : ∀ (C : MatchingRule M W), IsOSPImplementable C ↔
    ∃ (I : Mechanism M W), IsOSP I ∧ ImplementedRule I = C

/-- **Extensive-form matching mechanisms and obvious strategy-proofness.** Men `M` and women `W`
are finite. A preference list is a duplicate-free list of women (`List` with `Nodup`), i.e. a
strict order on a subset of `W`; the acceptable women are the members of the list, and `P(W)` is
the set of these lists. A matching is a partial bijection `M ≃. W`; a matching rule maps each
men's profile (`M → PrefList W`) to a matching. A one-side-querying mechanism is a finite rooted
tree with a matching at each leaf, a queried man at each internal node, and a nonempty set of
lists on each edge; the edge sets at a node are disjoint, and their union equals the set on the
last edge leaving a node labeled with the queried man on the path from the root to that node, or
all lists if there is none. Every profile passes through exactly one leaf, giving the implemented
rule; two lists diverge at a node when they lie on different outgoing edges. Weak preference
under a list ranks the listed women in list order, above remaining single, above the unlisted
women, with unlisted women tied among themselves. The mechanism is obviously strategy-proof (OSP)
for `m` when, at every node querying `m`, any two profiles through that node whose `m`-lists
diverge give `m` a weakly preferred outcome under truth-telling; it is OSP when OSP for every
man, and a rule is OSP-implementable when it is the implemented rule of some OSP mechanism.
Finiteness is via `Fintype`; `DecidableEq` is a technical convenience.

Source: Itai Ashlagi and Yannai A. Gonczarowski, "Stable matching mechanisms are not obviously
strategy-proof", Journal of Economic Theory (2018), as numbered in the authors' arXiv version (v5),
Section 2, Definitions 1-4. https://doi.org/10.1016/j.jet.2018.07.001 -/
def_wanted obviouslyStrategyProofPredicates (M W : Type*) [Fintype M] [Fintype W]
  [DecidableEq M] [DecidableEq W] : Predicates M W

end WantedExt.GameTheory.ObviouslyStrategyProofMatchingWanted
