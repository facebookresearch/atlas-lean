/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormPerfectInfo
public import MathlibExt.GameTheory.SubgamePerfectEquilibrium
public import MathlibExt.GameTheory.ExtensiveFormGame.PerfectRecallOccurrence

/-! # Singleton-information embedding of perfect-information trees

Each label denotes a decision occurrence of its own player. There are no
choices at another player's nodes, chance nodes, or leaves. In particular,
the full pure plan includes genuine off-path decisions without padding.

The general n-player construction and proofs here are derived from the
pinned Lean definitions and lemmas. The chapter headings give background.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’.
-/

@[expose] public section

namespace MathlibExt.GameTheory.PerfectInfoChanceGame

open Function
open ExtensiveFormGame

universe u
variable {ι : Type u}

/-- Decision occurrences owned by a particular player. A label records the
whole path to its node, including actions outside that player's control.

Derived here by indexing each branch and including the root only for its owner.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’. -/
def OwnedInfo : PerfectInfoChanceGame ι → ι → Type
  | .leaf _, _ => Empty
  | .node j child, i => PLift (i = j) ⊕ (Σ a, OwnedInfo (child a) i)
  | .chance _ child, i => Σ a, OwnedInfo (child a) i

/-- Legal actions at an owned occurrence, with the original branching arity.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’. -/
def OwnedAct : (t : PerfectInfoChanceGame ι) → (i : ι) → t.OwnedInfo i → Type
  | .leaf _, _, h => nomatch h
  | .node _ (n := n) _, _, .inl _ => Fin (n + 1)
  | .node _ child, i, .inr ⟨a, h⟩ => OwnedAct (child a) i h
  | .chance _ child, i, ⟨a, h⟩ => OwnedAct (child a) i h

/-- Each player's information-label type is finite.

Derived here by structural induction over the finite branches.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’. -/
instance (t : PerfectInfoChanceGame ι) (i : ι) : Finite (t.OwnedInfo i) := by
  induction t with
  | leaf _ => exact inferInstanceAs (Finite Empty)
  | node j child ih =>
    let : ∀ a, Finite ((child a).OwnedInfo i) := ih
    exact inferInstanceAs (Finite (PLift (i = j) ⊕ (Σ a, (child a).OwnedInfo i)))
  | chance law child ih =>
    let : ∀ a, Finite ((child a).OwnedInfo i) := ih
    exact inferInstanceAs (Finite (Σ a, (child a).OwnedInfo i))

/-- A finite enumeration of the owned information labels.

Derived here from their finiteness; the enumeration is not part of the embedding.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’. -/
noncomputable instance (t : PerfectInfoChanceGame ι) (i : ι) : Fintype (t.OwnedInfo i) :=
  Fintype.ofFinite _

/-- The legal action type at an owned occurrence is finite and nonempty.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’. -/
@[instance_reducible]
def ownedActFintype : (t : PerfectInfoChanceGame ι) → (i : ι) →
    (h : t.OwnedInfo i) → Fintype (t.OwnedAct i h)
  | .leaf _, _, h => nomatch h
  | .node _ _ , _, .inl _ => inferInstanceAs (Fintype (Fin _))
  | .node _ child, i, .inr ⟨a, h⟩ => ownedActFintype (child a) i h
  | .chance _ child, i, ⟨a, h⟩ => ownedActFintype (child a) i h

attribute [instance] ownedActFintype

/-- Every owned occurrence has an available action.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’. -/
instance (t : PerfectInfoChanceGame ι) (i : ι) (h : t.OwnedInfo i) : Nonempty (t.OwnedAct i h) := by
  induction t with
  | leaf _ => exact nomatch h
  | node j child ih =>
    rcases h with h | ⟨a, h⟩
    · exact ⟨(0 : Fin _)⟩
    · exact ih a h
  | chance law child ih =>
    obtain ⟨a, h⟩ := h
    exact ih a h

/-- The extensive form with one label per owned decision occurrence. Chance
probabilities and leaf payoffs are copied; no information cell is created
at a chance node or a leaf.

Derived here by prefixing the labels of the children with their branch.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’. -/
def toOwnedExtensive : (t : PerfectInfoChanceGame ι) → ExtensiveFormGame ι t.OwnedInfo t.OwnedAct
  | .leaf v => .terminal v
  | .node j child => .decision j (.inl ⟨rfl⟩) fun a =>
      (toOwnedExtensive (child a)).relabel (A' := (PerfectInfoChanceGame.node j child).OwnedAct)
        (fun _ h => .inr ⟨a, h⟩)
  | .chance law child => .chance law fun a =>
      (toOwnedExtensive (child a)).relabel (A' := (PerfectInfoChanceGame.chance law child).OwnedAct)
        (fun _ h => ⟨a, h⟩)

/-- Read a player's tree strategy as a plan on all their owned occurrences.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’. -/
def toOwnedPlan : (t : PerfectInfoChanceGame ι) → (i : ι) → t.Strategy i → PureStrategy t.OwnedAct i
  | .leaf _, _, _, h => nomatch h
  | .node _ _, _, s, .inl h => s.1 h.down
  | .node _ child, i, s, .inr ⟨a, h⟩ => toOwnedPlan (child a) i (s.2 a) h
  | .chance _ child, i, s, ⟨a, h⟩ => toOwnedPlan (child a) i (s a) h

/-- Read an extensive-form plan back as the original tree strategy.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’. -/
def ofOwnedPlan : (t : PerfectInfoChanceGame ι) → (i : ι) → PureStrategy t.OwnedAct i → t.Strategy i
  | .leaf _, _, _ => ()
  | .node _ child, i, s =>
    (fun h => s (.inl ⟨h⟩), fun a => ofOwnedPlan (child a) i (fun h => s (.inr ⟨a, h⟩)))
  | .chance _ child, i, s => fun a => ofOwnedPlan (child a) i (fun h => s ⟨a, h⟩)

/-- Pure strategies and full plans are canonically equivalent, including at
unreached nodes. Neither direction duplicates other players' choices.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’. -/
def ownedStrategyEquiv (t : PerfectInfoChanceGame ι) (i : ι) :
    t.Strategy i ≃ PureStrategy t.OwnedAct i where
  toFun := t.toOwnedPlan i
  invFun := t.ofOwnedPlan i
  left_inv := by
    induction t with
    | leaf _ => intro s; cases s; rfl
    | node j child ih =>
      intro s
      apply Prod.ext
      · rfl
      · funext a
        exact ih a (s.2 a)
    | chance law child ih =>
      intro s
      funext a
      exact ih a (s a)
  right_inv := by
    induction t with
    | leaf _ => intro s; funext h; exact nomatch h
    | node j child ih =>
      intro s
      funext h
      rcases h with h | ⟨a, h⟩
      · cases h; rfl
      · exact congrFun (ih a (fun g => s (.inr ⟨a, g⟩))) h
    | chance law child ih =>
      intro s
      funext h
      obtain ⟨a, h⟩ := h
      exact congrFun (ih a (fun g => s ⟨a, g⟩)) h

/-- The pure plan space is finite, by the tree's finite strategy type and
its canonical bijection to plans. This enumeration adds no extra choices.

Derived here by transporting the existing finite strategy enumeration.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’. -/
noncomputable instance (t : PerfectInfoChanceGame ι) (i : ι) :
    Fintype (PureStrategy t.OwnedAct i) := Fintype.ofEquiv (t.Strategy i) (t.ownedStrategyEquiv i)

end MathlibExt.GameTheory.PerfectInfoChanceGame
