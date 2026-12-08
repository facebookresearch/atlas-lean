/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.LTS.WSTS

@[expose] public section

namespace Cslib.Logic.WellStructuredTransitionSystemsWanted

/-- Characterizations of the existing well-structured transition system definition and its
associated order and transition notions. A preorder is a quasi-order, and well-quasi-ordering
is the increasing-pair condition on infinite sequences. Upward-closed sets, principal upper
sets, and bases have their membership and union descriptions. Predecessors are immediate
incoming steps, and reachability permits zero steps. A step relation admits a `Cslib.WSTS`
structure exactly when the preorder is well-quasi-ordered and upward compatible. Strong
compatibility requires one matching step. Finite branching is separate from the WSTS
conditions. Covering reaches a state above the target.

Source: A. Finkel and Ph. Schnoebelen, "Well-structured transition systems everywhere!",
Theoretical Computer Science 256(1–2):63–92, 2001, Definition 2.1, Section 2.1 (upward-closed
sets and bases), Section 2.2, Definition 2.5, Definition 4.4, and Section 3 (covering). -/
public theorem_wanted wellStructuredTransitionSystems_spec (S : Type*) [Preorder S]
    (step : S → S → Prop) :
    ((∀ s : S, s ≤ s) ∧ (∀ s t u : S, s ≤ t → t ≤ u → s ≤ u)) ∧
    (WellQuasiOrdered ((· ≤ ·) : S → S → Prop) ↔
      ∀ f : ℕ → S, ∃ i j : ℕ, i < j ∧ f i ≤ f j) ∧
    (∀ I : Set S, IsUpperSet I ↔
      ∀ x y : S, x ∈ I → x ≤ y → y ∈ I) ∧
    (∀ x y : S, y ∈ Set.Ici x ↔ x ≤ y) ∧
    (∀ I : Set S, IsUpperSet I → ∀ B : Set S,
      I = ⋃ x ∈ B, Set.Ici x ↔ ∀ y : S, y ∈ I ↔ ∃ x ∈ B, x ≤ y) ∧
    (∀ s x : S, x ∈ Relation.predecessors step s ↔ step x s) ∧
    (∀ s t : S, Relation.ReflTransGen step s t ↔
      t = s ∨ Relation.TransGen step s t) ∧
    ((∃ W : Cslib.WSTS S, W.step = step) ↔
      WellQuasiOrdered ((· ≤ ·) : S → S → Prop) ∧
        ∀ s₁ t₁ s₂ : S, s₁ ≤ t₁ → step s₁ s₂ →
          ∃ t₂ : S, Relation.ReflTransGen step t₁ t₂ ∧ s₂ ≤ t₂) ∧
    (Cslib.WSTS.StronglyCompatible step ↔
      ∀ s₁ t₁ s₂ : S, s₁ ≤ t₁ → step s₁ s₂ →
        ∃ t₂ : S, step t₁ t₂ ∧ s₂ ≤ t₂) ∧
    (Cslib.WSTS.FinitelyBranching step ↔
      ∀ s : S, (Relation.successors step s).Finite) ∧
    (∀ s t : S, Cslib.WSTS.CanCover step s t ↔
      ∃ t' : S, Relation.ReflTransGen step s t' ∧ t ≤ t')

end Cslib.Logic.WellStructuredTransitionSystemsWanted
