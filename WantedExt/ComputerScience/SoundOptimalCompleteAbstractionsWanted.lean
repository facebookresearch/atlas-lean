/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.GaloisConnection.Defs
public import Mathlib.Order.FixedPoints

@[expose] public section

namespace Cslib.AbstractInterpretation

/-- For four preorders `L₁`, `L₂`, `L₁'`, and `L₂'`, this record has five predicate fields. `sound`,
`optimal`, and `complete` each take a pair of monotone maps `c : L₁ →o L₁'` and `a : L₂ →o L₂'` and
return a proposition. `programSound` and `programComplete` each take monotone endomorphisms
`c : L₁ →o L₁` and `a : L₂ →o L₂` and return a proposition. The record itself imposes no laws on
these fields. -/
structure AbstractionPredicates (L₁ L₂ L₁' L₂' : Type*)
    [Preorder L₁] [Preorder L₂] [Preorder L₁'] [Preorder L₂'] where
  sound : (L₁ →o L₁') → (L₂ →o L₂') → Prop
  optimal : (L₁ →o L₁') → (L₂ →o L₂') → Prop
  complete : (L₁ →o L₁') → (L₂ →o L₂') → Prop
  programSound : (L₁ →o L₁) → (L₂ →o L₂) → Prop
  programComplete : (L₁ →o L₁) → (L₂ →o L₂) → Prop

/-- **Sound, optimal and complete abstractions.** Construct the five abstraction predicates
for arbitrary complete lattices and monotone abstraction and concretization maps. A Galois
connection is equivalent to the unit and counit inequalities; `GaloisConnection` expresses
the adjunction condition `α x ≤ y ↔ x ≤ γ y`.

For two Galois connections and monotone semantic and analysis transformers `c` and `a`,
soundness means `α' ∘ c ≤ a ∘ α` pointwise, optimality (also called best abstraction) means
`a = α' ∘ c ∘ γ`, and completeness means `a ∘ α ≤ α' ∘ c` pointwise. For endomorphisms,
program soundness means `α (lfp c) ≤ lfp a`, and program completeness means the reverse
inequality. Monotonicity is bundled in `OrderHom`; least fixed points use `OrderHom.lfp`.

Source: A. Møller and M. I. Schwartzbach, *Static Program Analysis*, Aarhus University,
October 15, 2026, §§12.2–12.5 and Exercise 12.17, https://cs.au.dk/~amoeller/spa/. -/
def_wanted soundOptimalCompleteAbstractions (L₁ L₂ L₁' L₂' : Type*)
    [CompleteLattice L₁] [CompleteLattice L₂] [CompleteLattice L₁'] [CompleteLattice L₂']
    (α : L₁ →o L₂) (γ : L₂ →o L₁) (α' : L₁' →o L₂') (γ' : L₂' →o L₁') :
    { p : AbstractionPredicates L₁ L₂ L₁' L₂' //
      (GaloisConnection α γ ↔
        (∀ x : L₁, x ≤ γ (α x)) ∧ (∀ y : L₂, α (γ y) ≤ y)) ∧
      (GaloisConnection α' γ' ↔
        (∀ x : L₁', x ≤ γ' (α' x)) ∧ (∀ y : L₂', α' (γ' y) ≤ y)) ∧
      (GaloisConnection α γ → GaloisConnection α' γ' →
        ∀ (c : L₁ →o L₁') (a : L₂ →o L₂'),
          (p.sound c a ↔ ∀ x : L₁, α' (c x) ≤ a (α x)) ∧
          (p.optimal c a ↔ a = α'.comp (c.comp γ)) ∧
          (p.complete c a ↔ ∀ x : L₁, a (α x) ≤ α' (c x))) ∧
      (GaloisConnection α γ → ∀ (c : L₁ →o L₁) (a : L₂ →o L₂),
        (p.programSound c a ↔ α (OrderHom.lfp c) ≤ OrderHom.lfp a) ∧
        (p.programComplete c a ↔ OrderHom.lfp a ≤ α (OrderHom.lfp c))) }

end Cslib.AbstractInterpretation
