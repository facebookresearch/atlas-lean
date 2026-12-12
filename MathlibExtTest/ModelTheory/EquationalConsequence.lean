/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.EquationalConsequence

/-! # Examples of E-algebras, equational consequence and rewriting -/

namespace EquationalConsequenceTest

open FirstOrder FirstOrder.Language FirstOrder.Language.EquationalLogic

variable {L : Language} {V : Type*} (E : Set (L.Term V × L.Term V))

/-- Every substitution instance of an equation is a rewrite step. -/
private theorem instance_step {l r : L.Term V} (h : (l, r) ∈ E) (σ : V → L.Term V) :
    RewriteStep E (l.subst σ) (r.subst σ) :=
  .rule h σ

/-- Rewrite steps are conversions, in both directions. -/
private theorem step_conversion {s t : L.Term V} (h : RewriteStep E s t) :
    Conversion E s t ∧ Conversion E t s :=
  ⟨Relation.ReflTransGen.single (Or.inl h), Relation.ReflTransGen.single (Or.inr h)⟩

/-- `≈_E` is reflexive. -/
private theorem consequence_refl (t : L.Term V) : EquationalConsequence.{_, _, _, 0} E t t :=
  fun _ _ _ _ => rfl

/-- Every equation of `E` is an equational consequence of `E`. -/
private theorem consequence_of_mem {s t : L.Term V} (h : (s, t) ∈ E) :
    EquationalConsequence.{_, _, _, 0} E s t :=
  fun _ _ hM x => hM.2 (s, t) h x

/-- Every nonempty structure is an algebra for the empty set of equations. -/
private theorem empty_eAlgebra (M : Type*) [L.Structure M] [Nonempty M] :
    IsEAlgebra (∅ : Set (L.Term V × L.Term V)) M :=
  ⟨inferInstance, fun _ he => absurd he (Set.notMem_empty _)⟩

/-- The empty set of equations has no rewrite steps, so it is convergent. -/
private theorem empty_convergent : IsConvergent (∅ : Set (L.Term V × L.Term V)) := by
  have hnone : ∀ s t : L.Term V, ¬ RewriteStep (∅ : Set (L.Term V × L.Term V)) s t := by
    intro s t h
    induction h with
    | rule h _ => exact absurd h (Set.notMem_empty _)
    | context _ _ _ _ ih => exact ih
  have hrefl : ∀ s t : L.Term V,
      Relation.ReflTransGen (RewriteStep (∅ : Set (L.Term V × L.Term V))) s t → s = t := by
    intro s t h
    induction h with
    | refl => rfl
    | tail _ hst _ => exact absurd hst (hnone _ _)
  refine ⟨fun a b c hb hc => ⟨a, ?_, ?_⟩, ⟨fun a => ⟨a, fun b hb => absurd hb (hnone a b)⟩⟩⟩
  · rw [hrefl a b hb]
  · rw [hrefl a c hc]

end EquationalConsequenceTest
