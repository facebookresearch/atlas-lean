/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.ModelTheory.Satisfiability
import Mathlib.Data.Finset.Union

@[expose] public section

/-!
# Finite undecidability of first-order theories

A theory is finitely undecidable when no finitely axiomatizable subtheory, in the same
language, has a decision procedure for its semantic consequences. A structure has the
property when its complete theory does. Here the decision procedure is measured by
`TM2Decidable` relative to the given primitive-recursive encoding of sentences, so the
same definitions also apply beyond finite signatures when such an encoding is supplied.

Compactness shows that it suffices to consider finite subsets of the original axioms:
even a finite axiomatization using other consequences can be replaced by a finite
subset with the same models. We take finite subsets to include the empty set, as in
Tyrrell's definitions without a nonemptiness condition.

Sources: Tyrrell, *Finite undecidability in NIP fields*, [Definition 1.3](https://arxiv.org/abs/2210.12729v4),
and *Finite undecidability in PAC and PRC fields*, [Definition 1.2](https://arxiv.org/abs/2212.12918v2).
-/

namespace FirstOrder.Language.Theory

open Cslib.Decidability Computability

universe u v w

variable {L : Language.{u, v}} {T U : L.Theory}

/-- The sentences that hold in every nonempty model of the theory. -/
def consequences (T : L.Theory) : L.Theory := {φ | T ⊨ᵇ φ}

/-- Adding axioms cannot remove consequences. -/
theorem consequences_mono (h : T ⊆ U) : T.consequences ⊆ U.consequences :=
  fun _ hφ => models_of_models_theory (fun _ hψ => models_sentence_of_mem (h hψ)) hφ

/-- A theory is finitely axiomatizable if some finite set of sentences in the same language
has exactly its consequences. That set need not initially be a subset of the theory. -/
def IsFinitelyAxiomatizable (T : L.Theory) : Prop :=
  ∃ A : Finset L.Sentence, consequences (A : L.Theory) = T.consequences

/-- By compactness, a finitely axiomatizable theory can use finitely many of its own axioms. -/
theorem IsFinitelyAxiomatizable.exists_finset_subset (h : T.IsFinitelyAxiomatizable) :
    ∃ A : Finset L.Sentence, (A : L.Theory) ⊆ T ∧
      consequences (A : L.Theory) = T.consequences := by
  classical
  obtain ⟨B, hB⟩ := h
  have hm (φ : B) : T ⊨ᵇ (φ : L.Sentence) := by
    have hφ : (φ : L.Sentence) ∈ consequences (B : L.Theory) := models_sentence_of_mem φ.property
    change (φ : L.Sentence) ∈ T.consequences
    rwa [← hB]
  choose A hA hφ using fun φ : B => models_iff_finset_models.mp (hm φ)
  let C : Finset L.Sentence := B.attach.biUnion A
  have hC : (C : L.Theory) ⊆ T := by
    intro ψ hψ
    obtain ⟨φ, _, hf⟩ := Finset.mem_biUnion.mp (show ψ ∈ C from hψ)
    exact hA φ hf
  refine ⟨C, hC, Set.Subset.antisymm (consequences_mono hC) ?_⟩
  intro ψ hψ
  have hψ' : ψ ∈ consequences (B : L.Theory) := hB.symm ▸ hψ
  refine models_of_models_theory (fun χ hχ => ?_) hψ'
  let φ : B := ⟨χ, hχ⟩
  apply consequences_mono (T := (A φ : L.Theory)) (U := (C : L.Theory)) _ (hφ φ)
  intro η hη
  exact Finset.mem_biUnion.mpr ⟨φ, Finset.mem_attach _ _, hη⟩

/-- A finite set of axioms is already a finite axiomatization of itself. -/
theorem isFinitelyAxiomatizable_coe_finset (A : Finset L.Sentence) :
    IsFinitelyAxiomatizable (A : L.Theory) := ⟨A, rfl⟩

section Computability

variable [Primcodable L.Sentence]

/-- A machine decides whether an arbitrary sentence is a semantic consequence of `T`. -/
def DecidableConsequences (T : L.Theory) : Prop :=
  TM2Decidable (· ∈ T.consequences)

/-- Equivalent presentations of a theory have the same decidability of consequences. -/
theorem decidableConsequences_congr (h : T.consequences = U.consequences) :
    T.DecidableConsequences ↔ U.DecidableConsequences := by
  unfold DecidableConsequences
  rw [h]

/-- Every finitely axiomatizable subtheory has undecidable consequences in the fixed language. -/
def FinitelyUndecidable (T : L.Theory) : Prop :=
  ∀ U : L.Theory, U ⊆ T → U.IsFinitelyAxiomatizable → ¬ U.DecidableConsequences

/-- Finite undecidability can be tested on just the finite subsets of the original axiom set. -/
theorem finitelyUndecidable_iff_finset : T.FinitelyUndecidable ↔
    ∀ A : Finset L.Sentence, (A : L.Theory) ⊆ T → ¬ DecidableConsequences (A : L.Theory) := by
  constructor
  · intro h A hA
    exact h (A : L.Theory) hA (isFinitelyAxiomatizable_coe_finset A)
  · intro h U hUT hU hu
    obtain ⟨A, hA, hc⟩ := hU.exists_finset_subset
    exact h A (hA.trans hUT) ((decidableConsequences_congr hc).mpr hu)

/-- Passing to a subtheory preserves finite undecidability. -/
theorem FinitelyUndecidable.of_subset (h : T.FinitelyUndecidable) (hUT : U ⊆ T) :
    U.FinitelyUndecidable := fun A hAU hA => h A (hAU.trans hUT) hA

/-- A finitely undecidable theory with decidable consequences is not finitely axiomatizable. -/
theorem FinitelyUndecidable.not_isFinitelyAxiomatizable (h : T.FinitelyUndecidable)
    (hd : T.DecidableConsequences) : ¬ T.IsFinitelyAxiomatizable :=
  fun hT => h T Set.Subset.rfl hT hd

/-- With no models the consequence predicate is constantly true, hence machine-decidable. -/
theorem decidableConsequences_of_not_isSatisfiable (h : ¬ T.IsSatisfiable) :
    T.DecidableConsequences := by
  have hall : ∀ φ : L.Sentence, φ ∈ T.consequences := by
    intro φ
    apply models_sentence_iff.mpr
    intro M
    exact (h ⟨M⟩).elim
  apply tm2Decidable_iff_computablePred.mpr
  refine ComputablePred.computable_iff.mpr ⟨fun _ => true, Computable.const true, ?_⟩
  funext φ
  simp [hall φ]

/-- Finite undecidability implies satisfiability: otherwise compactness gives an inconsistent
finite subtheory, whose consequences are decidable by always accepting. -/
theorem FinitelyUndecidable.isSatisfiable (h : T.FinitelyUndecidable) : T.IsSatisfiable := by
  by_contra hn
  have hf : ¬ T.IsFinitelySatisfiable := hn ∘ isSatisfiable_iff_isFinitelySatisfiable.mpr
  simp only [IsFinitelySatisfiable, not_forall] at hf
  obtain ⟨A, hA, hnA⟩ := hf
  exact finitelyUndecidable_iff_finset.mp h A hA (decidableConsequences_of_not_isSatisfiable hnA)

end Computability

end FirstOrder.Language.Theory

namespace FirstOrder.Language

universe u v w

/-- A nonempty structure is finitely undecidable when its complete theory is. -/
def StructureFinitelyUndecidable (L : Language.{u, v}) (M : Type w)
    [L.Structure M] [Nonempty M] [Primcodable L.Sentence] : Prop :=
  (L.completeTheory M).FinitelyUndecidable

end FirstOrder.Language
