/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.CurryHowardSurjectivity

/-!
# Tests for Curry-Howard surjectivity

Positive examples recover hand-built derivations of `a → a` and of modus ponens as translations
of terms, up to heterogeneous equality. From the modus ponens derivation from the finite
hypothesis set `{a, a → b}` alone, with no list context or type supplied, they recover a context
that holds exactly `a` and `a → b`, in an order the test does not fix, the type `b`, and a term
whose translation is the derivation. They also recover a term from a derivation of `a → a → a`
whose inner implication introduction discharges a hypothesis that is already present, and check
that the closed terms `λx. λy. x` and `λx. λy. y` at a base type are different terms with the
same translation.

Negative examples: a derivation of `a` from the hypothesis `a` by a detour through conjunction,
in minimal logic, has the context and conclusion of a term of type `a` in context `[a]`, but it
is outside the implicational fragment and the translation of no such term, so the fragment
hypothesis is needed even in a theory with no axioms. A derivation by an axiom of the theory is
also outside the fragment and the translation of no term, although terms of its type in its
context exist. A derivation by conjunction introduction is outside the fragment, and no list
context has a conjunction among its hypotheses.
-/

open scoped CslibStlc
open Cslib.Logic Cslib.Logic.LegacyPL InferenceSystem

namespace Cslib.Languages.LambdaCalculus.Stlc

namespace CurryHowardSurjectivityTests

/-- A base type. -/
abbrev a : Ty Nat := .base 0

/-- A second base type, distinct from `a`. -/
abbrev b : Ty Nat := .base 1

/-- The derivation of `a → a` in minimal logic: assume `a`, then discharge it. -/
def idDeriv : (Theory.MPL Nat).Derivation ∅ (a ⇒ a).toProp :=
  .implI ∅ (.ass (Finset.mem_insert_self _ _))

/-- The derivation of `a → a` is in the implicational fragment. -/
theorem idDeriv_isImplicational : IsImplicational idDeriv := by
  exact .implI _ (.atom 0) (.ass _ (.atom 0))

/-- The derivation of `a → a` is the translation of a closed term, up to heterogeneous equality. -/
theorem idDeriv_image :
    ∃ t : Tm [] (a ⇒ a), HEq (t.toDerivation (T := Theory.MPL Nat)) idDeriv := by
  exact idDeriv_isImplicational.exists_toDerivation_heq_of_indices_eq rfl rfl

/-- Modus ponens from the hypotheses `a → b` and `a`, by implication elimination. -/
def mpDeriv : (Theory.MPL Nat).Derivation (ctxHyps [a ⇒ b, a]) b.toProp :=
  .implE (A := a.toProp) (.ass (by decide)) (.ass (by decide))

/-- Modus ponens is the translation of a term in the context `[a ⇒ b, a]`, up to heterogeneous
equality. -/
theorem mpDeriv_image :
    ∃ t : Tm [a ⇒ b, a] b, HEq (t.toDerivation (T := Theory.MPL Nat)) mpDeriv := by
  have h : IsImplicational mpDeriv :=
    .implE _ _ (.ass _ (.imp (.atom 0) (.atom 1))) (.ass _ (.atom 0))
  exact h.exists_toDerivation_heq_of_indices_eq rfl rfl

/-- Modus ponens from the finite hypothesis set `{a, a → b}`, given as a set and not as the
hypotheses of a list context. -/
def mpSetDeriv : (Theory.MPL Nat).Derivation {a.toProp, (a ⇒ b).toProp} b.toProp :=
  .implE (A := a.toProp) (.ass (by decide)) (.ass (by decide))

/-- Modus ponens from the set `{a, a → b}` is in the implicational fragment. -/
theorem mpSetDeriv_isImplicational : IsImplicational mpSetDeriv := by
  exact .implE _ _ (.ass _ (.imp (.atom 0) (.atom 1))) (.ass _ (.atom 0))

/-- Context and type reconstruction from a finite sequent. From the modus ponens derivation from
the set `{a, a → b}` alone, with no list context or type supplied, the existential theorem returns
a list context whose hypotheses are that set and which holds exactly `a` and `a → b`, in an order
this test does not fix, the type `b`, and a term whose translation is heterogeneously equal to the
derivation. -/
theorem mpSetDeriv_reconstruct :
    ∃ (Δ : List (Ty Nat)) (t : Tm Δ b), ctxHyps Δ = {a.toProp, (a ⇒ b).toProp} ∧
      (∀ C : Ty Nat, C ∈ Δ ↔ C = a ∨ C = a ⇒ b) ∧
      HEq (t.toDerivation (T := Theory.MPL Nat)) mpSetDeriv := by
  have hΓ : ∀ φ ∈ ({a.toProp, (a ⇒ b).toProp} : Ctx Nat), IsImpProp φ := by
    intro φ hφ
    rw [Finset.mem_insert, Finset.mem_singleton] at hφ
    rcases hφ with rfl | rfl
    · exact .atom 0
    · exact .imp (.atom 0) (.atom 1)
  obtain ⟨Δ, B, hΔ, hB, t, ht⟩ :=
    mpSetDeriv_isImplicational.exists_ctx_type_term_heq_of_impHyps hΓ
  obtain rfl := Ty.toProp_injective hB
  refine ⟨Δ, t, hΔ, fun C => ?_, ht⟩
  have hmem : C ∈ Δ ↔ C.toProp ∈ ctxHyps Δ := by
    rw [ctxHyps, List.mem_toFinset, List.mem_map]
    exact ⟨fun h => ⟨C, h, rfl⟩, fun ⟨C', h', e⟩ => Ty.toProp_injective e ▸ h'⟩
  rw [hmem, hΔ, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h => h.imp (fun e => Ty.toProp_injective e) (fun e => Ty.toProp_injective e),
    fun h => h.imp (congrArg Ty.toProp) (congrArg Ty.toProp)⟩

/-- A derivation of `a → a → a` whose inner implication introduction discharges `a` while `a` is
already a hypothesis: the set `insert a {a}` merges the two copies. -/
def kDeriv : (Theory.MPL Nat).Derivation ∅ (a ⇒ a ⇒ a).toProp :=
  .implI ∅ (.implI _ (.ass (Finset.mem_insert_self _ _)))

/-- The derivation `kDeriv` is in the implicational fragment. -/
theorem kDeriv_isImplicational : IsImplicational kDeriv := by
  exact .implI _ (.atom 0) (.implI _ (.atom 0) (.ass _ (.atom 0)))

/-- The derivation `kDeriv`, whose inner introduction discharges a hypothesis that is already
present, is the translation of a closed term, up to heterogeneous equality. -/
theorem kDeriv_image :
    ∃ t : Tm [] (a ⇒ a ⇒ a), HEq (t.toDerivation (T := Theory.MPL Nat)) kDeriv := by
  exact kDeriv_isImplicational.exists_toDerivation_heq_of_indices_eq rfl rfl

/-- At the base type `a`, the closed terms `λx. λy. x` and `λx. λy. y` are different. -/
theorem kTm_ne_kStarTm_base : kTm a ≠ kStarTm a := by
  exact kTm_ne_kStarTm a

/-- At the base type `a`, the closed terms `λx. λy. x` and `λx. λy. y` have the same translation
in minimal logic. -/
theorem toDerivation_kTm_eq_kStarTm_base :
    (kTm a).toDerivation (T := Theory.MPL Nat) = (kStarTm a).toDerivation := by
  exact Tm.toDerivation_kTm_eq_kStarTm a

/-- A derivation of `a ∧ a` from the hypothesis `a`, by conjunction introduction. -/
def andDeriv : (Theory.MPL Nat).Derivation {a.toProp} (.and a.toProp a.toProp) :=
  .andI (.ass (Finset.mem_singleton_self _)) (.ass (Finset.mem_singleton_self _))

/-- Conjunction introduction is outside the implicational fragment. -/
theorem andDeriv_not_isImplicational : ¬ IsImplicational andDeriv := by
  intro h
  cases h

/-- A minimal-logic derivation of `a` from the hypothesis `a` by a detour through conjunction,
`andE₁ (andI (ass h) (ass h))`. Its context and conclusion are those of a term of type `a` in
context `[a]`, so it meets both index equalities of the converse. -/
def detourDeriv : (Theory.MPL Nat).Derivation (ctxHyps [a]) a.toProp :=
  .andE₁ (B := a.toProp) (.andI (.ass (by decide)) (.ass (by decide)))

/-- The detour through conjunction is outside the implicational fragment. -/
theorem detourDeriv_not_isImplicational : ¬ IsImplicational detourDeriv := by
  intro h
  cases h

/-- In minimal logic, the detour through conjunction is the translation of no term of type `a` in
context `[a]`: the fragment hypothesis of the converse is needed even in a theory with no axioms. -/
theorem detourDeriv_not_mem_image :
    ∀ t : Tm [a] a, ¬ HEq (t.toDerivation (T := Theory.MPL Nat)) detourDeriv := by
  intro t h
  have h' := eq_of_heq h
  cases t with
  | var x => cases h'
  | app f u => cases h'

/-- The theory whose only axiom is the atom `0`. -/
def atomTheory : Theory Nat := {Proposition.atom 0}

/-- A derivation of `a` from the hypothesis `a` that uses the axiom of `atomTheory` instead of
the hypothesis. -/
def axDeriv : atomTheory.Derivation (ctxHyps [a]) a.toProp := .ax (Set.mem_singleton _)

/-- A derivation by an axiom of the theory is outside the implicational fragment. -/
theorem axDeriv_not_isImplicational : ¬ IsImplicational axDeriv := by
  intro h
  cases h

/-- The context `[a]` has a term of type `a`, its variable, so the next statement quantifies
over a nonempty type. -/
example : Tm [a] a := .var .zero

/-- A derivation by an axiom of the theory is the translation of no term of its type in its
context. -/
theorem axDeriv_not_mem_image :
    ∀ t : Tm [a] a, ¬ HEq (t.toDerivation (T := atomTheory)) axDeriv := by
  intro t h
  have h' := eq_of_heq h
  cases t with
  | var x => cases h'
  | app f u => cases h'

/-- No list context has the hypotheses `a` and `a ∧ a`: a conjunction is the proposition of no
simple type. This is why `IsImplicational.exists_ctx_type_term_heq_of_impHyps` asks for
implicational hypotheses. -/
theorem no_list_context_with_conjunction :
    ¬ ∃ Δ : List (Ty Nat), ctxHyps Δ = {a.toProp, Proposition.and a.toProp a.toProp} := by
  rintro ⟨Δ, hΔ⟩
  have hmem : Proposition.and a.toProp a.toProp ∈ ctxHyps Δ := by
    rw [hΔ]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [ctxHyps, List.mem_toFinset, List.mem_map] at hmem
  obtain ⟨C, -, hC⟩ := hmem
  cases C <;> cases hC

end CurryHowardSurjectivityTests

end Cslib.Languages.LambdaCalculus.Stlc
