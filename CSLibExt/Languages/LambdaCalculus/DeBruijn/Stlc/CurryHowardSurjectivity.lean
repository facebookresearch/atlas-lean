/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.CurryHoward

/-!
# Curry-Howard: implicational derivations are translations of terms, up to heterogeneous equality

`CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.CurryHoward` translates every intrinsically
typed de Bruijn term `t : Tm Γ A` into a natural-deduction derivation `t.toDerivation` of
`A.toProp` from the hypotheses `ctxHyps Γ`, in the natural deduction of CSLib v4.35 restored in
`Cslib.Logic.LegacyPL`. This module proves a converse for the implicational fragment, up to
heterogeneous equality of derivations, and shows that the translation forgets information.

* `IsImpProp`: propositions built from atoms by implication alone.
* `IsImplicational`: derivations that use only assumptions, implication introduction and
  implication elimination, at implicational propositions.
* `IsImplicational.exists_toDerivation_heq_of_indices_eq`: let `D` be a derivation in the
  implicational fragment, `Δ` a list context whose hypotheses are the hypotheses of `D`, and `B` a
  simple type whose proposition is the conclusion of `D`. Some term of type `B` in context `Δ` has
  a translation that is heterogeneously equal to `D`: it is `D` once the hypothesis set and the
  conclusion are identified through these two equalities.
* `IsImplicational.exists_ctx_type_term_heq_of_impHyps`: when every hypothesis of `D` is
  implicational, it returns such a context `Δ`, such a type `B`, the two equalities, and a term
  whose translation is heterogeneously equal to `D` in the same sense.
* `Tm.toDerivation_kTm_eq_kStarTm`, `Tm.toDerivation_not_injective_closed_arr_self_arr_self`: the
  closed terms `λx. λy. x` (`kTm`) and `λx. λy. y` (`kStarTm`) of type `A → A → A` are different
  but have the same translation, because a finite set of hypotheses cannot tell two hypotheses of
  the same type apart. So the translation of closed terms of type `A → A → A` is not injective.

These are Proposition 4.2.1(ii) and Remark 4.2.2 of M. H. Sørensen and P. Urzyczyn, *Lectures on
the Curry-Howard Isomorphism*, lecture notes, University of Copenhagen, 1998, Section 4.2, for
the implicational fragment of intuitionistic propositional logic. A mutually inverse
correspondence needs natural deduction with labelled hypotheses and is not formalized here.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.Stlc

open Cslib.Logic Cslib.Logic.LegacyPL InferenceSystem

universe u

variable {Base : Type u}

/-! ## Implicational propositions -/

/-- **Implicational propositions.** A proposition over atoms $\mathrm{Base}$ is implicational
when it is built from atoms by implication alone: every atom is implicational, and if $A$ and $B$
are implicational, so is $A \to B$. No conjunction or disjunction is implicational. -/
inductive IsImpProp : Proposition Base → Prop
  /-- An atom is implicational. -/
  | atom (b : Base) : IsImpProp (.atom b)
  /-- An implication between implicational propositions is implicational. -/
  | imp {A B : Proposition Base} : IsImpProp A → IsImpProp B → IsImpProp (.imp A B)

/-- **Distinct simple types denote distinct propositions.** Reading base types as atoms and
arrows as implications sends distinct simple types over base types $\mathrm{Base}$ to distinct
propositions: the map `Ty.toProp` is injective. -/
theorem Ty.toProp_injective : Function.Injective (Ty.toProp : Ty Base → Proposition Base) := by
  intro A B h
  induction A generalizing B with
  | base a =>
    cases B with
    | base b => cases h; rfl
    | arr B₁ B₂ => cases h
  | arr A₁ A₂ ih₁ ih₂ =>
    cases B with
    | base b => cases h
    | arr B₁ B₂ =>
      injection h with h₁ h₂
      rw [ih₁ h₁, ih₂ h₂]

/-- **Every implicational proposition is the proposition of a simple type.** If a proposition $A$
over atoms $\mathrm{Base}$ is implicational, then $A$ is the proposition `B.toProp` of some simple
type $B$ over base types $\mathrm{Base}$. -/
theorem IsImpProp.exists_toProp_eq {A : Proposition Base} (h : IsImpProp A) :
    ∃ B : Ty Base, B.toProp = A := by
  induction h with
  | atom b => exact ⟨.base b, rfl⟩
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨B₁, rfl⟩ := ih₁
    obtain ⟨B₂, rfl⟩ := ih₂
    exact ⟨.arr B₁ B₂, rfl⟩

/-! ## Two closed terms of type `A → A → A` -/

/-- **The combinator $K$.** At a simple type $A$, the closed term $\lambda x.\, \lambda y.\, x$ of
type $A \to A \to A$, which returns its first argument. -/
def kTm (A : Ty Base) : Tm [] (.arr A (.arr A A)) := .lam (.lam (.var (.succ .zero)))

/-- **The combinator $K^*$.** At a simple type $A$, the closed term $\lambda x.\, \lambda y.\, y$
of type $A \to A \to A$, which returns its second argument. -/
def kStarTm (A : Ty Base) : Tm [] (.arr A (.arr A A)) := .lam (.lam (.var .zero))

/-- **The combinators $K$ and $K^*$ are different terms.** For every simple type $A$, the closed
terms $\lambda x.\, \lambda y.\, x$ and $\lambda x.\, \lambda y.\, y$ of type $A \to A \to A$ are
different. -/
theorem kTm_ne_kStarTm (A : Ty Base) : kTm A ≠ kStarTm A := by
  intro h
  cases h

variable [DecidableEq Base]

/-! ## The implicational fragment of natural deduction -/

/-- **Derivations in the implicational fragment.** Assume equality of atoms is decidable, and let
$T$ be a theory. A natural-deduction derivation relative to $T$ lies in the implicational
fragment when it is built by three rules only, each at implicational propositions: the
assumption of an implicational proposition among the hypotheses; implication introduction that
discharges an implicational proposition, applied to a derivation in the fragment; and
implication elimination applied to two derivations in the fragment. A derivation that uses an
axiom of $T$, or a rule for conjunction or disjunction, is not in the fragment. -/
inductive IsImplicational {T : Theory Base} :
    {Γ : Ctx Base} → {A : Proposition Base} → T.Derivation Γ A → Prop
  /-- The assumption of an implicational hypothesis is in the fragment. -/
  | ass {Γ : Ctx Base} {A : Proposition Base} (h : A ∈ Γ) :
      IsImpProp A → IsImplicational (.ass h)
  /-- Implication introduction that discharges an implicational proposition, applied to a
  derivation in the fragment, is in the fragment. -/
  | implI {Γ : Ctx Base} {A B : Proposition Base} (D : T.Derivation (insert A Γ) B) :
      IsImpProp A → IsImplicational D → IsImplicational (.implI Γ D)
  /-- Implication elimination applied to two derivations in the fragment is in the fragment. -/
  | implE {Γ : Ctx Base} {A B : Proposition Base} (D₁ : T.Derivation Γ (.imp A B))
      (D₂ : T.Derivation Γ A) :
      IsImplicational D₁ → IsImplicational D₂ → IsImplicational (.implE D₁ D₂)

/-- **A derivation in the implicational fragment concludes an implicational proposition.**
Assume equality of atoms is decidable. If a natural-deduction derivation $D$ of a proposition
$A$, relative to a theory $T$, lies in the implicational fragment, then $A$ is implicational. -/
theorem IsImplicational.isImpProp {T : Theory Base} {Γ : Ctx Base} {A : Proposition Base}
    {D : T.Derivation Γ A} (h : IsImplicational D) : IsImpProp A := by
  induction h with
  | ass _ hA => exact hA
  | implI _ hA _ ih => exact .imp hA ih
  | implE _ _ _ _ ih₁ _ =>
    cases ih₁ with
    | imp _ hB => exact hB

/-- **A hypothesis of a context gives a variable.** Assume equality of base types is decidable.
If the proposition of a simple type $B$ is among the hypotheses of a context $\Delta$, then
$\Delta$ has a variable of type $B$. -/
theorem Var.nonempty_of_toProp_mem_ctxHyps {Δ : List (Ty Base)} {B : Ty Base}
    (h : B.toProp ∈ ctxHyps Δ) : Nonempty (Var Δ B) := by
  induction Δ with
  | nil => simp [ctxHyps] at h
  | cons C Δ ih =>
    rw [ctxHyps_cons, Finset.mem_insert] at h
    rcases h with h | h
    · obtain rfl := Ty.toProp_injective h
      exact ⟨.zero⟩
    · obtain ⟨x⟩ := ih h
      exact ⟨.succ x⟩

/-! ## Implicational derivations from terms -/

/-- **Curry-Howard, converse for the implicational fragment.** Assume equality of base types is
decidable. Let $D$ be a natural-deduction derivation of a proposition $A$ from hypotheses
$\Gamma$, relative to any theory, that lies in the implicational fragment. Then for every context
$\Delta$ whose hypotheses are exactly $\Gamma$ and every simple type $B$ whose proposition is
$A$, some term of type $B$ in context $\Delta$ has a translation by `Tm.toDerivation` that is
heterogeneously equal to $D$: it is $D$ once $\Gamma$ is identified with the hypotheses of
$\Delta$ and $A$ with the proposition of $B$ through these two equalities. This is a converse of
`curry_howard`, at the level of derivations. -/
theorem IsImplicational.exists_toDerivation_heq_of_indices_eq {T : Theory Base} {Γ : Ctx Base}
    {A : Proposition Base} {D : T.Derivation Γ A} (hD : IsImplicational D) {Δ : List (Ty Base)}
    (hΔ : ctxHyps Δ = Γ) {B : Ty Base} (hB : B.toProp = A) :
    ∃ t : Tm Δ B, HEq (t.toDerivation (T := T)) D := by
  induction hD generalizing Δ B with
  | ass h _ =>
    subst hΔ hB
    obtain ⟨x⟩ := Var.nonempty_of_toProp_mem_ctxHyps h
    exact ⟨.var x, HEq.rfl⟩
  | implI D' _ _ ih =>
    subst hΔ
    cases B with
    | base b => cases hB
    | arr C₁ C₂ =>
      injection hB with h₁ h₂
      subst h₁ h₂
      obtain ⟨body, hbody⟩ := ih (ctxHyps_cons C₁ Δ) rfl
      refine ⟨.lam body, heq_of_eq ?_⟩
      rw [Tm.toDerivation.eq_3]
      exact congrArg _ (eq_of_heq ((eqRec_heq_self _ _).trans hbody))
  | implE D₁ D₂ _ hD₂ ih₁ ih₂ =>
    subst hΔ hB
    obtain ⟨C, rfl⟩ := hD₂.isImpProp.exists_toProp_eq
    obtain ⟨f, hf⟩ : ∃ f : Tm Δ (.arr C B), HEq (f.toDerivation (T := T)) D₁ := ih₁ rfl rfl
    obtain ⟨u, hu⟩ := ih₂ rfl rfl
    refine ⟨.app f u, ?_⟩
    rw [Tm.toDerivation.eq_2, eq_of_heq hf, eq_of_heq hu]

/-- **Every implicational derivation is the translation of a term, up to heterogeneous equality.**
Assume equality of base types is decidable. Let $D$ be a natural-deduction derivation of a
proposition $A$ from hypotheses $\Gamma$, relative to any theory, that lies in the implicational
fragment, and assume every hypothesis in $\Gamma$ is implicational. Then there are a context
$\Delta$, a simple type $B$, equalities `ctxHyps Δ = Γ` and `B.toProp = A`, and a term of type $B$
in context $\Delta$ whose translation by `Tm.toDerivation` is heterogeneously equal to $D$: it is
$D$ once the hypotheses of $\Delta$ are identified with $\Gamma$ and the proposition of $B$ with
$A$ through the two returned equalities. -/
theorem IsImplicational.exists_ctx_type_term_heq_of_impHyps {T : Theory Base} {Γ : Ctx Base}
    {A : Proposition Base} {D : T.Derivation Γ A} (hD : IsImplicational D)
    (hΓ : ∀ φ ∈ Γ, IsImpProp φ) :
    ∃ (Δ : List (Ty Base)) (B : Ty Base), ctxHyps Δ = Γ ∧ B.toProp = A ∧
      ∃ t : Tm Δ B, HEq (t.toDerivation (T := T)) D := by
  have hctx : ∀ S : Ctx Base, (∀ φ ∈ S, IsImpProp φ) → ∃ Δ : List (Ty Base), ctxHyps Δ = S := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨[], rfl⟩
    | @insert φ S _ ih =>
      intro hS
      obtain ⟨Δ, hΔ⟩ := ih fun ψ hψ => hS ψ (Finset.mem_insert_of_mem hψ)
      obtain ⟨C, hC⟩ := (hS φ (Finset.mem_insert_self φ S)).exists_toProp_eq
      exact ⟨C :: Δ, by rw [ctxHyps_cons, hC, hΔ]⟩
  obtain ⟨Δ, hΔ⟩ := hctx Γ hΓ
  obtain ⟨B, hB⟩ := hD.isImpProp.exists_toProp_eq
  exact ⟨Δ, B, hΔ, hB, hD.exists_toDerivation_heq_of_indices_eq hΔ hB⟩

/-! ## Non-injectivity -/

/-- **The combinators $K$ and $K^*$ have the same translation.** Assume equality of base types is
decidable. For every simple type $A$ and every theory, `Tm.toDerivation` translates the closed
terms $\lambda x.\, \lambda y.\, x$ and $\lambda x.\, \lambda y.\, y$ of type $A \to A \to A$
into the same natural-deduction derivation: their two hypotheses of type $A$ become one
hypothesis of a finite set. -/
theorem Tm.toDerivation_kTm_eq_kStarTm {T : Theory Base} (A : Ty Base) :
    (kTm A).toDerivation (T := T) = (kStarTm A).toDerivation := by
  rfl

/-- **The Curry-Howard translation of closed terms of type $A \to A \to A$ is not injective.**
Assume equality of base types is decidable. For every simple type $A$ and every theory, the
translation `Tm.toDerivation` of closed terms of type $A \to A \to A$ into natural-deduction
derivations is not injective. -/
theorem Tm.toDerivation_not_injective_closed_arr_self_arr_self {T : Theory Base} (A : Ty Base) :
    ¬ Function.Injective (fun t : Tm [] (.arr A (.arr A A)) => t.toDerivation (T := T)) := by
  intro h
  exact kTm_ne_kStarTm A (h (Tm.toDerivation_kTm_eq_kStarTm A))

end Cslib.Languages.LambdaCalculus.Stlc
