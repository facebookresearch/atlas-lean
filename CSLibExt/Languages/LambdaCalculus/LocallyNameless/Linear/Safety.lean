/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.LocallyNameless.Linear.Typing
public import CSLibExt.Languages.TypeSafety

/-!
# Linear λ-calculus: call-by-value safety and an affine variant

Call-by-value dynamics for the linear λ-calculus of `Linear.Typing`, with progress, preservation
and type safety, and an affine variant of the typing judgment.

The dynamics is the substitution rule `(λx. e) v ↦ [v/x]e`, for `v` a value, with which section 3
of Pfenning's lecture notes opens. The notes observe that it works unchanged in the linear case
because of linear substitution (their Property 1, here `Typing.open_subst` and
`Typing.open₂_subst`). The remaining rules evaluate left to right: tensor pairs are eager and
additive pairs are lazy, as in section 2 of the notes. The global-environment dynamics of section 3
and its freedom-from-garbage theorem are not formalized here.

Safety is stated through the relation-level schema of `TypeSafety`
(`final_or_step_of_reflTransGen` and `not_stuck_of_reflTransGen`), from progress for closed terms
and preservation in every context. The structural schema `TypeSafety.StructuralTyping` is not
used: linear typing has no weakening, and its substitution lemma uses the substituted term's
context exactly once.

The affine judgment adds one weakening rule to the linear rules: unused hypotheses may be dropped
(section 2.1 and section 4 of the notes). Multiplicative premises still split the context, while
the two components of an additive pair share it, so a lazy additive pair such as `⟨x, x⟩` can
contain two syntactic occurrences of one variable; the judgment does not bound the number of
occurrences of a variable in a term.

## Main definitions

* `Value`: abstractions, tensor pairs of values, the multiplicative unit, additive pairs,
  injections of values and the additive unit.
* `Step`: one call-by-value step.
* `AffineTyping`: the linear rules plus weakening.

## Main statements

* `Value.not_step`: values do not step.
* `Step.preservation`: a step preserves the type, in every context.
* `Step.progress`: a closed typed term is a value or steps.
* `Typing.value_or_step_of_reflTransGen`, `Typing.not_stuck_of_reflTransGen`: type safety.
* `Typing.affine`: linear typing implies affine typing.

## References

* F. Pfenning, *Lecture Notes on Linear Functional Programming*, 15-814 Types and Programming
  Languages, Lecture 19, Carnegie Mellon University, Fall 2025: section 2 (typing; eager and lazy
  pairs), section 3 (the substitution rule and Property 1, linear substitution; progress and
  preservation after Theorem 2), section 2.1 and section 4 (affine typing).
  <http://www.cs.cmu.edu/afs/cs.cmu.edu/user/fp/www/courses/15814-f25/lectures/19-linfun.pdf>
-/

@[expose] public section

namespace Cslib

universe u v

namespace LambdaCalculus.LocallyNameless.Linear

variable {Var : Type u} {Base : Type v}

open Term Ty

/-! ### Values and steps -/

/-- **Values of the call-by-value linear λ-calculus**: abstractions, tensor pairs of values, the
multiplicative unit, additive pairs (which are lazy, so their components need not be values),
injections of values, and the additive unit. Abstractions and additive pairs are locally closed.
Variables are not values. -/
inductive Value : Term Var → Prop
  /-- An abstraction. -/
  | abs {t : Term Var} : (Term.abs t).LC → Value (.abs t)
  /-- A tensor pair of values. -/
  | pair {v w : Term Var} : Value v → Value w → Value (.pair v w)
  /-- The multiplicative unit. -/
  | unit : Value .unit
  /-- An additive pair. -/
  | lpair {t s : Term Var} : (Term.lpair t s).LC → Value (.lpair t s)
  /-- A left injection of a value. -/
  | inl {v : Term Var} : Value v → Value (.inl v)
  /-- A right injection of a value. -/
  | inr {v : Term Var} : Value v → Value (.inr v)
  /-- The additive unit. -/
  | lunit : Value .lunit

/-- **Call-by-value reduction of the linear λ-calculus**, one step, left to right. A β-redex
`(λx. t) v` steps to `t[v/x]` when the abstraction `λx. t` is locally closed and `v` is a value; a
tensor elimination of a pair of values substitutes both components; a unit elimination of the
unit continues with its body; a projection of an additive pair selects a component without
evaluating it; a sum elimination of an injected value substitutes it into the matching branch.
Otherwise an existing step of the selected operand lifts to the whole term, the operand being the
leftmost one that is not a value among: the function of an application and then its argument, the
components of a tensor pair, the payload of an injection, and the discriminants of the
eliminations. Nothing steps under a binder or inside an additive pair. -/
inductive Step : Term Var → Term Var → Prop
  /-- β: a locally closed abstraction applied to a value. -/
  | beta {t v : Term Var} : (Term.abs t).LC → Value v → Step (.app (.abs t) v) (t ^ v)
  /-- Reduce the function of an application. -/
  | appL {t t' s : Term Var} : Step t t' → Step (.app t s) (.app t' s)
  /-- Reduce the argument of an application whose function is a value. -/
  | appR {v s s' : Term Var} : Value v → Step s s' → Step (.app v s) (.app v s')
  /-- Reduce the first component of a tensor pair. -/
  | pairL {t t' s : Term Var} : Step t t' → Step (.pair t s) (.pair t' s)
  /-- Reduce the second component of a tensor pair whose first component is a value. -/
  | pairR {v s s' : Term Var} : Value v → Step s s' → Step (.pair v s) (.pair v s')
  /-- Reduce the discriminant of a tensor elimination. -/
  | casePair {t t' u : Term Var} : Step t t' → Step (.casePair t u) (.casePair t' u)
  /-- A tensor elimination of a pair of values substitutes both components. -/
  | casePairPair {v w u : Term Var} : Value v → Value w →
      Step (.casePair (.pair v w) u) (u.open₂ v w)
  /-- Reduce the discriminant of a unit elimination. -/
  | caseUnit {t t' u : Term Var} : Step t t' → Step (.caseUnit t u) (.caseUnit t' u)
  /-- A unit elimination of the unit continues with its body. -/
  | caseUnitUnit {u : Term Var} : Step (.caseUnit .unit u) u
  /-- Reduce the argument of a first projection. -/
  | proj₁ {t t' : Term Var} : Step t t' → Step (.proj₁ t) (.proj₁ t')
  /-- The first projection of an additive pair. -/
  | proj₁Pair {t s : Term Var} : Step (.proj₁ (.lpair t s)) t
  /-- Reduce the argument of a second projection. -/
  | proj₂ {t t' : Term Var} : Step t t' → Step (.proj₂ t) (.proj₂ t')
  /-- The second projection of an additive pair. -/
  | proj₂Pair {t s : Term Var} : Step (.proj₂ (.lpair t s)) s
  /-- Reduce the argument of a left injection. -/
  | inl {t t' : Term Var} : Step t t' → Step (.inl t) (.inl t')
  /-- Reduce the argument of a right injection. -/
  | inr {t t' : Term Var} : Step t t' → Step (.inr t) (.inr t')
  /-- Reduce the discriminant of a sum elimination. -/
  | casePlus {t t' u w : Term Var} : Step t t' → Step (.casePlus t u w) (.casePlus t' u w)
  /-- A sum elimination of a left-injected value continues with the left branch. -/
  | casePlusInl {v u w : Term Var} : Value v → Step (.casePlus (.inl v) u w) (u ^ v)
  /-- A sum elimination of a right-injected value continues with the right branch. -/
  | casePlusInr {v u w : Term Var} : Value v → Step (.casePlus (.inr v) u w) (w ^ v)
  /-- Reduce the discriminant of a zero elimination. -/
  | caseZero {t t' : Term Var} : Step t t' → Step (.caseZero t) (.caseZero t')

/-- **Values do not step.** If `v` is a value, there is no term `t'` with `Step v t'`. -/
theorem Value.not_step {v t' : Term Var} (hv : Value v) : ¬ Step v t' := by
  induction hv generalizing t' with
  | abs _ => intro h; cases h
  | pair _ _ ih₁ ih₂ =>
    intro h
    cases h with
    | pairL h => exact ih₁ h
    | pairR _ h => exact ih₂ h
  | unit => intro h; cases h
  | lpair _ => intro h; cases h
  | inl _ ih =>
    intro h
    cases h with
    | inl h => exact ih h
  | inr _ ih =>
    intro h
    cases h with
    | inr h => exact ih h
  | lunit => intro h; cases h

/-! ### Progress and preservation -/

/-- **Preservation.** When every finite set of names misses some name (`[HasFresh Var]`), a
call-by-value step preserves the type in every context: if `Γ ⊢ t ∶ A` and `t` steps to `t'`,
then `Γ ⊢ t' ∶ A`. -/
theorem Step.preservation [HasFresh Var] {Γ : Context Var (Ty Base)} {t t' : Term Var}
    {A : Ty Base} (hs : Step t t') (ht : Γ ⊢ t ∶ A) : Γ ⊢ t' ∶ A := by
  induction hs generalizing Γ A with
  | beta hlc hv =>
    obtain ⟨A', Γ₁, Γ₂, hsp, h₁, h₂⟩ := Typing.app_iff.1 ht
    obtain ⟨A'', B, hAB, L, hbody⟩ := Typing.abs_iff.1 h₁
    cases hAB
    exact (Typing.open_subst hbody h₂ hsp.symm.wf_append).perm hsp.symm.perm.symm
  | appL _ ih =>
    obtain ⟨A', Γ₁, Γ₂, hsp, h₁, h₂⟩ := Typing.app_iff.1 ht
    exact Typing.app hsp (ih h₁) h₂
  | appR _ _ ih =>
    obtain ⟨A', Γ₁, Γ₂, hsp, h₁, h₂⟩ := Typing.app_iff.1 ht
    exact Typing.app hsp h₁ (ih h₂)
  | pairL _ ih =>
    obtain ⟨A₁, B₁, Γ₁, Γ₂, rfl, hsp, h₁, h₂⟩ := Typing.pair_iff.1 ht
    exact Typing.pair hsp (ih h₁) h₂
  | pairR _ _ ih =>
    obtain ⟨A₁, B₁, Γ₁, Γ₂, rfl, hsp, h₁, h₂⟩ := Typing.pair_iff.1 ht
    exact Typing.pair hsp h₁ (ih h₂)
  | casePair _ ih =>
    obtain ⟨A₁, B₁, Γ₁, Δ, hsp, h₁, L, hu⟩ := Typing.casePair_iff.1 ht
    exact Typing.casePair L hsp (ih h₁) hu
  | casePairPair hv hw =>
    obtain ⟨A₁, B₁, Γ₁, Δ, hsp, h₁, L, hu⟩ := Typing.casePair_iff.1 ht
    obtain ⟨A₂, B₂, Γ₁₁, Γ₁₂, hAB, hsp₁, hv', hw'⟩ := Typing.pair_iff.1 h₁
    cases hAB
    have hp : Γ.Perm (Γ₁₁ ++ Γ₁₂ ++ Δ) := hsp.perm.trans (hsp₁.perm.append_right Δ)
    have hwf : (Γ₁₁ ++ Γ₁₂ ++ Δ)✓ := (List.perm_nodupKeys hp).1 hsp.wf
    exact (Typing.open₂_subst hu hv' hw' hwf).perm hp.symm
  | caseUnit _ ih =>
    obtain ⟨Γ₁, Δ, hsp, h₁, hu⟩ := Typing.caseUnit_iff.1 ht
    exact Typing.caseUnit hsp (ih h₁) hu
  | caseUnitUnit =>
    obtain ⟨Γ₁, Δ, hsp, h₁, hu⟩ := Typing.caseUnit_iff.1 ht
    obtain ⟨rfl, -⟩ := Typing.unit_iff.1 h₁
    exact hu.perm hsp.perm.symm
  | proj₁ _ ih =>
    obtain ⟨B, h⟩ := Typing.proj₁_iff.1 ht
    exact Typing.proj₁ (ih h)
  | proj₁Pair =>
    obtain ⟨B, h⟩ := Typing.proj₁_iff.1 ht
    obtain ⟨A₁, B₁, hAB, h₁, -⟩ := Typing.lpair_iff.1 h
    cases hAB
    exact h₁
  | proj₂ _ ih =>
    obtain ⟨B, h⟩ := Typing.proj₂_iff.1 ht
    exact Typing.proj₂ (ih h)
  | proj₂Pair =>
    obtain ⟨B, h⟩ := Typing.proj₂_iff.1 ht
    obtain ⟨A₁, B₁, hAB, -, h₂⟩ := Typing.lpair_iff.1 h
    cases hAB
    exact h₂
  | inl _ ih =>
    obtain ⟨A₁, B₁, rfl, h⟩ := Typing.inl_iff.1 ht
    exact Typing.inl (ih h)
  | inr _ ih =>
    obtain ⟨A₁, B₁, rfl, h⟩ := Typing.inr_iff.1 ht
    exact Typing.inr (ih h)
  | casePlus _ ih =>
    obtain ⟨A₁, B₁, Γ₁, Δ, hsp, h₁, L, hu, hw⟩ := Typing.casePlus_iff.1 ht
    exact Typing.casePlus L hsp (ih h₁) hu hw
  | casePlusInl hv =>
    obtain ⟨A₁, B₁, Γ₁, Δ, hsp, h₁, L, hu, -⟩ := Typing.casePlus_iff.1 ht
    obtain ⟨A₂, B₂, hAB, hv'⟩ := Typing.inl_iff.1 h₁
    cases hAB
    exact (Typing.open_subst hu hv' hsp.wf_append).perm hsp.perm.symm
  | casePlusInr hv =>
    obtain ⟨A₁, B₁, Γ₁, Δ, hsp, h₁, L, -, hw⟩ := Typing.casePlus_iff.1 ht
    obtain ⟨A₂, B₂, hAB, hv'⟩ := Typing.inr_iff.1 h₁
    cases hAB
    exact (Typing.open_subst hw hv' hsp.wf_append).perm hsp.perm.symm
  | caseZero _ ih =>
    obtain ⟨Γ₁, Δ, hsp, h₁⟩ := Typing.caseZero_iff.1 ht
    exact Typing.caseZero hsp (ih h₁)

private theorem canon_lolli {Γ : Context Var (Ty Base)} {t : Term Var} {A B : Ty Base}
    (hv : Value t) (ht : Γ ⊢ t ∶ (lolli A B)) :
    ∃ t₀, t = .abs t₀ ∧ (Term.abs t₀).LC := by
  cases hv with
  | abs hlc => exact ⟨_, rfl, hlc⟩
  | pair _ _ => obtain ⟨_, _, _, _, h, -⟩ := Typing.pair_iff.1 ht; cases h
  | unit => obtain ⟨-, h⟩ := Typing.unit_iff.1 ht; cases h
  | lpair _ => obtain ⟨_, _, h, -⟩ := Typing.lpair_iff.1 ht; cases h
  | inl _ => obtain ⟨_, _, h, -⟩ := Typing.inl_iff.1 ht; cases h
  | inr _ => obtain ⟨_, _, h, -⟩ := Typing.inr_iff.1 ht; cases h
  | lunit => obtain ⟨h, -⟩ := Typing.lunit_iff.1 ht; cases h

private theorem canon_tensor {Γ : Context Var (Ty Base)} {t : Term Var} {A B : Ty Base}
    (hv : Value t) (ht : Γ ⊢ t ∶ (tensor A B)) :
    ∃ v w, t = .pair v w ∧ Value v ∧ Value w := by
  cases hv with
  | abs _ => obtain ⟨_, _, h, -⟩ := Typing.abs_iff.1 ht; cases h
  | pair hv hw => exact ⟨_, _, rfl, hv, hw⟩
  | unit => obtain ⟨-, h⟩ := Typing.unit_iff.1 ht; cases h
  | lpair _ => obtain ⟨_, _, h, -⟩ := Typing.lpair_iff.1 ht; cases h
  | inl _ => obtain ⟨_, _, h, -⟩ := Typing.inl_iff.1 ht; cases h
  | inr _ => obtain ⟨_, _, h, -⟩ := Typing.inr_iff.1 ht; cases h
  | lunit => obtain ⟨h, -⟩ := Typing.lunit_iff.1 ht; cases h

private theorem canon_one {Γ : Context Var (Ty Base)} {t : Term Var}
    (hv : Value t) (ht : Γ ⊢ t ∶ one) : t = .unit := by
  cases hv with
  | abs _ => obtain ⟨_, _, h, -⟩ := Typing.abs_iff.1 ht; cases h
  | pair _ _ => obtain ⟨_, _, _, _, h, -⟩ := Typing.pair_iff.1 ht; cases h
  | unit => rfl
  | lpair _ => obtain ⟨_, _, h, -⟩ := Typing.lpair_iff.1 ht; cases h
  | inl _ => obtain ⟨_, _, h, -⟩ := Typing.inl_iff.1 ht; cases h
  | inr _ => obtain ⟨_, _, h, -⟩ := Typing.inr_iff.1 ht; cases h
  | lunit => obtain ⟨h, -⟩ := Typing.lunit_iff.1 ht; cases h

private theorem canon_with {Γ : Context Var (Ty Base)} {t : Term Var} {A B : Ty Base}
    (hv : Value t) (ht : Γ ⊢ t ∶ (.with A B)) :
    ∃ t₁ t₂, t = .lpair t₁ t₂ := by
  cases hv with
  | abs _ => obtain ⟨_, _, h, -⟩ := Typing.abs_iff.1 ht; cases h
  | pair _ _ => obtain ⟨_, _, _, _, h, -⟩ := Typing.pair_iff.1 ht; cases h
  | unit => obtain ⟨-, h⟩ := Typing.unit_iff.1 ht; cases h
  | lpair _ => exact ⟨_, _, rfl⟩
  | inl _ => obtain ⟨_, _, h, -⟩ := Typing.inl_iff.1 ht; cases h
  | inr _ => obtain ⟨_, _, h, -⟩ := Typing.inr_iff.1 ht; cases h
  | lunit => obtain ⟨h, -⟩ := Typing.lunit_iff.1 ht; cases h

private theorem canon_oplus {Γ : Context Var (Ty Base)} {t : Term Var} {A B : Ty Base}
    (hv : Value t) (ht : Γ ⊢ t ∶ (oplus A B)) :
    (∃ v, t = .inl v ∧ Value v) ∨ (∃ v, t = .inr v ∧ Value v) := by
  cases hv with
  | abs _ => obtain ⟨_, _, h, -⟩ := Typing.abs_iff.1 ht; cases h
  | pair _ _ => obtain ⟨_, _, _, _, h, -⟩ := Typing.pair_iff.1 ht; cases h
  | unit => obtain ⟨-, h⟩ := Typing.unit_iff.1 ht; cases h
  | lpair _ => obtain ⟨_, _, h, -⟩ := Typing.lpair_iff.1 ht; cases h
  | inl hv => exact Or.inl ⟨_, rfl, hv⟩
  | inr hv => exact Or.inr ⟨_, rfl, hv⟩
  | lunit => obtain ⟨h, -⟩ := Typing.lunit_iff.1 ht; cases h

private theorem canon_zero {Γ : Context Var (Ty Base)} {t : Term Var}
    (hv : Value t) (ht : Γ ⊢ t ∶ zero) : False := by
  cases hv with
  | abs _ => obtain ⟨_, _, h, -⟩ := Typing.abs_iff.1 ht; cases h
  | pair _ _ => obtain ⟨_, _, _, _, h, -⟩ := Typing.pair_iff.1 ht; cases h
  | unit => obtain ⟨-, h⟩ := Typing.unit_iff.1 ht; cases h
  | lpair _ => obtain ⟨_, _, h, -⟩ := Typing.lpair_iff.1 ht; cases h
  | inl _ => obtain ⟨_, _, h, -⟩ := Typing.inl_iff.1 ht; cases h
  | inr _ => obtain ⟨_, _, h, -⟩ := Typing.inr_iff.1 ht; cases h
  | lunit => obtain ⟨h, -⟩ := Typing.lunit_iff.1 ht; cases h

private theorem split_nil {Γ₁ Γ₂ : Context Var (Ty Base)} (h : Context.Split [] Γ₁ Γ₂) :
    Γ₁ = [] ∧ Γ₂ = [] := by
  have := List.nil_perm.1 h.perm
  exact List.append_eq_nil_iff.1 this

/-- **Progress.** A closed typed term is a value or takes a call-by-value step: if `[] ⊢ t ∶ A`,
then `t` is a value or `Step t t'` for some `t'`. -/
theorem Step.progress {t : Term Var} {A : Ty Base} (ht : ([] : Context Var (Ty Base)) ⊢ t ∶ A) :
    Value t ∨ ∃ t', Step t t' := by
  generalize eq : ([] : Context Var (Ty Base)) = Γ at ht
  induction ht with
  | var => cases eq
  | abs L h _ => exact Or.inl (Value.abs (Typing.lc (Typing.abs L h)))
  | app hsp h₁ h₂ ih₁ ih₂ =>
    subst eq
    obtain ⟨rfl, rfl⟩ := split_nil hsp
    right
    rcases ih₁ rfl with hv | ⟨t', ht'⟩
    · obtain ⟨t₀, rfl, hlc⟩ := canon_lolli hv h₁
      rcases ih₂ rfl with hv₂ | ⟨s', hs'⟩
      · exact ⟨_, Step.beta hlc hv₂⟩
      · exact ⟨_, Step.appR hv hs'⟩
    · exact ⟨_, Step.appL ht'⟩
  | pair hsp h₁ h₂ ih₁ ih₂ =>
    subst eq
    obtain ⟨rfl, rfl⟩ := split_nil hsp
    rcases ih₁ rfl with hv | ⟨t', ht'⟩
    · rcases ih₂ rfl with hv₂ | ⟨s', hs'⟩
      · exact Or.inl (Value.pair hv hv₂)
      · exact Or.inr ⟨_, Step.pairR hv hs'⟩
    · exact Or.inr ⟨_, Step.pairL ht'⟩
  | casePair L hsp h₁ _ ih₁ _ =>
    subst eq
    obtain ⟨rfl, rfl⟩ := split_nil hsp
    right
    rcases ih₁ rfl with hv | ⟨t', ht'⟩
    · obtain ⟨v, w, rfl, hv, hw⟩ := canon_tensor hv h₁
      exact ⟨_, Step.casePairPair hv hw⟩
    · exact ⟨_, Step.casePair ht'⟩
  | unit => exact Or.inl Value.unit
  | caseUnit hsp h₁ _ ih₁ _ =>
    subst eq
    obtain ⟨rfl, rfl⟩ := split_nil hsp
    right
    rcases ih₁ rfl with hv | ⟨t', ht'⟩
    · obtain rfl := canon_one hv h₁
      exact ⟨_, Step.caseUnitUnit⟩
    · exact ⟨_, Step.caseUnit ht'⟩
  | lpair h₁ h₂ _ _ => exact Or.inl (Value.lpair (Typing.lc (Typing.lpair h₁ h₂)))
  | proj₁ h₁ ih₁ =>
    right
    rcases ih₁ eq with hv | ⟨t', ht'⟩
    · obtain ⟨t₁, t₂, rfl⟩ := canon_with hv h₁
      exact ⟨_, Step.proj₁Pair⟩
    · exact ⟨_, Step.proj₁ ht'⟩
  | proj₂ h₁ ih₁ =>
    right
    rcases ih₁ eq with hv | ⟨t', ht'⟩
    · obtain ⟨t₁, t₂, rfl⟩ := canon_with hv h₁
      exact ⟨_, Step.proj₂Pair⟩
    · exact ⟨_, Step.proj₂ ht'⟩
  | inl _ ih =>
    rcases ih eq with hv | ⟨t', ht'⟩
    · exact Or.inl (Value.inl hv)
    · exact Or.inr ⟨_, Step.inl ht'⟩
  | inr _ ih =>
    rcases ih eq with hv | ⟨t', ht'⟩
    · exact Or.inl (Value.inr hv)
    · exact Or.inr ⟨_, Step.inr ht'⟩
  | casePlus L hsp h₁ _ _ ih₁ _ _ =>
    subst eq
    obtain ⟨rfl, rfl⟩ := split_nil hsp
    right
    rcases ih₁ rfl with hv | ⟨t', ht'⟩
    · rcases canon_oplus hv h₁ with ⟨v, rfl, hv'⟩ | ⟨v, rfl, hv'⟩
      · exact ⟨_, Step.casePlusInl hv'⟩
      · exact ⟨_, Step.casePlusInr hv'⟩
    · exact ⟨_, Step.casePlus ht'⟩
  | lunit _ => exact Or.inl Value.lunit
  | caseZero hsp h₁ ih₁ =>
    subst eq
    obtain ⟨rfl, rfl⟩ := split_nil hsp
    right
    rcases ih₁ rfl with hv | ⟨t', ht'⟩
    · exact (canon_zero hv h₁).elim
    · exact ⟨_, Step.caseZero ht'⟩

/-! ### Type safety -/

/-- **Type safety: closed typed terms reach only values or reducible terms.** When every finite set
of names misses some name (`[HasFresh Var]`), every term reached by call-by-value steps from a
closed typed term is a value or takes another step. This instantiates
`TypeSafety.final_or_step_of_reflTransGen` with `Step`, `Value` and closed typing. -/
theorem Typing.value_or_step_of_reflTransGen [HasFresh Var] {t t' : Term Var} {A : Ty Base}
    (ht : ([] : Context Var (Ty Base)) ⊢ t ∶ A) (hs : Relation.ReflTransGen Step t t') :
    Value t' ∨ ∃ t'', Step t' t'' := by
  exact Cslib.Languages.TypeSafety.final_or_step_of_reflTransGen Step Value
    (fun s (B : Ty Base) => ([] : Context Var (Ty Base)) ⊢ s ∶ B) (fun h => Step.progress h)
    (fun _ _ _ hab ha => hab.preservation ha) ht hs

/-- **Type safety: closed typed terms never get stuck.** When every finite set of names misses
some name (`[HasFresh Var]`), no term reached by call-by-value steps from a closed typed term is a
normal form that is not a value. This instantiates `TypeSafety.not_stuck_of_reflTransGen` with
`Step`, `Value` and closed typing. -/
theorem Typing.not_stuck_of_reflTransGen [HasFresh Var] {t t' : Term Var} {A : Ty Base}
    (ht : ([] : Context Var (Ty Base)) ⊢ t ∶ A) (hs : Relation.ReflTransGen Step t t') :
    ¬ (¬ Value t' ∧ Relation.Normal Step t') := by
  exact Cslib.Languages.TypeSafety.not_stuck_of_reflTransGen Step Value
    (fun s (B : Ty Base) => ([] : Context Var (Ty Base)) ⊢ s ∶ B) (fun h => Step.progress h)
    (fun _ _ _ hab ha => hab.preservation ha) ht hs

/-! ### The affine variant -/

/-- **Affine typing**: the rules of the linear judgment `Typing`, plus weakening, which drops
unused hypotheses. Multiplicative premises split the context and the components of an additive
pair share it, so a term may contain several syntactic occurrences of one variable, as in the
lazy pair `⟨x, x⟩`. The binder rules quantify over all names outside a finite set; when names are
exhausted (for example with a single name) that premise can be vacuous. -/
inductive AffineTyping : Context Var (Ty Base) → Term Var → Ty Base → Prop
  /-- Variable: the variable is the only hypothesis. -/
  | var {x : Var} {A : Ty Base} : AffineTyping [⟨x, A⟩] (fvar x) A
  /-- `⊸`-introduction. -/
  | abs {Γ : Context Var (Ty Base)} {A B : Ty Base} {t : Term Var} (L : Finset Var) :
      (∀ x ∉ L, AffineTyping (⟨x, A⟩ :: Γ) (t ^ fvar x) B) →
      AffineTyping Γ (.abs t) (lolli A B)
  /-- `⊸`-elimination: the context is partitioned. -/
  | app {Γ Γ₁ Γ₂ : Context Var (Ty Base)} {A B : Ty Base} {t s : Term Var} :
      Γ.Split Γ₁ Γ₂ → AffineTyping Γ₁ t (lolli A B) → AffineTyping Γ₂ s A →
      AffineTyping Γ (.app t s) B
  /-- `⊗`-introduction: the context is partitioned. -/
  | pair {Γ Γ₁ Γ₂ : Context Var (Ty Base)} {A B : Ty Base} {t s : Term Var} :
      Γ.Split Γ₁ Γ₂ → AffineTyping Γ₁ t A → AffineTyping Γ₂ s B →
      AffineTyping Γ (.pair t s) (tensor A B)
  /-- `⊗`-elimination: the context is partitioned; the body gains both components. -/
  | casePair {Γ Γ₁ Δ : Context Var (Ty Base)} {A B C : Ty Base} {t u : Term Var}
      (L : Finset Var) : Γ.Split Γ₁ Δ → AffineTyping Γ₁ t (tensor A B) →
      (∀ x ∉ L, ∀ y ∉ L, x ≠ y →
        AffineTyping (⟨y, B⟩ :: ⟨x, A⟩ :: Δ) (u.open₂ (fvar x) (fvar y)) C) →
      AffineTyping Γ (.casePair t u) C
  /-- `1`-introduction: the context is empty. -/
  | unit : AffineTyping [] .unit one
  /-- `1`-elimination: the context is partitioned. -/
  | caseUnit {Γ Γ₁ Δ : Context Var (Ty Base)} {C : Ty Base} {t u : Term Var} :
      Γ.Split Γ₁ Δ → AffineTyping Γ₁ t one → AffineTyping Δ u C →
      AffineTyping Γ (.caseUnit t u) C
  /-- `&`-introduction: both components share the context. -/
  | lpair {Γ : Context Var (Ty Base)} {A B : Ty Base} {t s : Term Var} :
      AffineTyping Γ t A → AffineTyping Γ s B → AffineTyping Γ (.lpair t s) (.with A B)
  /-- First `&`-elimination. -/
  | proj₁ {Γ : Context Var (Ty Base)} {A B : Ty Base} {t : Term Var} :
      AffineTyping Γ t (.with A B) → AffineTyping Γ (.proj₁ t) A
  /-- Second `&`-elimination. -/
  | proj₂ {Γ : Context Var (Ty Base)} {A B : Ty Base} {t : Term Var} :
      AffineTyping Γ t (.with A B) → AffineTyping Γ (.proj₂ t) B
  /-- Left `⊕`-introduction. -/
  | inl {Γ : Context Var (Ty Base)} {A B : Ty Base} {t : Term Var} :
      AffineTyping Γ t A → AffineTyping Γ (.inl t) (oplus A B)
  /-- Right `⊕`-introduction. -/
  | inr {Γ : Context Var (Ty Base)} {A B : Ty Base} {t : Term Var} :
      AffineTyping Γ t B → AffineTyping Γ (.inr t) (oplus A B)
  /-- `⊕`-elimination: the discriminant's context is separate; the branches share theirs. -/
  | casePlus {Γ Γ₁ Δ : Context Var (Ty Base)} {A B C : Ty Base} {t u w : Term Var}
      (L : Finset Var) : Γ.Split Γ₁ Δ → AffineTyping Γ₁ t (oplus A B) →
      (∀ x ∉ L, AffineTyping (⟨x, A⟩ :: Δ) (u ^ fvar x) C) →
      (∀ y ∉ L, AffineTyping (⟨y, B⟩ :: Δ) (w ^ fvar y) C) →
      AffineTyping Γ (.casePlus t u w) C
  /-- `⊤`-introduction: any well-formed context is discarded. -/
  | lunit {Γ : Context Var (Ty Base)} : Γ✓ → AffineTyping Γ .lunit top
  /-- `0`-elimination: the context beside the discriminant's is discarded. -/
  | caseZero {Γ Γ₁ Δ : Context Var (Ty Base)} {C : Ty Base} {t : Term Var} :
      Γ.Split Γ₁ Δ → AffineTyping Γ₁ t zero → AffineTyping Γ (.caseZero t) C
  /-- Weakening: the hypotheses `Δ` beside those used are dropped. -/
  | weaken {Γ Γ₁ Δ : Context Var (Ty Base)} {t : Term Var} {A : Ty Base} :
      Γ.Split Γ₁ Δ → AffineTyping Γ₁ t A → AffineTyping Γ t A

/-- **Linear terms are affine.** If `Γ ⊢ t ∶ A` in the linear judgment, then `t` has type `A` in
context `Γ` in the affine judgment. -/
theorem Typing.affine {Γ : Context Var (Ty Base)} {t : Term Var} {A : Ty Base} (h : Γ ⊢ t ∶ A) :
    AffineTyping Γ t A := by
  induction h with
  | var => exact .var
  | abs L _ ih => exact .abs L ih
  | app hs _ _ ih₁ ih₂ => exact .app hs ih₁ ih₂
  | pair hs _ _ ih₁ ih₂ => exact .pair hs ih₁ ih₂
  | casePair L hs _ _ iht ihu => exact .casePair L hs iht ihu
  | unit => exact .unit
  | caseUnit hs _ _ ih₁ ih₂ => exact .caseUnit hs ih₁ ih₂
  | lpair _ _ ih₁ ih₂ => exact .lpair ih₁ ih₂
  | proj₁ _ ih => exact .proj₁ ih
  | proj₂ _ ih => exact .proj₂ ih
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | casePlus L hs _ _ _ iht ihu ihv => exact .casePlus L hs iht ihu ihv
  | lunit hwf => exact .lunit hwf
  | caseZero hs _ ih => exact .caseZero hs ih

end LambdaCalculus.LocallyNameless.Linear

end Cslib
