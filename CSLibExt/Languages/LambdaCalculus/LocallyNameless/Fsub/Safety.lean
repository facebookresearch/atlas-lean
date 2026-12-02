/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.TypeSafety
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Fsub.Safety
import Cslib.Foundations.Relation.Preserves

/-!
# F-sub type safety through the schema

CSLib's locally nameless System F with bounded quantification (F-sub, here with `let` and sum
types) comes with progress for closed terms and preservation under its call-by-value reduction.
This module feeds those two theorems to the type-safety schema of `CSLibExt.Languages.TypeSafety`,
taking a closed term as the state and values as the final states: every term reachable from a
closed term of type `τ` is a value or takes a step, none is stuck, and each such term has type
`τ`. Values do not reduce, so the final states are terminal. The typing judgment satisfies the
structural-typing interface with term substitution and weakening at the head of a well-formed
context; type substitution is CSLib's `Typing.subst_ty`.

## References

* B. E. Aydemir, A. Bohannon, M. Fairbairn, J. N. Foster, B. C. Pierce, P. Sewell, D. Vytiniotis,
  G. Washburn, S. Weirich and S. Zdancewic, *Mechanized Metatheory for the Masses: The PoplMark
  Challenge*, TPHOLs 2005: Challenge 2A, Theorems 3.3 (preservation) and 3.4 (progress).
-/

@[expose] public section

namespace Cslib.LambdaCalculus.LocallyNameless.Fsub.Safety

open Cslib.LambdaCalculus.LocallyNameless.Fsub

variable {Var : Type*} [DecidableEq Var] [HasFresh Var]

omit [DecidableEq Var] [HasFresh Var] in
/-- **Values do not reduce.** A value of CSLib's F-sub has no call-by-value step. -/
theorem value_normal {t : Term Var} (h : t.Value) : Relation.Normal Term.Red t := by
  rintro ⟨t', hr⟩
  induction hr with
  | appₗ => cases h
  | appᵣ => cases h
  | tapp => cases h
  | abs => cases h
  | tabs => cases h
  | let_bind => cases h
  | let_body => cases h
  | inl _ ih => cases h with | inl hv => exact ih hv
  | inr _ ih => cases h with | inr hv => exact ih hv
  | case => cases h
  | case_inl => cases h
  | case_inr => cases h

/-- **Typed terms reach only values or reducible terms.** Every term reachable in any number of
call-by-value steps from a closed term of type `τ` is a value or takes a step. -/
theorem final_or_step {t t' : Term Var} {τ : Ty Var} (h : Typing [] t τ)
    (hr : Relation.ReflTransGen Term.Red t t') : t'.Value ∨ ∃ t'', Term.Red t' t'' := by
  exact Cslib.Languages.TypeSafety.final_or_step_of_reflTransGen Term.Red Term.Value
    (fun s (A : Ty Var) => Typing [] s A) (fun hs => Typing.progress hs)
    (fun _ _ _ hab ha => Typing.preservation ha hab) h hr

/-- **Typed terms never get stuck.** No term reachable in any number of call-by-value steps from
a closed term of type `τ` is a normal form that is not a value. -/
theorem not_stuck {t t' : Term Var} {τ : Ty Var} (h : Typing [] t τ)
    (hr : Relation.ReflTransGen Term.Red t t') :
    ¬ (¬ t'.Value ∧ Relation.Normal Term.Red t') := by
  exact Cslib.Languages.TypeSafety.not_stuck_of_reflTransGen Term.Red Term.Value
    (fun s (A : Ty Var) => Typing [] s A) (fun hs => Typing.progress hs)
    (fun _ _ _ hab ha => Typing.preservation ha hab) h hr

/-- **Syntactic soundness.** Every term reachable in any number of call-by-value steps from a
closed term of type `τ` has type `τ`, and is a value or takes a step; in particular a value it
reaches has type `τ`. -/
theorem typing_and_final_or_step {t t' : Term Var} {τ : Ty Var} (h : Typing [] t τ)
    (hr : Relation.ReflTransGen Term.Red t t') :
    Typing [] t' τ ∧ (t'.Value ∨ ∃ t'', Term.Red t' t'') := by
  have hp : Relation.Preserves Term.Red (fun s => Typing ([] : Env Var) s τ) :=
    fun _ _ hs ht => Typing.preservation ht hs
  exact ⟨Relation.preserves_reflTransGen_iff.mpr hp hr h, final_or_step h hr⟩

/-- **F-sub typing has the structural properties.** CSLib's F-sub typing judgment satisfies
`TypeSafety.StructuralTyping` when binding adds a term variable `x` of type `σ` at the head of the
context, instantiation is the substitution `t[x := s]`, a context `Γ` extends to every
well-formed context `Θ ++ Γ`, and weakening leaves terms unchanged. -/
theorem structuralTyping :
    Cslib.Languages.TypeSafety.StructuralTyping (Typing (Var := Var))
      (fun Γ (x : Var) σ => ⟨x, Binding.ty σ⟩ :: Γ) (fun t (x : Var) s => t[x := s])
      (fun Γ Δ => ∃ Θ, Δ = Θ ++ Γ ∧ Δ.Wf) (fun _ _ t => t) := by
  refine ⟨fun {Γ x A B e v} hbind hv => ?_, ?_⟩
  · simpa using Typing.subst_tm (Γ := []) (Δ := Γ) (X := x) (σ := A) (t := e) (τ := B) hbind hv
  · rintro Γ Δ t A ⟨Θ, rfl, hwf⟩ ht
    exact Typing.weaken_head ht hwf

end Cslib.LambdaCalculus.LocallyNameless.Fsub.Safety
