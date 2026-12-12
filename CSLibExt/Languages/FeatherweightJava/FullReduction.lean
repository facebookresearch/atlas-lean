/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.FeatherweightJava.Soundness
import Cslib.Foundations.Relation.Preserves

/-!
# Unrestricted reduction in Featherweight Java

A field can be projected or a method invoked before the constructor arguments are values.
Any argument may step, regardless of its siblings or receiver. The existing call-by-value
strategy is included, so its progress decomposition gives progress here; preservation must
also cover the additional reductions. A failed cast *somewhere* does not imply normality.

Throughout, IPW denotes Igarashi, Pierce and Wadler, *Featherweight Java: A Minimal Core
Calculus for Java and GJ*, ACM TOPLAS 23(3), 396–450 (2001).
-/

@[expose] public section

namespace Cslib.FeatherweightJava

mutual
  /-- One unrestricted FJ reduction: project a field, substitute the receiver and actuals in
  a method body, or remove a cast when the object's class is a subtype of the target. All
  expression positions allow reduction; none of the computation rules require values.

Sources: [IPW (2001)](https://www.cis.upenn.edu/~bcpierce/papers/fj-toplas.pdf), §2.3, footnote 2
(p. 406), and Fig. 3. -/
  inductive FullStep (ct : ClassTable) : Expr → Expr → Prop where
    /-- Project the argument paired with the named field of the constructed class.

Sources: IPW (2001), Fig. 3, R-Field. -/
    | proj {C : CName} {es : Expr.Args} {fs : List (CName × FName)} {f : FName} {d : Expr} :
      fields ct C = some fs → fieldValue fs es f = some d → FullStep ct (.fld (.new C es) f) d
    /-- Dispatch on the constructed class and simultaneously substitute `this` and the actual
    arguments into the method body.

Sources: IPW (2001), Fig. 3, R-Invk. -/
    | invk {C : CName} {es ds : Expr.Args} {m : MName} {xs : List VName} {body : Expr} :
      mbody ct m C = some (xs, body) → xs.length = ds.length →
      FullStep ct (.invk (.new C es) m ds) (substMany ((thisVar, .new C es) :: zipArgs xs ds) body)
    /-- Remove a cast of an object construction to a supertype of its class.

Sources: IPW (2001), Fig. 3, R-Cast. -/
    | cast {C D : CName} {es : Expr.Args} : Subtype ct C D →
      FullStep ct (.cast D (.new C es)) (.new C es)
    /-- Reduce the receiver of a field access.

Sources: IPW (2001), §2.3, Fig. 3. -/
    | fldCongr {e e' : Expr} {f : FName} : FullStep ct e e' → FullStep ct (.fld e f) (.fld e' f)
    /-- Reduce the receiver of a method invocation without changing its arguments.

Sources: IPW (2001), §2.3, Fig. 3. -/
    | invkRecv {e e' : Expr} {m : MName} {ds : Expr.Args} :
      FullStep ct e e' → FullStep ct (.invk e m ds) (.invk e' m ds)
    /-- Reduce an invocation argument without first evaluating the receiver.

Sources: IPW (2001), §2.3, Fig. 3. -/
    | invkArgs {e : Expr} {m : MName} {ds ds' : Expr.Args} :
      FullArgsStep ct ds ds' → FullStep ct (.invk e m ds) (.invk e m ds')
    /-- Reduce any constructor argument, leaving the class unchanged.

Sources: IPW (2001), §2.3, Fig. 3. -/
    | newArgs {C : CName} {ds ds' : Expr.Args} :
      FullArgsStep ct ds ds' → FullStep ct (.new C ds) (.new C ds')
    /-- Reduce the subject of a cast without changing the target class.

Sources: IPW (2001), §2.3, Fig. 3. -/
    | castCongr {C : CName} {e e' : Expr} :
      FullStep ct e e' → FullStep ct (.cast C e) (.cast C e')

  /-- One expression in an argument list takes a full step; the other arguments are unchanged.
  In particular, reducing a later argument does not require a value at the head.

Sources: IPW (2001), §2.3, Fig. 3 (argument congruences). -/
  inductive FullArgsStep (ct : ClassTable) : Expr.Args → Expr.Args → Prop where
    /-- Step the first argument while keeping the tail fixed.

Sources: IPW (2001), §2.3, Fig. 3 (argument congruences). -/
    | head {e e' : Expr} {ds : Expr.Args} :
      FullStep ct e e' → FullArgsStep ct (.cons e ds) (.cons e' ds)
    /-- Step in the tail with an arbitrary unchanged first argument, not necessarily a value.

Sources: IPW (2001), §2.3, Fig. 3 (argument congruences). -/
    | tail {e : Expr} {ds ds' : Expr.Args} :
      FullArgsStep ct ds ds' → FullArgsStep ct (.cons e ds) (.cons e ds')
end

mutual
  /-- Every left-to-right call-by-value step is a step of the unrestricted relation.

Sources: [IPW (2001)](https://www.cis.upenn.edu/~bcpierce/papers/fj-toplas.pdf), §2.3, footnote 2
(p. 406), and Fig. 3; the inclusion is derived here. -/
  theorem Step.fullStep {ct : ClassTable} {e d : Expr} (h : Step ct e d) : FullStep ct e d :=
    match h with
    | .proj _ hf hp => .proj hf hp
    | .invk _ _ hm hl => .invk hm hl
    | .cast _ hs => .cast hs
    | .fldCongr hs => .fldCongr (Step.fullStep hs)
    | .invkRecv hs => .invkRecv (Step.fullStep hs)
    | .invkArgs _ hs => .invkArgs (ArgsStep.fullArgsStep hs)
    | .newArgs hs => .newArgs (ArgsStep.fullArgsStep hs)
    | .castCongr hs => .castCongr (Step.fullStep hs)

  /-- Every call-by-value argument-list step is an unrestricted argument-list step.

Sources: [IPW (2001)](https://www.cis.upenn.edu/~bcpierce/papers/fj-toplas.pdf), §2.3, footnote 2
(p. 406), and Fig. 3; the inclusion is derived here. -/
  theorem ArgsStep.fullArgsStep {ct : ClassTable} {es ds : Expr.Args} (h : ArgsStep ct es ds) :
      FullArgsStep ct es ds :=
    match h with
    | .head hs => .head (Step.fullStep hs)
    | .tail _ hs => .tail (ArgsStep.fullArgsStep hs)
end

/-- `Subexpression s e` means that `s` occurs in `e`, including at the root, in a receiver,
under a cast, or anywhere in an invocation or constructor argument list.

Sources: IPW (2001), §2.1 (syntax), §2.4, Theorems 2.4.2, 2.4.3 and 2.4.5. -/
inductive Subexpression (s : Expr) : Expr → Prop where
  /-- An expression occurs at its own root.

Sources: IPW (2001), §2.4, proof of Theorem 2.4.2. -/
  | root : Subexpression s s
  /-- An occurrence in the receiver occurs in the whole field access.

Sources: IPW (2001), Fig. 1 and Theorem 2.4.2. -/
  | fld {e : Expr} {f : FName} : Subexpression s e → Subexpression s (.fld e f)
  /-- An occurrence in the receiver occurs in the whole invocation.

Sources: IPW (2001), Fig. 1 and Theorem 2.4.2. -/
  | recv {e : Expr} {m : MName} {es : Expr.Args} : Subexpression s e →
      Subexpression s (.invk e m es)
  /-- An occurrence in any actual argument occurs in the whole invocation.

Sources: IPW (2001), Fig. 1 and Theorem 2.4.2. -/
  | arg {e a : Expr} {m : MName} {es : Expr.Args} : a ∈ es.toList → Subexpression s a →
      Subexpression s (.invk e m es)
  /-- An occurrence in any constructor argument occurs in the object construction.

Sources: IPW (2001), Fig. 1 and Theorem 2.4.2. -/
  | newArg {C : CName} {a : Expr} {es : Expr.Args} : a ∈ es.toList → Subexpression s a →
      Subexpression s (.new C es)
  /-- An occurrence in the operand occurs in the whole cast.

Sources: IPW (2001), Fig. 1 and Theorem 2.4.2. -/
  | cast {e : Expr} {C : CName} : Subexpression s e → Subexpression s (.cast C e)

private theorem arg_typed {ct : ClassTable} {Γ : Ctx} {a : Expr} {es : Expr.Args}
    {Bs : List CName} (ht : ArgsTyping ct Γ es Bs) (hm : a ∈ es.toList) : ∃ B, Typing ct Γ a B := by
  induction Bs generalizing es with
  | nil => cases ht; cases hm
  | cons B Bs ih =>
    cases ht with
    | cons he _ hs =>
      rcases List.mem_cons.mp hm with rfl | ha
      · exact ⟨_, he⟩
      · exact ih hs ha

/-- Every subexpression of a typed expression has a type in the same context; FJ expressions
have no binders.

Sources: IPW (2001), Fig. 2 and the proof of Theorem 2.4.2. -/
theorem Subexpression.typed {ct : ClassTable} {Γ : Ctx} {s e : Expr} {C : CName}
    (hs : Subexpression s e) (ht : Typing ct Γ e C) : ∃ A, Typing ct Γ s A := by
  induction hs generalizing C with
  | root => exact ⟨_, ht⟩
  | fld _ ih => obtain ⟨_, _, he, -⟩ := ht.fld_inv; exact ih he
  | recv _ ih => obtain ⟨_, _, he, -⟩ := ht.invk_inv; exact ih he
  | arg hm _ ih =>
    obtain ⟨_, _, _, _, ha⟩ := ht.invk_inv
    obtain ⟨_, he⟩ := arg_typed ha hm
    exact ih he
  | newArg hm _ ih =>
    obtain ⟨_, _, _, ha⟩ := ht.new_inv
    obtain ⟨_, he⟩ := arg_typed ha hm
    exact ih he
  | cast _ ih => obtain ⟨_, _, he⟩ := ht.cast_inv; exact ih he

/-- In any typed expression, each field access on a freshly constructed receiver finds the
named field, and each method invocation on such a receiver finds a body of matching arity.
The constructor's arguments need not be values, and the context need not be empty.

Sources: IPW (2001), §2.4, Theorem 2.4.2 (Progress), parts (1) and (2). -/
theorem Typing.fullProgress {ct : ClassTable} {Γ : Ctx} {e : Expr} {C : CName}
    (h : Typing ct Γ e C) :
    (∀ {K es f}, Subexpression (.fld (.new K es) f) e →
      ∃ fs, fields ct K = some fs ∧ ∃ A, (A, f) ∈ fs) ∧
    (∀ {K es m ds}, Subexpression (.invk (.new K es) m ds) e →
      ∃ xs body, mbody ct m K = some (xs, body) ∧ xs.length = ds.length) := by
  constructor
  · intro K es f hs
    obtain ⟨_, ht⟩ := hs.typed h
    exact Typing.fields_of_fld_new ht
  · intro K es m ds hs
    obtain ⟨_, ht⟩ := hs.typed h
    exact Typing.mbody_of_invk_new ht

mutual
  /-- In a valid class table, one unrestricted reduction preserves typing in the original
  context at a possibly smaller class.

Sources: IPW (2001), §2.4, Theorem 2.4.1 (Subject Reduction); Appendix A.1. -/
  theorem FullStep.preservation {ct : ClassTable} (hv : ValidTable ct) {Γ : Ctx}
      {e d : Expr} {C : CName} (hs : FullStep ct e d) (ht : Typing ct Γ e C) :
      ∃ A, Typing ct Γ d A ∧ Subtype ct A C :=
    match hs with
    | .proj hf hp => by
      obtain ⟨_, _, hr, hf', hm⟩ := ht.fld_inv
      obtain ⟨rfl, _, hf'', ha⟩ := hr.new_inv
      cases hf.symm.trans hf'
      cases hf.symm.trans hf''
      exact fieldValue_typing (hv.1.fieldNamesNodup _ _ hf) hm ha hp
    | .invk hm hl => by
      obtain ⟨_, _, hr, hmt, ha⟩ := ht.invk_inv
      obtain ⟨rfl, -⟩ := hr.new_inv
      obtain ⟨_, hsub, _, hret, hb⟩ := method_body_typing hv.2 hmt hm
      obtain ⟨A, hA, hle⟩ := Typing.subst_method_body hv.1 (hl.trans ha.length_eq) hb hr hsub ha
      exact ⟨A, hA, hle.trans hret⟩
    | .cast hsub => by
      obtain ⟨rfl, _, hr⟩ := ht.cast_inv
      obtain ⟨rfl, -⟩ := hr.new_inv
      exact ⟨_, hr, hsub⟩
    | .fldCongr hs => by
      obtain ⟨_, _, hr, hf, hm⟩ := ht.fld_inv
      obtain ⟨_, hr', hsub⟩ := hs.preservation hv hr
      obtain ⟨_, hf'⟩ := fields_of_subtype hv.1 hsub hf
      exact ⟨_, .field hr' hf' (List.mem_append_left _ hm), .refl⟩
    | .invkRecv hs => by
      obtain ⟨_, _, hr, hm, ha⟩ := ht.invk_inv
      obtain ⟨_, hr', hsub⟩ := hs.preservation hv hr
      exact ⟨_, .invk hr' (mtype_of_subtype hv.1 hsub hm) ha, .refl⟩
    | .invkArgs hs => by
      obtain ⟨_, _, hr, hm, ha⟩ := ht.invk_inv
      exact ⟨_, .invk hr hm (hs.preservation hv ha), .refl⟩
    | .newArgs hs => by
      obtain ⟨rfl, _, hf, ha⟩ := ht.new_inv
      exact ⟨_, .new hf (hs.preservation hv ha), .refl⟩
    | .castCongr hs => by
      obtain ⟨rfl, _, hr⟩ := ht.cast_inv
      obtain ⟨_, hr', -⟩ := hs.preservation hv hr
      exact ⟨_, hr'.recast, .refl⟩

  /-- A full step in a typed argument list preserves its list of expected parameter classes
  when the class table is valid.

Sources: IPW (2001), Appendix A.1, Theorem 2.4.1, argument congruence cases. -/
  theorem FullArgsStep.preservation {ct : ClassTable} (hv : ValidTable ct) {Γ : Ctx}
      {es ds : Expr.Args} {Bs : List CName} (hs : FullArgsStep ct es ds)
      (ht : ArgsTyping ct Γ es Bs) : ArgsTyping ct Γ ds Bs :=
    match hs, ht with
    | .head hs, .cons he hsub ha => by
      obtain ⟨_, he', hle⟩ := hs.preservation hv he
      exact .cons he' (hle.trans hsub) ha
    | .tail hs, .cons he hsub ha => .cons he hsub (hs.preservation hv ha)
end

/-- An expression contains a cast `(D) new K(es)` for which `K` is not a subtype of `D`.
The cast need not be outermost, and its argument list need not consist of values.

Sources: IPW (2001), §2.4, Theorem 2.4.3, with the failed subtype test from Fig. 3 (R-Cast). -/
def HasFailedCast (ct : ClassTable) (e : Expr) : Prop :=
  ∃ K D es, Subexpression (.cast D (.new K es)) e ∧ ¬ Subtype ct K D

private theorem lift_failed {ct : ClassTable} {e d : Expr}
    (lift : ∀ {s}, Subexpression s e → Subexpression s d) :
    HasFailedCast ct e → HasFailedCast ct d :=
  fun ⟨K, D, es, hs, hn⟩ => ⟨K, D, es, lift hs, hn⟩

mutual
  private theorem failed_of_stuck {ct : ClassTable} {e : Expr} (h : CastStuck ct e) :
      HasFailedCast ct e :=
    match h with
    | .cast _ hn => ⟨_, _, _, .root, hn⟩
    | .fldCongr hc => lift_failed (fun h => .fld h) (failed_of_stuck hc)
    | .invkRecv hc => lift_failed (fun h => .recv h) (failed_of_stuck hc)
    | .invkArgs _ ha => by
      obtain ⟨a, hm, hf⟩ := failed_arg_of_stuck ha
      exact lift_failed (fun h => .arg hm h) hf
    | .newArgs ha => by
      obtain ⟨a, hm, hf⟩ := failed_arg_of_stuck ha
      exact lift_failed (fun h => .newArg hm h) hf
    | .castCongr hc => lift_failed (fun h => .cast h) (failed_of_stuck hc)

  private theorem failed_arg_of_stuck {ct : ClassTable} {es : Expr.Args} (h : ArgsCastStuck ct es) :
      ∃ a ∈ es.toList, HasFailedCast ct a :=
    match h with
    | .head hc => ⟨_, List.mem_cons_self, failed_of_stuck hc⟩
    | .tail _ ha => by
      obtain ⟨a, hm, hf⟩ := failed_arg_of_stuck ha
      exact ⟨a, List.mem_cons_of_mem _ hm, hf⟩
end

/-- A closed, typed expression is a value, contains a failed cast, or admits an unrestricted
step. The last two alternatives need not be disjoint.

Sources: derived here from IPW (2001), §2.4, Theorems 2.4.2–2.4.3. -/
theorem Typing.value_or_failedCast_or_fullStep {ct : ClassTable} {e : Expr} {C : CName}
    (h : Typing ct (fun _ => none) e C) : Value e ∨ HasFailedCast ct e ∨ ∃ d, FullStep ct e d := by
  rcases h.progress with hv | hc | ⟨d, hs⟩
  · exact Or.inl hv
  · exact Or.inr (Or.inl (failed_of_stuck hc))
  · exact Or.inr (Or.inr ⟨d, hs.fullStep⟩)

/-- In a valid class table, a normal form reached by zero or more unrestricted steps from a
closed expression of type `C` is either a value typed at some subtype of `C` or an expression
containing a cast whose object's class is not a subtype of its target.

Sources: IPW (2001), §2.4, Theorem 2.4.3 (FJ Type Soundness); Fig. 3 (R-Cast). -/
theorem Typing.fullSoundness {ct : ClassTable} (hv : ValidTable ct) {e d : Expr} {C : CName}
    (h : Typing ct (fun _ => none) e C) (hs : Relation.ReflTransGen (FullStep ct) e d)
    (hn : Relation.Normal (FullStep ct) d) :
    (Value d ∧ ∃ A, Typing ct (fun _ => none) d A ∧ Subtype ct A C) ∨ HasFailedCast ct d := by
  obtain ⟨A, ht, hle⟩ := (Relation.preserves_reflTransGen_iff
      (P := fun x => ∃ A, Typing ct (fun _ => none) x A ∧ Subtype ct A C)).mpr
    (fun _ _ st ⟨_, ht, hle⟩ => by
      obtain ⟨B, hB, hsub⟩ := FullStep.preservation hv st ht
      exact ⟨B, hB, hsub.trans hle⟩) hs ⟨C, h, .refl⟩
  rcases ht.value_or_failedCast_or_fullStep with hval | hfail | hstep
  · exact Or.inl ⟨hval, A, ht, hle⟩
  · exact Or.inr hfail
  · exact (hn hstep).elim

end Cslib.FeatherweightJava
