/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.FeatherweightJava.FullReduction
import Cslib.Foundations.Relation.Preserves

/-!
# Cast-safe Featherweight Java programs

Only the cast rule changes in the safe fragment. We keep ordinary typing and check recursively
that each cast can use T-UCast: its subject has a type below the target, and the subject's own
casts pass the same check. Checking the expression alone would not suffice: dispatch can bring
a cast from a method body into the expression.

IPW denotes Igarashi, Pierce and Wadler, *Featherweight Java: A Minimal Core Calculus for Java
and GJ*, ACM TOPLAS 23(3), 396–450 (2001).
-/

@[expose] public section

namespace Cslib.FeatherweightJava

mutual
  /-- Every cast in an expression has a subject typable below its target in `Γ`: recurse
  through all children, and at `(C) e` additionally require `Γ ⊢ e : D` for some `D <: C`.
  For an already typed expression this permits choosing T-UCast at every cast, since all
  three cast rules assign the same result class.

Sources: IPW (2001), Fig. 2 (T-UCast), §2.4 (definition before Theorem 2.4.4). -/
  def UpcastsOnly (ct : ClassTable) (Γ : Ctx) : Expr → Prop
    | .var _ => True
    | .fld e _ => UpcastsOnly ct Γ e
    | .invk e _ ds => UpcastsOnly ct Γ e ∧ ArgsUpcastsOnly ct Γ ds
    | .new _ es => ArgsUpcastsOnly ct Γ es
    | .cast C e => UpcastsOnly ct Γ e ∧ ∃ D, Typing ct Γ e D ∧ Subtype ct D C

  /-- Every expression in the argument list passes the recursive upcast check in `Γ`;
  the empty list passes unconditionally.

Sources: IPW (2001), Fig. 2 and §2.4 (cast safety), lifted to argument lists. -/
  def ArgsUpcastsOnly (ct : ClassTable) (Γ : Ctx) : Expr.Args → Prop
    | .nil => True
    | .cons e es => UpcastsOnly ct Γ e ∧ ArgsUpcastsOnly ct Γ es
end

/-- A cast-safe program has a valid class table, all declared method bodies use only upcasts
in their declaring contexts, and its expression is typed and uses only upcasts in `Γ`.

Sources: IPW (2001), §2.4, definition of cast safety preceding Theorem 2.4.4. -/
structure CastSafe (ct : ClassTable) (Γ : Ctx) (e : Expr) : Prop where
  /-- The table is structurally well formed and its constructors and methods typecheck.

Sources: IPW (2001), §§2.1–2.2, Figs. 1–2. -/
  valid : ValidTable ct
  /-- All method bodies, in the context of their declaring class and parameters, use only upcasts.

Sources: IPW (2001), §2.4, definition of cast safety. -/
  methods : ∀ cd ∈ ct, ∀ p ∈ cd.methods, UpcastsOnly ct (contextOf cd.name p.2.params) p.2.body
  /-- The expression has some type in the given context.

Sources: IPW (2001), §2.4, definition of cast safety. -/
  typed : ∃ C, Typing ct Γ e C
  /-- Every cast in the expression can use T-UCast in the given context.

Sources: IPW (2001), §2.4, definition of cast safety. -/
  upcasts : UpcastsOnly ct Γ e

private theorem upcasts_arg {ct : ClassTable} {Γ : Ctx} {a : Expr} {es : Expr.Args}
    (ha : ArgsUpcastsOnly ct Γ es) (hm : a ∈ es.toList) : UpcastsOnly ct Γ a := by
  induction es using Expr.Args.rec (motive_1 := fun _ => True) with
  | nil => cases hm
  | cons h t _ ih =>
    rcases List.mem_cons.mp hm with rfl | hin
    · exact ha.1
    · exact ih ha.2 hin
  | _ => trivial

private theorem upcasts_subexpr {ct : ClassTable} {Γ : Ctx} {s e : Expr}
    (hs : Subexpression s e) (h : UpcastsOnly ct Γ e) : UpcastsOnly ct Γ s := by
  induction hs with
  | root => exact h
  | fld _ ih => exact ih h
  | recv _ ih => exact ih h.1
  | arg hm _ ih => exact ih (upcasts_arg h.2 hm)
  | newArg hm _ ih => exact ih (upcasts_arg h hm)
  | cast _ ih => exact ih h.1

/-- A cast of an object construction occurring anywhere in a cast-safe program must succeed:
its constructed class is a subtype of its target, even before the arguments are values.

Sources: IPW (2001), §2.4, Theorem 2.4.5 (Progress of Cast-Safe Programs). -/
theorem CastSafe.cast_progress {ct : ClassTable} {Γ : Ctx} {e : Expr} {C D : CName}
    {es : Expr.Args} (h : CastSafe ct Γ e) (hs : Subexpression (.cast D (.new C es)) e) :
    Subtype ct C D := by
  obtain ⟨_, A, ht, hsub⟩ := upcasts_subexpr hs h.upcasts
  obtain ⟨rfl, -⟩ := ht.new_inv
  exact hsub

private theorem field_upcasts {ct : ClassTable} {Γ : Ctx} {fs : List (CName × FName)}
    {es : Expr.Args} {f : FName} {d : Expr} (ha : ArgsUpcastsOnly ct Γ es)
    (hp : fieldValue fs es f = some d) : UpcastsOnly ct Γ d := by
  induction fs generalizing es with
  | nil => cases es <;> cases hp
  | cons p ps ih =>
    cases es with
    | nil => cases hp
    | cons e es =>
      change (if p.2 == f then some e else fieldValue ps es f) = some d at hp
      split at hp
      · cases hp; exact ha.1
      · exact ih ha.2 hp

private theorem zip_upcasts {ct : ClassTable} {Γ : Ctx} {xs : List VName} {es : Expr.Args}
    {p : VName × Expr} (ha : ArgsUpcastsOnly ct Γ es) (hm : p ∈ zipArgs xs es) :
    UpcastsOnly ct Γ p.2 := by
  induction xs generalizing es with
  | nil => cases hm
  | cons x xs ih =>
    cases es with
    | nil => cases hm
    | cons e es =>
      rcases List.mem_cons.mp hm with rfl | h
      · exact ha.1
      · exact ih ha.2 h

mutual
  private theorem subst_upcasts {ct : ClassTable} {Δ Γ : Ctx} {s : List (VName × Expr)}
      (hv : ∀ x, UpcastsOnly ct Γ (substMany s (.var x)))
      (ht : ∀ {e B}, Typing ct Δ e B → ∃ A, Typing ct Γ (substMany s e) A ∧ Subtype ct A B)
      (e : Expr) (h : UpcastsOnly ct Δ e) : UpcastsOnly ct Γ (substMany s e) :=
    match e with
    | .var x => hv x
    | .fld r _ => subst_upcasts hv ht r h
    | .invk r _ ds => ⟨subst_upcasts hv ht r h.1, subst_args_upcasts hv ht ds h.2⟩
    | .new _ es => subst_args_upcasts hv ht es h
    | .cast _ r => by
      obtain ⟨hr, _, hB, hle⟩ := h
      obtain ⟨A, hA, hsub⟩ := ht hB
      exact ⟨subst_upcasts hv ht r hr, A, hA, hsub.trans hle⟩

  private theorem subst_args_upcasts {ct : ClassTable} {Δ Γ : Ctx} {s : List (VName × Expr)}
      (hv : ∀ x, UpcastsOnly ct Γ (substMany s (.var x)))
      (ht : ∀ {e B}, Typing ct Δ e B → ∃ A, Typing ct Γ (substMany s e) A ∧ Subtype ct A B)
      (es : Expr.Args) (h : ArgsUpcastsOnly ct Δ es) : ArgsUpcastsOnly ct Γ (substArgs s es) :=
    match es with
    | .nil => trivial
    | .cons e es => ⟨subst_upcasts hv ht e h.1, subst_args_upcasts hv ht es h.2⟩
end

private theorem substituted_var_upcasts {ct : ClassTable} {Γ : Ctx} {s : List (VName × Expr)}
    (h : ∀ p ∈ s, UpcastsOnly ct Γ p.2) (x : VName) : UpcastsOnly ct Γ (substMany s (.var x)) := by
  simp only [substMany]
  cases hf : s.find? (fun p => p.1 == x) with
  | none => trivial
  | some p => exact h p (List.mem_of_find?_eq_some hf)

private theorem invocation_upcasts {ct : ClassTable} (hv : ValidTable ct)
    (hmeth : ∀ cd ∈ ct, ∀ p ∈ cd.methods, UpcastsOnly ct (contextOf cd.name p.2.params) p.2.body)
    {Γ : Ctx} {C K : CName} {es ds : Expr.Args} {m : MName} {xs : List VName} {body : Expr}
    (ht : Typing ct Γ (.invk (.new K es) m ds) C) (hm : mbody ct m K = some (xs, body))
    (hl : xs.length = ds.length) (h : UpcastsOnly ct Γ (.invk (.new K es) m ds)) :
    UpcastsOnly ct Γ (substMany ((thisVar, .new K es) :: zipArgs xs ds) body) := by
  obtain ⟨_, Bs, hr, hmt, ha⟩ := ht.invk_inv
  obtain ⟨rfl, -⟩ := hr.new_inv
  obtain ⟨cd, hc, hsub, hp⟩ := method_lookup_declaration hmt hm
  refine subst_upcasts (substituted_var_upcasts ?_) (fun ht' =>
    Typing.subst_method_body hv.1 (hl.trans ha.length_eq) ht' hr hsub ha) body (hmeth cd hc _ hp)
  intro p hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact h.1
  · exact zip_upcasts h.2 hmem

mutual
  private theorem step_upcasts {ct : ClassTable} (hv : ValidTable ct)
      (hm : ∀ cd ∈ ct, ∀ p ∈ cd.methods, UpcastsOnly ct (contextOf cd.name p.2.params) p.2.body)
      {Γ : Ctx} {e d : Expr} {C : CName} (hs : FullStep ct e d) (ht : Typing ct Γ e C)
      (h : UpcastsOnly ct Γ e) : UpcastsOnly ct Γ d :=
    match hs with
    | .proj _ hp => field_upcasts h hp
    | .invk hb hl => invocation_upcasts hv hm ht hb hl h
    | .cast _ => h.1
    | .fldCongr st => by
      obtain ⟨_, _, hr, -⟩ := ht.fld_inv
      have ih := step_upcasts hv hm st hr h
      exact ih
    | .invkRecv st => by
      obtain ⟨_, _, hr, -⟩ := ht.invk_inv
      exact ⟨step_upcasts hv hm st hr h.1, h.2⟩
    | .invkArgs st => by
      obtain ⟨_, _, _, _, ha⟩ := ht.invk_inv
      exact ⟨h.1, args_step_upcasts hv hm st ha h.2⟩
    | .newArgs st => by
      obtain ⟨_, _, _, ha⟩ := ht.new_inv
      exact args_step_upcasts hv hm st ha h
    | .castCongr st => by
      obtain ⟨hr, _, ht', hle⟩ := h
      obtain ⟨A, hA, hsub⟩ := st.preservation hv ht'
      exact ⟨step_upcasts hv hm st ht' hr, A, hA, hsub.trans hle⟩

  private theorem args_step_upcasts {ct : ClassTable} (hv : ValidTable ct)
      (hm : ∀ cd ∈ ct, ∀ p ∈ cd.methods, UpcastsOnly ct (contextOf cd.name p.2.params) p.2.body)
      {Γ : Ctx} {es ds : Expr.Args} {Bs : List CName} (hs : FullArgsStep ct es ds)
      (ht : ArgsTyping ct Γ es Bs) (h : ArgsUpcastsOnly ct Γ es) : ArgsUpcastsOnly ct Γ ds :=
    match hs, ht with
    | .head st, .cons he _ _ => ⟨step_upcasts hv hm st he h.1, h.2⟩
    | .tail st, .cons _ _ ha => ⟨h.1, args_step_upcasts hv hm st ha h.2⟩
end

/-- One unrestricted reduction of a cast-safe program gives a cast-safe program in the same
context. At invocation the callee's body is checked in its own declaring class, including
when lookup inherited the method.

Sources: IPW (2001), §2.4, Theorem 2.4.4 (Reduction Preserves Cast-Safety). -/
theorem CastSafe.preservation {ct : ClassTable} {Γ : Ctx} {e d : Expr} (h : CastSafe ct Γ e)
    (hs : FullStep ct e d) : CastSafe ct Γ d := by
  obtain ⟨C, ht⟩ := h.typed
  obtain ⟨A, hA, -⟩ := hs.preservation h.valid ht
  exact ⟨h.valid, h.methods, ⟨A, hA⟩, step_upcasts h.valid h.methods hs ht h.upcasts⟩

/-- Every normal form reached by zero or more unrestricted steps from a closed cast-safe
program is a value. This does not assert that all programs terminate.

Sources: IPW (2001), §2.4, Corollary 2.4.6 (No Typecast Errors in Cast-Safe Programs). -/
theorem CastSafe.normalForm_value {ct : ClassTable} {e d : Expr}
    (h : CastSafe ct (fun _ => none) e) (hs : Relation.ReflTransGen (FullStep ct) e d)
    (hn : Relation.Normal (FullStep ct) d) : Value d := by
  have hd := (Relation.preserves_reflTransGen_iff (P := CastSafe ct (fun _ => none))).mpr
    (fun _ _ st ha => CastSafe.preservation ha st) hs h
  obtain ⟨_, ht⟩ := hd.typed
  rcases ht.value_or_failedCast_or_fullStep with hv | ⟨_, _, _, hc, hfail⟩ | hstep
  · exact hv
  · exact (hfail (hd.cast_progress hc)).elim
  · exact (hn hstep).elim

end Cslib.FeatherweightJava
