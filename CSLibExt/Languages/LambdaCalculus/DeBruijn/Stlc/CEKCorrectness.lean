/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.CEK
public import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.BigStep
public import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.Elaboration
import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.SubstitutionLaws
public import Mathlib.Logic.Relation

/-!
# Correctness of the CEK machine for the simply typed λ-calculus

A closed intrinsically typed term of the simply typed λ-calculus is erased to an untyped de Bruijn
term (`Tm.toCEK`: the erasure of `Tm.erase`, followed by forgetting binder annotations) and run on
the CEK machine of `CSLibExt.Languages.LambdaCalculus.CEK` from the empty environment and the empty
continuation (`CEKCorrect.inj`). This file relates those runs to the big-step semantics `Eval`.

* `CEKCorrect.Represents c w`: the closure `c` represents the closed value `w`. The closure of an
  abstraction body `b` in an environment `e` represents the value `σ (λ b)` when `e` represents the
  closing substitution `σ` entry by entry (`CEKCorrect.EnvRepresents`). This is the typed,
  relational form of the unload function of the source, which maps a closure to the closed term it
  stands for.
* `CEKCorrect.complete` and `CEKCorrect.sound`: the machine run of a closed simply typed term
  reaches a final state, and the final closure represents a value, exactly when the term evaluates
  by the big-step semantics; the final closure then represents the big-step value.
  `CEKCorrect.terminates`: the run of every closed simply typed term reaches a final state.
* A closure does not determine the value it represents, and a value does not determine its
  closure: erasure forgets binder annotations, so one closure can represent distinct values of the
  same type. Every value that a closure represents has the same erasure
  (`CEKCorrect.Represents.toCEK_eq`, at any types), so `CEKCorrect.correct` states the
  correspondence on erasures: the machine reaches a closure representing a closed value, of any
  type, with erasure `u` if and only if the term evaluates to a value with erasure `u`.
* `CEKCorrect.ClosTy`, `CEKCorrect.EnvTy`, `CEKCorrect.KontTy` and `CEKCorrect.StateTy` type the
  machine's closures, environments, continuations and states through intrinsically typed
  preimages. Typing is preserved by every step (`CEKCorrect.StateTy.step`), and a typed state is
  final or can step (`CEKCorrect.StateTy.progress`). In this calculus a machine state gets stuck
  only on a variable outside its environment, which no typed state contains.

## Source and representation

The machine is the CEK machine of M. Felleisen, R. B. Findler and M. Flatt, *Semantics Engineering
with PLT Redex* (2009), Part I, chapter *Abstract Register Machines*, restricted to the pure
calculus: there are no constants and no primitive operations, so its rules for them have no
counterpart. Its rules for applications, arguments, function calls and variables are the `app`,
`arg`, `fn` and `var` rules of `CEK.Step`; the separate rule `lam` forms the closure of an
abstraction, which the source treats as a value directly. The source relates the machine to its
evaluator through the unload function; here the reference semantics is the big-step relation
`Eval` of the simply typed calculus. The same machine, with named variables and abstractions
treated as values, is Figure 1 of D. Van Horn and M. Might, *Abstracting Abstract Machines*,
ICFP 2010, §2.1, where labels are omitted. The labelled machine used for control-flow analysis is
a separate development.

## References

* M. Felleisen and D. P. Friedman, *Control operators, the SECD-machine, and the λ-calculus*,
  3rd Working Conference on the Formal Description of Programming Concepts, 1986.
* M. Felleisen, R. B. Findler and M. Flatt, *Semantics Engineering with PLT Redex*, MIT Press,
  2009, Part I, chapter *Abstract Register Machines*.
* D. Van Horn and M. Might, *Abstracting Abstract Machines*, ICFP 2010 (arXiv:1007.4446), §2.1
  *The CEK machine*, Figure 1.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.Stlc

open scoped CslibStlc

universe u

variable {Base : Type u}

/-! ### Erasure to untyped de Bruijn terms -/

/-- **Forgetting binder annotations.** A raw term becomes an untyped de Bruijn term of the CEK
machine: variables and applications are kept, and an annotated abstraction becomes an
abstraction of the untyped body. -/
def RawTm.untype : RawTm Base → CEK.Tm
  | .var n => .var n
  | .app f a => .app f.untype a.untype
  | .lam _ body => .lam body.untype

/-- **Erasure of a typed term to the CEK machine.** The erasure of an intrinsically typed term is
its raw erasure `Tm.erase` with the binder annotations forgotten: the variable at position `i` of
the context becomes the index `i`. -/
def Tm.toCEK {Γ : List (Ty Base)} {A : Ty Base} (t : Tm Γ A) : CEK.Tm :=
  t.erase.untype

/-- **Erasure of a variable.** A variable erases to its index in the context. -/
@[simp] theorem Tm.toCEK_var {Γ : List (Ty Base)} {A : Ty Base} (x : Var Γ A) :
    (Tm.var x).toCEK = .var x.toNat := by
  rfl

/-- **Erasure of an application.** An application erases to the application of the erasures. -/
@[simp] theorem Tm.toCEK_app {Γ : List (Ty Base)} {A B : Ty Base} (f : Tm Γ (A ⇒ B))
    (a : Tm Γ A) :
    (Tm.app f a).toCEK = .app f.toCEK a.toCEK := by
  rfl

/-- **Erasure of an abstraction.** An abstraction erases to the abstraction of the erased body. -/
@[simp] theorem Tm.toCEK_lam {Γ : List (Ty Base)} {A B : Ty Base} (body : Tm (A :: Γ) B) :
    (Tm.lam body).toCEK = .lam body.toCEK := by
  rfl

namespace CEKCorrect

/-! ### Closures that represent values -/

mutual

/-- **Closures that represent closed values.** The closure of the erased body of an abstraction
`λ b`, with `b` in context `A :: Γ`, in an environment `e` that represents a closing substitution
`σ` from `Γ`, represents the closed value `σ (λ b)`. -/
inductive Represents : CEK.Clos → {A : Ty Base} → Tm [] A → Prop where
  | mk {Γ : List (Ty Base)} {A B : Ty Base} {e : List CEK.Clos} {σ : Sub Γ []}
      (body : Tm (A :: Γ) B) (he : EnvRepresents e Γ σ) :
      Represents (.clos body.toCEK e) (Tm.subst σ (.lam body))

/-- **Environments that represent closing substitutions.** An environment represents a closing
substitution `σ` from the context `Γ` when its entries, newest first, represent the values that
`σ` assigns to the variables of `Γ`, newest first. -/
inductive EnvRepresents : List CEK.Clos → (Γ : List (Ty Base)) → Sub Γ [] → Prop where
  | nil {σ : Sub [] []} : EnvRepresents [] [] σ
  | cons {c : CEK.Clos} {e : List CEK.Clos} {A : Ty Base} {Γ : List (Ty Base)}
      {σ : Sub (A :: Γ) []} :
      Represents c (σ .zero) → EnvRepresents e Γ (fun x => σ (.succ x)) →
      EnvRepresents (c :: e) (A :: Γ) σ

end

/-- **Lookup in a representing environment.** If an environment represents a closing substitution
`σ`, then the entry at the index of a variable `x` exists and represents `σ x`. -/
theorem EnvRepresents.lookup {e : List CEK.Clos} {Γ : List (Ty Base)} {σ : Sub Γ []}
    (h : EnvRepresents e Γ σ) {A : Ty Base} (x : Var Γ A) :
    ∃ c, e[x.toNat]? = some c ∧ Represents c (σ x) := by
  induction x generalizing e with
  | zero =>
    replace h : EnvRepresents e _ @σ := h
    cases h with
    | cons hc _ => exact ⟨_, rfl, hc⟩
  | succ x ih =>
    replace h : EnvRepresents e _ @σ := h
    cases h with
    | cons _ he =>
      obtain ⟨c, hx, hcx⟩ := ih he
      exact ⟨c, by simpa [Var.toNat] using hx, hcx⟩

/-- For variables in two nonempty contexts and a proposition depending on the variables and a proof
that their indices agree, it suffices to prove the proposition for two zero variables and for the
successors of every pair of tail variables with equal indices. Under these two hypotheses, the
proposition holds for any pair of variables in the two contexts with equal indices. -/
private theorem Var.toNat_eq_cases {A A' : Ty Base} {Γ Γ' : List (Ty Base)}
    {motive : ∀ {B B' : Ty Base} (x : Var (A :: Γ) B) (x' : Var (A' :: Γ') B'),
      x.toNat = x'.toNat → Prop}
    (zero : motive .zero .zero rfl)
    (succ : ∀ {B B' : Ty Base} (y : Var Γ B) (y' : Var Γ' B') (hy : y.toNat = y'.toNat),
      motive (.succ y) (.succ y') (by simp [Var.toNat, hy]))
    {B B' : Ty Base} (x : Var (A :: Γ) B) (x' : Var (A' :: Γ') B') (hx : x.toNat = x'.toNat) :
    motive x x' hx := by
  cases x <;> cases x'
  case zero.zero => exact zero
  case succ.succ y y' => exact succ y y' (Nat.succ_injective hx)
  all_goals simp [Var.toNat] at hx

/-- Renamings that agree on indices act alike on erasures: if two terms have the same erasure
and two renamings send variables with equal indices to variables with equal indices, the renamed
terms have the same erasure. -/
private theorem rename_toCEK_congr {Γ : List (Ty Base)} {A : Ty Base} (t : Tm Γ A) :
    ∀ {Γ' Δ Δ' : List (Ty Base)} {A' : Ty Base} (t' : Tm Γ' A') (ρ : Ren Γ Δ) (ρ' : Ren Γ' Δ'),
      (∀ {B B' : Ty Base} (x : Var Γ B) (x' : Var Γ' B'), x.toNat = x'.toNat →
        (ρ x).toNat = (ρ' x').toNat) →
      t.toCEK = t'.toCEK → (Tm.rename ρ t).toCEK = (Tm.rename ρ' t').toCEK := by
  induction t with
  | var x =>
    intro Γ' Δ Δ' A' t' ρ ρ' hρ ht
    cases t' with
    | var x' =>
      simp only [Tm.toCEK_var, CEK.Tm.var.injEq] at ht
      simp only [Tm.rename, Tm.toCEK_var, CEK.Tm.var.injEq]
      exact hρ x x' ht
    | app _ _ => simp at ht
    | lam _ => simp at ht
  | app f a ihf iha =>
    intro Γ' Δ Δ' A' t' ρ ρ' hρ ht
    cases t' with
    | var _ => simp at ht
    | app f' a' =>
      simp only [Tm.toCEK_app, CEK.Tm.app.injEq] at ht
      simp only [Tm.rename, Tm.toCEK_app, CEK.Tm.app.injEq]
      exact ⟨ihf f' ρ ρ' hρ ht.1, iha a' ρ ρ' hρ ht.2⟩
    | lam _ => simp at ht
  | lam b ih =>
    intro Γ' Δ Δ' A' t' ρ ρ' hρ ht
    cases t' with
    | var _ => simp at ht
    | app _ _ => simp at ht
    | lam b' =>
      simp only [Tm.toCEK_lam, CEK.Tm.lam.injEq] at ht
      simp only [Tm.rename, Tm.toCEK_lam, CEK.Tm.lam.injEq]
      refine ih b' (Var.lift ρ) (Var.lift ρ') ?_ ht
      intro B B' x x' hx
      induction x, x', hx using Var.toNat_eq_cases with
      | zero => rfl
      | succ y y' hy => simp only [Var.lift_succ, Var.toNat, hρ y y' hy]

/-- Substitutions that agree on erasures act alike on erasures: if two terms have the same
erasure and two substitutions send variables with equal indices to terms with equal erasures, the
substituted terms have the same erasure. -/
private theorem subst_toCEK_congr {Γ : List (Ty Base)} {A : Ty Base} (t : Tm Γ A) :
    ∀ {Γ' Δ Δ' : List (Ty Base)} {A' : Ty Base} (t' : Tm Γ' A') (σ : Sub Γ Δ) (σ' : Sub Γ' Δ'),
      (∀ {B B' : Ty Base} (x : Var Γ B) (x' : Var Γ' B'), x.toNat = x'.toNat →
        (σ x).toCEK = (σ' x').toCEK) →
      t.toCEK = t'.toCEK → (Tm.subst σ t).toCEK = (Tm.subst σ' t').toCEK := by
  induction t with
  | var x =>
    intro Γ' Δ Δ' A' t' σ σ' hσ ht
    cases t' with
    | var x' =>
      simp only [Tm.toCEK_var, CEK.Tm.var.injEq] at ht
      exact hσ x x' ht
    | app _ _ => simp at ht
    | lam _ => simp at ht
  | app f a ihf iha =>
    intro Γ' Δ Δ' A' t' σ σ' hσ ht
    cases t' with
    | var _ => simp at ht
    | app f' a' =>
      simp only [Tm.toCEK_app, CEK.Tm.app.injEq] at ht
      simp only [Tm.subst_app, Tm.toCEK_app, CEK.Tm.app.injEq]
      exact ⟨ihf f' σ σ' hσ ht.1, iha a' σ σ' hσ ht.2⟩
    | lam _ => simp at ht
  | lam b ih =>
    intro Γ' Δ Δ' A' t' σ σ' hσ ht
    cases t' with
    | var _ => simp at ht
    | app _ _ => simp at ht
    | lam b' =>
      simp only [Tm.toCEK_lam, CEK.Tm.lam.injEq] at ht
      simp only [Tm.subst_lam, Tm.toCEK_lam, CEK.Tm.lam.injEq]
      refine ih b' (Sub.lift σ) (Sub.lift σ') ?_ ht
      intro B B' x x' hx
      induction x, x', hx using Var.toNat_eq_cases with
      | zero => rfl
      | succ y y' hy =>
        simp only [Sub.lift_succ, Tm.weaken]
        refine rename_toCEK_congr (σ y) (σ' y') _ _ ?_ (hσ y y' hy)
        intro C C' z z' hz
        simp only [Var.toNat, hz]

mutual

/-- Any two values that one closure represents have the same erasure (helper for
`Represents.toCEK_eq`). -/
private theorem toCEK_eq_aux : ∀ {c : CEK.Clos} {A A' : Ty Base} {w : Tm [] A}
    {w' : Tm [] A'}, Represents c w → Represents c w' → w.toCEK = w'.toCEK
  | _, _, _, _, _, @Represents.mk _ _ _ _ e _ body he, h' => by
    generalize hc : CEK.Clos.clos body.toCEK e = c' at h'
    cases h' with
    | mk body' he' =>
      simp only [CEK.Clos.clos.injEq] at hc
      obtain ⟨hb, rfl⟩ := hc
      refine subst_toCEK_congr _ _ _ _ (envRepresents_toCEK_eq_aux he he') ?_
      simp only [Tm.toCEK_lam, hb]

/-- Two substitutions that one environment represents send variables with equal indices to terms
with equal erasures. -/
private theorem envRepresents_toCEK_eq_aux : ∀ {e : List CEK.Clos} {Γ Γ' : List (Ty Base)}
    {σ : Sub Γ []} {σ' : Sub Γ' []}, EnvRepresents e Γ @σ → EnvRepresents e Γ' @σ' →
    ∀ {B B' : Ty Base} (x : Var Γ B) (x' : Var Γ' B'), x.toNat = x'.toNat →
      (σ x).toCEK = (σ' x').toCEK
  | _, _, _, _, _, .nil, _, _, _, x, _, _ => nomatch x
  | _, _, _, _, _, .cons hc he, h', _, _, x, x', hx => by
    cases h' with
    | cons hc' he' =>
      induction x, x', hx using Var.toNat_eq_cases with
      | zero => exact toCEK_eq_aux hc hc'
      | succ y y' hy => exact envRepresents_toCEK_eq_aux he he' y y' hy

end

/-- **Represented values share their erasure.** Any two values that one closure represents, at
any types, have the same erasure. -/
theorem Represents.toCEK_eq {c : CEK.Clos} {A A' : Ty Base} {w : Tm [] A} {w' : Tm [] A'}
    (h : Represents c w) (h' : Represents c w') :
    w.toCEK = w'.toCEK := by
  exact toCEK_eq_aux h h'

/-! ### Typing machine states -/

mutual

/-- **Typed closures.** The closure of the erased body `b` of an abstraction, with `b` of type
`B` in context `A :: Γ`, in an environment typed by `Γ`, has type `A ⇒ B`. -/
inductive ClosTy : CEK.Clos → Ty Base → Prop where
  | mk {Γ : List (Ty Base)} {A B : Ty Base} {e : List CEK.Clos} (body : Tm (A :: Γ) B)
      (he : EnvTy e Γ) : ClosTy (.clos body.toCEK e) (A ⇒ B)

/-- **Typed environments.** An environment is typed by a context when its entries, newest
first, are closures of the types of the context, newest first. -/
inductive EnvTy : List CEK.Clos → List (Ty Base) → Prop where
  | nil : EnvTy [] []
  | cons {c : CEK.Clos} {e : List CEK.Clos} {A : Ty Base} {Γ : List (Ty Base)} :
      ClosTy c A → EnvTy e Γ → EnvTy (c :: e) (A :: Γ)

end

/-- **Typed continuations.** `KontTy k A R` says that the continuation `k` takes a value of type
`A` to a final result of type `R`. The empty continuation returns its value. The frame that
evaluates the erasure of an argument `a` of type `A`, typed in an environment, takes a function
of type `A ⇒ B`. The frame that applies a function closure of type `A ⇒ B` takes an argument of
type `A`. -/
inductive KontTy : CEK.Kont → Ty Base → Ty Base → Prop where
  | mt {R : Ty Base} : KontTy .mt R R
  | arg {Γ : List (Ty Base)} {A B R : Ty Base} {e : List CEK.Clos} {k : CEK.Kont}
      (a : Tm Γ A) (he : EnvTy e Γ) (hk : KontTy k B R) :
      KontTy (.arg a.toCEK e k) (A ⇒ B) R
  | fn {A B R : Ty Base} {c : CEK.Clos} {k : CEK.Kont} (hc : ClosTy c (A ⇒ B))
      (hk : KontTy k B R) : KontTy (.fn c k) A R

/-- **Typed machine states.** A state that evaluates the erasure of a term of type `A`, in an
environment typed by the term's context, under a continuation from `A` to `R`, has type `R`; so
does a state that returns a closure of type `A` to a continuation from `A` to `R`. -/
inductive StateTy : CEK.State → Ty Base → Prop where
  | eval {Γ : List (Ty Base)} {A R : Ty Base} {e : List CEK.Clos} {k : CEK.Kont} (t : Tm Γ A)
      (he : EnvTy e Γ) (hk : KontTy k A R) : StateTy (.eval t.toCEK e k) R
  | ret {A R : Ty Base} {c : CEK.Clos} {k : CEK.Kont} (hc : ClosTy c A) (hk : KontTy k A R) :
      StateTy (.ret c k) R

mutual

/-- A closure that represents a value has the value's type (helper for `Represents.closTy`). -/
private theorem closTy_of_represents : ∀ {c : CEK.Clos} {A : Ty Base} {w : Tm [] A},
    Represents c w → ClosTy c A
  | _, _, _, .mk body he => .mk body (envTy_of_envRepresents he)

/-- A representing environment is typed by its context (helper for `EnvRepresents.envTy`). -/
private theorem envTy_of_envRepresents : ∀ {e : List CEK.Clos} {Γ : List (Ty Base)}
    {σ : Sub Γ []}, EnvRepresents e Γ @σ → EnvTy e Γ
  | _, _, _, .nil => .nil
  | _, _, _, .cons hc he => .cons (closTy_of_represents hc) (envTy_of_envRepresents he)

end

/-- **Represented values are typed.** A closure that represents a value of type `A` has type
`A`. -/
theorem Represents.closTy {c : CEK.Clos} {A : Ty Base} {w : Tm [] A} (h : Represents c w) :
    ClosTy c A := by
  exact closTy_of_represents h

/-- **Representing environments are typed.** An environment that represents a closing
substitution from `Γ` is typed by `Γ`. -/
theorem EnvRepresents.envTy {e : List CEK.Clos} {Γ : List (Ty Base)} {σ : Sub Γ []}
    (h : EnvRepresents e Γ σ) :
    EnvTy e Γ := by
  exact envTy_of_envRepresents h

/-! ### Running closed terms -/

/-- **The initial state.** A closed simply typed term starts by evaluating its erasure in the
empty environment under the empty continuation. -/
def inj {A : Ty Base} (t : Tm [] A) : CEK.State :=
  .eval t.toCEK [] .mt

/-- **The initial state is typed.** The initial state of a closed term of type `A` has type
`A`. -/
theorem stateTy_inj {A : Ty Base} (t : Tm [] A) :
    StateTy (inj t) A := by
  exact .eval t .nil .mt

/-- The entry of a typed environment at the index of a variable exists and has the variable's
type. -/
private theorem envTy_lookup : ∀ {e : List CEK.Clos} {Γ : List (Ty Base)}, EnvTy e Γ →
    ∀ {A : Ty Base} (x : Var Γ A), ∃ c, e[x.toNat]? = some c ∧ ClosTy c A
  | _, _, h, _, .zero => by
    cases h with
    | cons hc _ => exact ⟨_, rfl, hc⟩
  | _, _, h, _, .succ x => by
    cases h with
    | cons _ he =>
      obtain ⟨c, hx, hcx⟩ := envTy_lookup he x
      exact ⟨c, by simpa [Var.toNat] using hx, hcx⟩

/-- A term whose erasure is a variable is a variable with that index. -/
private theorem toCEK_eq_var {Γ : List (Ty Base)} {A : Ty Base} {t : Tm Γ A} {n : Nat}
    (h : t.toCEK = .var n) : ∃ x : Var Γ A, x.toNat = n := by
  cases t with
  | var x => exact ⟨x, by simpa using h⟩
  | app _ _ => simp at h
  | lam _ => simp at h

/-- A term whose erasure is an application is an application of terms with those erasures. -/
private theorem toCEK_eq_app {Γ : List (Ty Base)} {A : Ty Base} {t : Tm Γ A} {f a : CEK.Tm}
    (h : t.toCEK = .app f a) :
    ∃ (B : Ty Base) (f' : Tm Γ (B ⇒ A)) (a' : Tm Γ B), f'.toCEK = f ∧ a'.toCEK = a := by
  cases t with
  | var _ => simp at h
  | app f' a' =>
    simp only [Tm.toCEK_app, CEK.Tm.app.injEq] at h
    exact ⟨_, f', a', h.1, h.2⟩
  | lam _ => simp at h

/-- A term whose erasure is an abstraction has an arrow type and a body with that erasure. -/
private theorem toCEK_eq_lam {Γ : List (Ty Base)} {A : Ty Base} {t : Tm Γ A} {b : CEK.Tm}
    (h : t.toCEK = .lam b) :
    ∃ (A₁ B₁ : Ty Base) (_ : A = (A₁ ⇒ B₁)) (b' : Tm (A₁ :: Γ) B₁), b'.toCEK = b := by
  cases t with
  | var _ => simp at h
  | app _ _ => simp at h
  | lam b' =>
    simp only [Tm.toCEK_lam, CEK.Tm.lam.injEq] at h
    exact ⟨_, _, rfl, b', h⟩

/-- **Preservation.** A step of the machine preserves the type of a typed state. -/
theorem StateTy.step {s s' : CEK.State} {R : Ty Base} (h : StateTy s R) (hs : CEK.Step s s') :
    StateTy s' R := by
  cases hs with
  | @app t u e k =>
    generalize hst : CEK.State.eval (.app t u) e k = st at h
    cases h with
    | eval t₀ he hk =>
      injection hst with ht he₁ hk₁
      subst he₁ hk₁
      obtain ⟨B, f, a, rfl, rfl⟩ := toCEK_eq_app ht.symm
      exact .eval f he (.arg a he hk)
    | ret _ _ => cases hst
  | @lam t e k =>
    generalize hst : CEK.State.eval (.lam t) e k = st at h
    cases h with
    | eval t₀ he hk =>
      injection hst with ht he₁ hk₁
      subst he₁ hk₁
      obtain ⟨A₁, B₁, rfl, b, rfl⟩ := toCEK_eq_lam ht.symm
      exact .ret (.mk b he) hk
    | ret _ _ => cases hst
  | @var n e v k hv =>
    generalize hst : CEK.State.eval (.var n) e k = st at h
    cases h with
    | eval t₀ he hk =>
      injection hst with ht he₁ hk₁
      subst he₁ hk₁
      obtain ⟨x, rfl⟩ := toCEK_eq_var ht.symm
      obtain ⟨c, hc, hcty⟩ := envTy_lookup he x
      rw [hv] at hc
      cases hc
      exact .ret hcty hk
    | ret _ _ => cases hst
  | @arg v u e k =>
    generalize hst : CEK.State.ret v (.arg u e k) = st at h
    cases h with
    | eval _ _ _ => cases hst
    | ret hc hk =>
      injection hst with hv hk₁
      subst hv hk₁
      generalize hkk : CEK.Kont.arg u e k = kk at hk
      cases hk with
      | mt => cases hkk
      | fn _ _ => cases hkk
      | arg a he hk₂ =>
        injection hkk with hu he₂ hk₃
        subst hu he₂ hk₃
        exact .eval a he (.fn hc hk₂)
  | @fn t e v k =>
    generalize hst : CEK.State.ret v (.fn (.clos t e) k) = st at h
    cases h with
    | eval _ _ _ => cases hst
    | ret hc hk =>
      injection hst with hv hk₁
      subst hv hk₁
      generalize hkk : CEK.Kont.fn (.clos t e) k = kk at hk
      cases hk with
      | mt => cases hkk
      | arg _ _ _ => cases hkk
      | fn hcf hk₂ =>
        injection hkk with hcl hk₃
        subst hk₃
        rw [← hcl] at hcf
        generalize hcc : CEK.Clos.clos t e = cc at hcf
        cases hcf with
        | mk body he =>
          injection hcc with htb heb
          subst htb heb
          exact .eval body (.cons hc he) hk₂

/-- **Preservation along runs.** Every state reachable from a typed state has the same type. -/
theorem StateTy.steps {s s' : CEK.State} {R : Ty Base} (h : StateTy s R)
    (hs : Relation.ReflTransGen CEK.Step s s') :
    StateTy s' R := by
  induction hs with
  | refl => exact h
  | tail _ hstep ih => exact ih.step hstep

/-- **Progress.** A typed state can step, or it returns a closure to the empty continuation. -/
theorem StateTy.progress {s : CEK.State} {R : Ty Base} (h : StateTy s R) :
    (∃ s', CEK.Step s s') ∨ ∃ c, s = .ret c .mt := by
  cases h with
  | eval t he hk =>
    left
    cases t with
    | var x =>
      obtain ⟨c, hc, -⟩ := envTy_lookup he x
      exact ⟨_, .var hc⟩
    | app _ _ => exact ⟨_, .app⟩
    | lam _ => exact ⟨_, .lam⟩
  | ret hc hk =>
    cases hk with
    | mt => exact .inr ⟨_, rfl⟩
    | arg _ _ _ => exact .inl ⟨_, .arg⟩
    | @fn _ _ _ c _ _ _ =>
      cases c with
      | clos _ _ => exact .inl ⟨_, .fn⟩

/-! ### Correctness -/

/-- A closure that represents an abstraction value is the closure of a body in a representing
environment, and the value's body is that body under the lifted substitution. -/
private theorem Represents.lam_inv {c : CEK.Clos} {A B : Ty Base} {body : Tm [A] B}
    (h : Represents c (Tm.lam body)) :
    ∃ (Γ₀ : List (Ty Base)) (e₀ : List CEK.Clos) (σ₀ : Sub Γ₀ []) (b₀ : Tm (A :: Γ₀) B),
      c = .clos b₀.toCEK e₀ ∧ EnvRepresents e₀ Γ₀ σ₀ ∧ body = Tm.subst (Sub.lift σ₀) b₀ := by
  generalize hw : Tm.lam body = w at h
  cases h with
  | mk b₀ he₀ =>
    refine ⟨_, _, _, b₀, rfl, he₀, ?_⟩
    simpa only [Tm.subst_lam, Tm.lam.injEq] using hw

/-- No closure represents an application. -/
private theorem Represents.not_app {c : CEK.Clos} {A B : Ty Base} {f : Tm [] (A ⇒ B)}
    {a : Tm [] A} (h : Represents c (Tm.app f a)) : False := by
  generalize hw : Tm.app f a = w at h
  cases h with
  | mk _ _ => simp [Tm.subst_lam] at hw

/-- Instantiating a body under a lifted closing substitution is substituting the argument for
the newest variable and the closing substitution for the others. -/
private theorem instantiate_subst_lift {Γ : List (Ty Base)} {A B : Ty Base} (σ : Sub Γ [])
    (b : Tm (A :: Γ) B) (va : Tm [] A) :
    Tm.instantiate (Tm.subst (Sub.lift σ) b) va = Tm.subst (Sub.cons va σ) b := by
  unfold Tm.instantiate
  rw [Tm.subst_subst]
  apply Tm.subst_congr
  intro C x
  cases x with
  | zero => rfl
  | succ x =>
    simp only [Sub.comp_apply, Sub.lift_succ, Sub.cons_succ]
    unfold Tm.weaken
    rw [Tm.subst_rename]
    exact Tm.subst_id _

/-- Completeness under an environment and a continuation: if a closing substitution of a term
evaluates to `w`, the machine runs the term's erasure, in an environment that represents the
substitution, to a closure that represents `w`, returned to the same continuation. -/
private theorem complete_aux {A : Ty Base} {s w : Tm [] A} (h : s ⇓ w) :
    ∀ {Γ : List (Ty Base)} (t : Tm Γ A) {e : List CEK.Clos} {σ : Sub Γ []} (k : CEK.Kont),
      EnvRepresents e Γ σ → Tm.subst σ t = s →
      ∃ c, Relation.ReflTransGen CEK.Step (.eval t.toCEK e k) (.ret c k) ∧ Represents c w := by
  induction h with
  | lam body =>
    intro Γ t e σ k he hs
    cases t with
    | var x =>
      obtain ⟨c, hc, hrep⟩ := he.lookup x
      rw [Tm.subst_var] at hs
      exact ⟨c, .single (.var hc), hs ▸ hrep⟩
    | app _ _ => simp at hs
    | lam b => exact ⟨_, .single .lam, hs ▸ .mk b he⟩
  | @app A B f a body va v hf ha hbody ihf iha ihbody =>
    intro Γ t e σ k he hs
    cases t with
    | var x =>
      obtain ⟨c, -, hrep⟩ := he.lookup x
      rw [Tm.subst_var] at hs
      exact (hs ▸ hrep).not_app.elim
    | lam _ => simp at hs
    | app f' a' =>
      simp only [Tm.subst_app] at hs
      cases hs
      obtain ⟨cf, hrf, hcf⟩ := ihf f' (.arg a'.toCEK e k) he rfl
      obtain ⟨ca, hra, hca⟩ := iha a' (.fn cf k) he rfl
      obtain ⟨Γ₀, e₀, σ₀, b₀, rfl, he₀, hb⟩ := hcf.lam_inv
      obtain ⟨c, hrc, hc⟩ := ihbody b₀ (σ := Sub.cons va σ₀) k (.cons hca he₀)
        (by rw [hb, instantiate_subst_lift])
      exact ⟨c, .head .app (hrf.trans (.head .arg (hra.trans (.head .fn hrc)))), hc⟩

/-- **Completeness.** If a closed simply typed term evaluates to `w` by the big-step semantics,
then its run reaches a final state whose closure represents `w`. -/
theorem complete {A : Ty Base} {t w : Tm [] A} (h : t ⇓ w) :
    ∃ c, Relation.ReflTransGen CEK.Step (inj t) (.ret c .mt) ∧ Represents c w := by
  exact complete_aux h t (σ := Sub.id) .mt .nil (Tm.subst_id t)

/-- A machine run reaches at most one final state. -/
private theorem final_unique {s : CEK.State} {c c' : CEK.Clos}
    (h : Relation.ReflTransGen CEK.Step s (.ret c .mt))
    (h' : Relation.ReflTransGen CEK.Step s (.ret c' .mt)) : c = c' := by
  induction h using Relation.ReflTransGen.head_induction_on generalizing c' with
  | refl =>
    rcases Relation.ReflTransGen.cases_head h' with h' | ⟨_, hs', -⟩
    · exact (CEK.State.ret.inj h').1
    · exact (CEK.ret_mt_terminal _ _ hs').elim
  | head hs _ ih =>
    rcases Relation.ReflTransGen.cases_head h' with rfl | ⟨_, hs', h''⟩
    · exact (CEK.ret_mt_terminal _ _ hs).elim
    · exact ih (CEK.step_deterministic hs hs' ▸ h'')

/-- **Soundness.** If the run of a closed simply typed term reaches a final state with closure `c`,
then the term evaluates by the big-step semantics to a value that `c` represents. -/
theorem sound {A : Ty Base} {t : Tm [] A} {c : CEK.Clos}
    (h : Relation.ReflTransGen CEK.Step (inj t) (.ret c .mt)) :
    ∃ w, t ⇓ w ∧ Represents c w := by
  obtain ⟨w, hw⟩ := Eval.exists_closed t
  obtain ⟨c', hc', hrep⟩ := complete hw
  exact ⟨w, hw, final_unique hc' h ▸ hrep⟩

/-- **Correctness on erasures.** The run of a closed simply typed term `t` reaches a final state
whose closure represents a closed value, of any type, with erasure `u` if and only if `t`
evaluates by the big-step semantics to a value with erasure `u`. -/
theorem correct {A : Ty Base} (t : Tm [] A) (u : CEK.Tm) :
    (∃ c, Relation.ReflTransGen CEK.Step (inj t) (.ret c .mt) ∧
        ∃ (A' : Ty Base) (w' : Tm [] A'), Represents c w' ∧ w'.toCEK = u) ↔
      ∃ w, t ⇓ w ∧ w.toCEK = u := by
  constructor
  · rintro ⟨c, hc, A', w', hrep', hu⟩
    obtain ⟨w, hw, hrep⟩ := sound hc
    exact ⟨w, hw, (hrep.toCEK_eq hrep').trans hu⟩
  · rintro ⟨w, hw, hu⟩
    obtain ⟨c, hc, hrep⟩ := complete hw
    exact ⟨c, hc, A, w, hrep, hu⟩

/-- **Termination.** The run of every closed simply typed term reaches a final state. -/
theorem terminates {A : Ty Base} (t : Tm [] A) :
    ∃ c, Relation.ReflTransGen CEK.Step (inj t) (.ret c .mt) := by
  obtain ⟨w, hw⟩ := Eval.exists_closed t
  obtain ⟨c, hc, -⟩ := complete hw
  exact ⟨c, hc⟩

end CEKCorrect

end Cslib.Languages.LambdaCalculus.Stlc
