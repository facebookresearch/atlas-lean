/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.CEKCorrectness

@[expose] public section

/-!
# Tests for the correctness of the CEK machine on simply typed terms

Signature pins for the public declarations; the erasure and the machine run of Church numeral
`2 2` and of `(λx. x) (λx. x)`, with their big-step values and representing closures; two
distinct closures that represent the identity; a closure that represents two distinct values of
one type, which refutes the value-level form of correctness; a stuck state that is not typed; the
divergence of `ω ω`; typed states; and ill-typed environments and continuations.
-/

namespace Cslib.Languages.LambdaCalculus.StlcCEKCorrectnessTests

open Cslib.Languages.LambdaCalculus.Stlc
open scoped CslibStlc

universe u

/-! ### Signature pins -/

section Pins

variable {Base : Type u}

example : RawTm Base → CEK.Tm := RawTm.untype
example {Γ : List (Ty Base)} {A : Ty Base} (t : Tm Γ A) : t.toCEK = t.erase.untype := rfl
example {Γ : List (Ty Base)} {A : Ty Base} (x : Var Γ A) :
    (Tm.var x).toCEK = .var x.toNat := Tm.toCEK_var x
example {Γ : List (Ty Base)} {A B : Ty Base} (f : Tm Γ (A ⇒ B)) (a : Tm Γ A) :
    (Tm.app f a).toCEK = .app f.toCEK a.toCEK := Tm.toCEK_app f a
example {Γ : List (Ty Base)} {A B : Ty Base} (body : Tm (A :: Γ) B) :
    (Tm.lam body).toCEK = .lam body.toCEK := Tm.toCEK_lam body
example {Γ : List (Ty Base)} {A B : Ty Base} {e : List CEK.Clos} {σ : Sub Γ []}
    (body : Tm (A :: Γ) B) (he : CEK.EnvRepresents e Γ σ) :
    CEK.Represents (.clos body.toCEK e) (Tm.subst σ (.lam body)) := .mk body he
example {σ : Sub [] []} : CEK.EnvRepresents ([] : List CEK.Clos) ([] : List (Ty Base)) σ := .nil
example {c : CEK.Clos} {e : List CEK.Clos} {A : Ty Base} {Γ : List (Ty Base)}
    {σ : Sub (A :: Γ) []} (hc : CEK.Represents c (σ .zero))
    (he : CEK.EnvRepresents e Γ (fun x => σ (.succ x))) :
    CEK.EnvRepresents (c :: e) (A :: Γ) σ := .cons hc he
example {e : List CEK.Clos} {Γ : List (Ty Base)} {σ : Sub Γ []}
    (h : CEK.EnvRepresents e Γ σ) {A : Ty Base} (x : Var Γ A) :
    ∃ c, e[x.toNat]? = some c ∧ CEK.Represents c (σ x) := h.lookup x
example {c : CEK.Clos} {A A' : Ty Base} {w : Tm [] A} {w' : Tm [] A'}
    (h : CEK.Represents c w) (h' : CEK.Represents c w') :
    w.toCEK = w'.toCEK := h.toCEK_eq h'
example {Γ : List (Ty Base)} {A B : Ty Base} {e : List CEK.Clos} (body : Tm (A :: Γ) B)
    (he : CEK.EnvTy e Γ) : CEK.ClosTy (.clos body.toCEK e) (A ⇒ B) := .mk body he
example : CEK.EnvTy ([] : List CEK.Clos) ([] : List (Ty Base)) := .nil
example {c : CEK.Clos} {e : List CEK.Clos} {A : Ty Base} {Γ : List (Ty Base)}
    (hc : CEK.ClosTy c A) (he : CEK.EnvTy e Γ) : CEK.EnvTy (c :: e) (A :: Γ) := .cons hc he
example {R : Ty Base} : CEK.KontTy .mt R R := .mt
example {Γ : List (Ty Base)} {A B R : Ty Base} {e : List CEK.Clos} {k : CEK.Kont}
    (a : Tm Γ A) (he : CEK.EnvTy e Γ) (hk : CEK.KontTy k B R) :
    CEK.KontTy (.arg a.toCEK e k) (A ⇒ B) R := .arg a he hk
example {A B R : Ty Base} {c : CEK.Clos} {k : CEK.Kont} (hc : CEK.ClosTy c (A ⇒ B))
    (hk : CEK.KontTy k B R) : CEK.KontTy (.fn c k) A R := .fn hc hk
example {Γ : List (Ty Base)} {A R : Ty Base} {e : List CEK.Clos} {k : CEK.Kont} (t : Tm Γ A)
    (he : CEK.EnvTy e Γ) (hk : CEK.KontTy k A R) : CEK.StateTy (.eval t.toCEK e k) R :=
  .eval t he hk
example {A R : Ty Base} {c : CEK.Clos} {k : CEK.Kont} (hc : CEK.ClosTy c A)
    (hk : CEK.KontTy k A R) : CEK.StateTy (.ret c k) R := .ret hc hk
example {c : CEK.Clos} {A : Ty Base} {w : Tm [] A} (h : CEK.Represents c w) :
    CEK.ClosTy c A := h.closTy
example {e : List CEK.Clos} {Γ : List (Ty Base)} {σ : Sub Γ []}
    (h : CEK.EnvRepresents e Γ σ) : CEK.EnvTy e Γ := h.envTy
example {A : Ty Base} (t : Tm [] A) : CEK.inj t = .eval t.toCEK [] .mt := rfl
example {A : Ty Base} (t : Tm [] A) : CEK.StateTy (CEK.inj t) A := CEK.stateTy_inj t
example {s s' : CEK.State} {R : Ty Base} (h : CEK.StateTy s R) (hs : CEK.Step s s') :
    CEK.StateTy s' R := h.step hs
example {s s' : CEK.State} {R : Ty Base} (h : CEK.StateTy s R)
    (hs : Relation.ReflTransGen CEK.Step s s') : CEK.StateTy s' R := h.steps hs
example {s : CEK.State} {R : Ty Base} (h : CEK.StateTy s R) :
    (∃ s', CEK.Step s s') ∨ ∃ c, s = .ret c .mt := h.progress
example {A : Ty Base} {t w : Tm [] A} (h : t ⇓ w) :
    ∃ c, Relation.ReflTransGen CEK.Step (CEK.inj t) (.ret c .mt) ∧ CEK.Represents c w :=
  CEK.complete h
example {A : Ty Base} {t : Tm [] A} {c : CEK.Clos}
    (h : Relation.ReflTransGen CEK.Step (CEK.inj t) (.ret c .mt)) :
    ∃ w, t ⇓ w ∧ CEK.Represents c w := CEK.sound h
example {A : Ty Base} (t : Tm [] A) (u : CEK.Tm) :
    (∃ c, Relation.ReflTransGen CEK.Step (CEK.inj t) (.ret c .mt) ∧
        ∃ w' : Tm [] A, CEK.Represents c w' ∧ w'.toCEK = u) ↔
      ∃ w, t ⇓ w ∧ w.toCEK = u := CEK.correct t u
example {A : Ty Base} (t : Tm [] A) :
    ∃ c, Relation.ReflTransGen CEK.Step (CEK.inj t) (.ret c .mt) := CEK.terminates t

end Pins

/-! ### Test terms -/

/-- The base type over a one-point set of base types. -/
abbrev X : Ty Unit := .base ()

/-- The body `f (f x)` of Church numeral two at type `T`, with `x : T` newest. -/
abbrev twoBody (T : Ty Unit) : Tm [T, T ⇒ T] T :=
  .app (.var (.succ .zero)) (.app (.var (.succ .zero)) (.var .zero))

/-- Church numeral two at type `T`: `λf. λx. f (f x)`. -/
abbrev two (T : Ty Unit) : Tm [] ((T ⇒ T) ⇒ (T ⇒ T)) := .lam (.lam (twoBody T))

/-- `2 2`, with the function numeral at type `X ⇒ X` and the argument numeral at type `X`. -/
abbrev twoTwo : Tm [] ((X ⇒ X) ⇒ (X ⇒ X)) := .app (two (X ⇒ X)) (two X)

/-- The closure of the argument numeral `2` in the empty environment. -/
abbrev twoClos : CEK.Clos := .clos (.lam (.app (.var 1) (.app (.var 1) (.var 0)))) []

/-- The final closure of the run of `2 2`: the inner abstraction of the function numeral, in the
environment holding the closure of the argument numeral. -/
abbrev twoTwoResult : CEK.Clos := .clos (.app (.var 1) (.app (.var 1) (.var 0))) [twoClos]

/-- The big-step value of `2 2`. -/
abbrev twoTwoValue : Tm [] ((X ⇒ X) ⇒ (X ⇒ X)) :=
  Tm.instantiate (.lam (twoBody (X ⇒ X))) (two X)

/-! ### T1: erasure -/

/-- **T1.** The erasure of `2 2` forgets both numerals' annotations. -/
example : twoTwo.toCEK =
    .app (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0)))))
      (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))) := rfl

/-! ### T2: the run of `2 2` -/

/-- **T2.** The run of `2 2` reaches its final closure in six steps. -/
example : Relation.ReflTransGen CEK.Step (CEK.inj twoTwo) (.ret twoTwoResult .mt) :=
  .head .app (.head .lam (.head .arg (.head .lam (.head .fn (.single .lam)))))

/-- **T2.** The big-step derivation of `2 2`. -/
example : twoTwo ⇓ twoTwoValue := .app (.lam _) (.lam _) (.lam _)

/-- **T2.** The closure of the argument numeral represents it. -/
theorem represents_twoClos : CEK.Represents twoClos (two X) :=
  .mk (Γ := []) (A := X ⇒ X) (B := X ⇒ X) (σ := Sub.id) (.lam (twoBody X)) .nil

/-- **T2.** The final closure represents the big-step value of `2 2`. -/
example : CEK.Represents twoTwoResult twoTwoValue :=
  .mk (Γ := [(X ⇒ X) ⇒ (X ⇒ X)]) (A := X ⇒ X) (B := X ⇒ X) (σ := Sub.single (two X))
    (twoBody (X ⇒ X)) (.cons represents_twoClos .nil)

/-! ### T3: the run of `(λx. x) (λx. x)` -/

/-- The identity at type `X`. -/
abbrev idX : Tm [] (X ⇒ X) := .lam (.var .zero)

/-- The identity at type `X ⇒ X`. -/
abbrev idXX : Tm [] ((X ⇒ X) ⇒ (X ⇒ X)) := .lam (.var .zero)

/-- The closure of the identity in the empty environment. -/
abbrev idClos : CEK.Clos := .clos (.var 0) []

/-- **T3.** The run of `(λx. x) (λx. x)` returns the closure of the identity. -/
example : Relation.ReflTransGen CEK.Step (CEK.inj (.app idXX idX)) (.ret idClos .mt) :=
  .head .app (.head .lam (.head .arg (.head .lam (.head .fn (.single (.var rfl))))))

/-- **T3.** The big-step value of `(λx. x) (λx. x)` is the identity. -/
example : Tm.app idXX idX ⇓ idX := .app (.lam _) (.lam _) (.lam _)

/-- **T3.** The closure of the identity represents it. -/
theorem represents_idClos : CEK.Represents idClos idX :=
  .mk (Γ := []) (A := X) (B := X) (σ := Sub.id) (.var .zero) .nil

/-! ### T4: a value does not determine its closure -/

/-- A second closure of the identity, in an environment with one entry. -/
abbrev idClos' : CEK.Clos := .clos (.var 0) [idClos]

/-- **T4.** The second closure also represents the identity. -/
theorem represents_idClos' : CEK.Represents idClos' idX :=
  .mk (Γ := [X ⇒ X]) (A := X) (B := X) (σ := Sub.single idX) (.var .zero)
    (.cons represents_idClos .nil)

/-- **T4.** The two closures differ. -/
example : idClos ≠ idClos' := by simp

/-- **T4.** The run of the identity returns the first closure. -/
example : Relation.ReflTransGen CEK.Step (CEK.inj idX) (.ret idClos .mt) := .single .lam

/-- **T4.** The run of the identity never returns the second closure. -/
theorem not_steps_idClos' :
    ¬ Relation.ReflTransGen CEK.Step (CEK.inj idX) (.ret idClos' .mt) := by
  intro h
  change Relation.ReflTransGen CEK.Step (.eval (.lam (.var 0)) [] .mt) (.ret idClos' .mt) at h
  rcases Relation.ReflTransGen.cases_head h with h0 | ⟨s, hs, hrest⟩
  · cases h0
  · cases hs
    rcases Relation.ReflTransGen.cases_head hrest with h1 | ⟨s', hs', -⟩
    · simp at h1
    · exact CEK.ret_mt_terminal _ _ hs'

/-- **T4.** Reaching every closure that represents the value is false. -/
example : ¬ ∀ c : CEK.Clos, CEK.Represents c idX →
    Relation.ReflTransGen CEK.Step (CEK.inj idX) (.ret c .mt) :=
  fun h => not_steps_idClos' (h idClos' represents_idClos')

/-! ### T4b: a closure does not determine its value -/

/-- The body `(λ_{F ⇒ F}. a) (λ_F. z)` in the context `a : X`; its erasure does not depend on
`F`. -/
abbrev bodyF (F : Ty Unit) : Tm [X] X :=
  .app (.lam (A := F ⇒ F) (.var (.succ .zero))) (.lam (A := F) (.var .zero))

/-- The value `λa. (λ_{F ⇒ F}. a) (λ_F. z)` of type `X ⇒ X`. -/
abbrev wF (F : Ty Unit) : Tm [] (X ⇒ X) := .lam (bodyF F)

/-- The closure that the run of `wF X` returns. -/
abbrev cF : CEK.Clos := .clos (.app (.lam (.var 1)) (.lam (.var 0))) []

/-- **T4b.** The closure represents `wF F` for every `F`. -/
theorem represents_cF (F : Ty Unit) : CEK.Represents cF (wF F) :=
  .mk (Γ := []) (A := X) (B := X) (σ := Sub.id) (bodyF F) .nil

/-- **T4b.** Two of these values differ. -/
theorem wF_ne : wF X ≠ wF (X ⇒ X) := by
  simp

/-- **T4b.** The run of `wF X` returns the closure. -/
example : Relation.ReflTransGen CEK.Step (CEK.inj (wF X)) (.ret cF .mt) := .single .lam

/-- **T4b.** `wF X` does not evaluate to `wF (X ⇒ X)`. -/
theorem not_eval_wF : ¬ wF X ⇓ wF (X ⇒ X) := fun h => wF_ne (Eval.deterministic (.lam _) h)

/-- **T4b.** The value-level form of correctness is false: the run of `wF X` reaches a closure
that represents `wF (X ⇒ X)`, a value that `wF X` does not evaluate to. -/
example : ¬ ∀ t w : Tm [] (X ⇒ X),
    (∃ c, Relation.ReflTransGen CEK.Step (CEK.inj t) (.ret c .mt) ∧ CEK.Represents c w) →
      t ⇓ w :=
  fun h => not_eval_wF (h (wF X) (wF (X ⇒ X)) ⟨cF, .single .lam, represents_cF _⟩)

/-- **T4b.** The erasure-level correspondence holds for both values: they share the erasure of
the big-step value `wF X`. -/
example : (wF X).toCEK = (wF (X ⇒ X)).toCEK := rfl

/-! ### T5: an ill-scoped program is stuck and not typed -/

/-- **T5.** A variable outside the empty environment has no successor. -/
theorem stuck_var (s : CEK.State) : ¬ CEK.Step (.eval (.var 0) [] .mt) s := by
  intro h
  cases h with
  | var hv => simp at hv

private theorem not_stateTy_var_aux {s : CEK.State} {R : Ty Unit} (h : CEK.StateTy s R)
    (hs : s = .eval (.var 0) [] .mt) : False := by
  cases h with
  | eval t he hk =>
    injection hs with ht he'
    subst he'
    cases he
    cases t with
    | var x => cases x
    | app f a => simp [Tm.toCEK, RawTm.untype] at ht
    | lam b => simp [Tm.toCEK, RawTm.untype] at ht
  | ret hc hk => cases hs

/-- **T5.** The stuck state is not typed at any type. -/
example (R : Ty Unit) : ¬ CEK.StateTy (.eval (.var 0) [] .mt) R :=
  fun h => not_stateTy_var_aux h rfl

/-- **T5.** Progress needs its typing hypothesis. -/
example : ¬ ∀ s : CEK.State, (∃ s', CEK.Step s s') ∨ ∃ c, s = .ret c .mt := by
  intro h
  rcases h (.eval (.var 0) [] .mt) with ⟨s', hs'⟩ | ⟨c, hc⟩
  · exact stuck_var s' hs'
  · cases hc

/-! ### T6: `ω ω` diverges -/

/-- The body `x x` of `ω = λx. x x`. -/
abbrev omegaBody : CEK.Tm := .app (.var 0) (.var 0)

/-- The program `ω ω`. -/
abbrev omegaOmega : CEK.Tm := .app (.lam omegaBody) (.lam omegaBody)

/-- The closure of `ω`. -/
abbrev omegaClos : CEK.Clos := .clos omegaBody []

/-- **T6.** The run of `ω ω` returns, after five steps, to the state that applies the closure of
`ω` to itself. -/
example : Relation.ReflTransGen CEK.Step (.ret omegaClos (.fn omegaClos .mt))
    (.ret omegaClos (.fn omegaClos .mt)) :=
  .head .fn (.head .app (.head (.var rfl) (.head .arg (.single (.var rfl)))))

/-- The states of the run of `ω ω`. -/
def OmegaRun (s : CEK.State) : Prop :=
  s = .eval omegaOmega [] .mt ∨
  s = .eval (.lam omegaBody) [] (.arg (.lam omegaBody) [] .mt) ∨
  s = .ret omegaClos (.arg (.lam omegaBody) [] .mt) ∨
  s = .eval (.lam omegaBody) [] (.fn omegaClos .mt) ∨
  s = .ret omegaClos (.fn omegaClos .mt) ∨
  s = .eval omegaBody [omegaClos] .mt ∨
  s = .eval (.var 0) [omegaClos] (.arg (.var 0) [omegaClos] .mt) ∨
  s = .ret omegaClos (.arg (.var 0) [omegaClos] .mt) ∨
  s = .eval (.var 0) [omegaClos] (.fn omegaClos .mt)

private theorem omegaRun_step {s s' : CEK.State} (h : OmegaRun s) (hs : CEK.Step s s') :
    OmegaRun s' := by
  unfold OmegaRun at h ⊢
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hs <;>
    simp_all

private theorem omegaRun_steps {s : CEK.State}
    (h : Relation.ReflTransGen CEK.Step (.eval omegaOmega [] .mt) s) : OmegaRun s := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hs ih => exact omegaRun_step ih hs

/-- **T6.** The run of `ω ω` never reaches a final state. -/
example (c : CEK.Clos) :
    ¬ Relation.ReflTransGen CEK.Step (.eval omegaOmega [] .mt) (.ret c .mt) := by
  intro h
  have := omegaRun_steps h
  simp [OmegaRun] at this

/-! ### T7: typed states -/

/-- **T7.** The initial state of `2 2` is typed. -/
example : CEK.StateTy (CEK.inj twoTwo) ((X ⇒ X) ⇒ (X ⇒ X)) := .eval twoTwo .nil .mt

/-- **T7.** The final state of the run of `2 2` is typed. -/
example : CEK.StateTy (.ret twoTwoResult .mt) ((X ⇒ X) ⇒ (X ⇒ X)) :=
  .ret (.mk (twoBody (X ⇒ X)) (.cons (.mk (.lam (twoBody X)) .nil) .nil)) .mt

/-! ### T8: ill-typed environments and continuations -/

/-- **T8.** The empty environment is not typed by a nonempty context. -/
example : ¬ CEK.EnvTy ([] : List CEK.Clos) [X] := fun h => nomatch h

/-- **T8.** A nonempty environment is not typed by the empty context. -/
example : ¬ CEK.EnvTy [idClos] ([] : List (Ty Unit)) := fun h => nomatch h

/-- **T8.** The empty continuation does not take a value of one type to a result of another. -/
example : ¬ CEK.KontTy .mt X (X ⇒ X) := fun h => nomatch h

/-- **T8.** An argument frame does not take a value of base type. -/
example (u : CEK.Tm) (e : List CEK.Clos) (k : CEK.Kont) (R : Ty Unit) :
    ¬ CEK.KontTy (.arg u e k) X R := by
  intro h
  cases h

end Cslib.Languages.LambdaCalculus.StlcCEKCorrectnessTests
