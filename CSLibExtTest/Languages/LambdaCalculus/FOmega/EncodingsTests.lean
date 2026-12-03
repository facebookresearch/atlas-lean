/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.LambdaCalculus.FOmega.Encodings
import CSLibExt.Languages.LambdaCalculus.FOmega.Syntax
import CSLibExt.Languages.LambdaCalculus.FOmega.Terms
import CSLibExt.Languages.LambdaCalculus.FOmega.Typing
import CSLibExt.Languages.LambdaCalculus.FOmega.Safety
import Mathlib.Logic.Relation

@[expose] public section

set_option autoImplicit false

namespace Cslib.Languages.LambdaCalculus.FOmega.EncodingsTests

private def ts2 : Fin 2 → Ty [.star] .star :=
  Fin.cases (.var .zero) (fun _ => .arr (.var .zero) (.var .zero))

-- `Record.typing_tuple` over a type variable and an arrow type.
example (es : Fin 2 → Tm [.star] 2) (h : ∀ i, Typing ts2 (es i) (ts2 i)) :
    Typing ts2 (Record.tuple ts2 es) (Record.ty ts2) :=
  Record.typing_tuple ts2 es h

-- `Record.typing_proj` at each field of that tuple.
example (i : Fin 2) (es : Fin 2 → Tm [.star] 2)
    (h : ∀ j, Typing ts2 (es j) (ts2 j)) :
    Typing ts2 (Record.proj ts2 i (Record.tuple ts2 es)) (ts2 i) :=
  Record.typing_proj ts2 i (Record.typing_tuple ts2 es h)

-- `Record.ty` with no fields.
example {Δ : List Kind} (ts : Fin 0 → Ty Δ .star) :
    Record.ty (n := 0) ts =
      .all (κ := .star) (.arr (.var .zero) (.var .zero)) :=
  rfl

-- `Record.fnTy` at two fields.
example {Δ : List Kind} (us : Fin 2 → Ty Δ .star) (Y : Ty Δ .star) :
    Record.fnTy (n := 2) us Y = .arr (us 0) (.arr (us 1) Y) :=
  rfl

-- `Record.apps` at two arguments.
example {Δ : List Kind} {m : Nat} (f : Tm Δ m) (as : Fin 2 → Tm Δ m) :
    Record.apps (n := 2) f as = .app (.app f (as 0)) (as 1) :=
  rfl

-- `Record.lams` at two binders.
example {Δ : List Kind} {m : Nat} (ts : Fin 2 → Ty Δ .star)
    (b : Tm Δ (m + 2)) :
    Record.lams (n := 2) ts b = .lam (ts 0) (.lam (ts 1) b) :=
  rfl

-- `ExistsN.ty`, `ExistsN.pack` and `ExistsN.unpack` at the empty telescope.
example {Δ : List Kind} (T : Ty ([].reverseAux Δ) .star) :
    ExistsN.ty [] T = T :=
  rfl

example {Δ : List Kind} {m : Nat} (T : Ty ([].reverseAux Δ) .star)
    (e : Tm Δ m) :
    ExistsN.pack [] T .nil e = e :=
  rfl

example {Δ : List Kind} {m : Nat} (T : Ty ([].reverseAux Δ) .star)
    (R : Ty Δ .star) (e : Tm Δ m) (body : Tm ([].reverseAux Δ) (m + 1)) :
    ExistsN.unpack [] T R e body = .app (.lam T body) e :=
  rfl

-- Projection index: field 0 of three is the outermost selector binder, index 2.
example {Δ : List Kind} {m : Nat} (ts : Fin 3 → Ty Δ .star) (t : Tm Δ m) :
    Record.proj ts 0 t =
      .app (.tapp t (ts 0)) (Record.lams ts (.var ⟨2, by omega⟩)) :=
  rfl

-- `Exists.typing_pack` at a higher-kinded witness.
example {Δ : List Kind} {m : Nat} {Γ : Ctx Δ m}
    (T : Ty (.arrow .star .star :: Δ) .star)
    (A : Ty Δ (.arrow .star .star)) {e : Tm Δ m}
    (h : Typing Γ e (T.instantiate A)) :
    Typing Γ (Exists.pack (.arrow .star .star) T A e)
      (Exists.ty (.arrow .star .star) T) :=
  Exists.typing_pack (.arrow .star .star) T A h

-- `Exists.typing_unpack` into an outer result type.
example {Δ : List Kind} {m : Nat} {Γ : Ctx Δ m}
    (T : Ty (.arrow .star .star :: Δ) .star) (R : Ty Δ .star)
    {e : Tm Δ m} {body : Tm (.arrow .star .star :: Δ) (m + 1)}
    (he : Typing Γ e (Exists.ty (.arrow .star .star) T))
    (hb : Typing (Fin.cases T (fun i => (Γ i).rename KVar.succ)) body
      (R.rename KVar.succ)) :
    Typing Γ (Exists.unpack (.arrow .star .star) T R e body) R :=
  Exists.typing_unpack (.arrow .star .star) T R he hb

-- `ExistsN.typing_pack` over a two-binder telescope.
example {Δ : List Kind} {m : Nat} {Γ : Ctx Δ m}
    (T : Ty ([.star, .arrow .star .star].reverseAux Δ) .star)
    (As : TyList Δ [.star, .arrow .star .star]) {e : Tm Δ m}
    (h : Typing Γ e (ExistsN.inst [.star, .arrow .star .star] As T)) :
    Typing Γ (ExistsN.pack [.star, .arrow .star .star] T As e)
      (ExistsN.ty [.star, .arrow .star .star] T) :=
  ExistsN.typing_pack [.star, .arrow .star .star] T As h

-- `ExistsN.typing_unpack` over a two-binder telescope.
example {Δ : List Kind} {m : Nat} {Γ : Ctx Δ m}
    (T : Ty ([.star, .arrow .star .star].reverseAux Δ) .star)
    (R : Ty Δ .star) {e : Tm Δ m}
    {body : Tm ([.star, .arrow .star .star].reverseAux Δ) (m + 1)}
    (he : Typing Γ e (ExistsN.ty [.star, .arrow .star .star] T))
    (hb : Typing
      (Fin.cases T
        (fun i => (Γ i).rename (KRen.wkN [.star, .arrow .star .star])))
      body (R.rename (KRen.wkN [.star, .arrow .star .star]))) :
    Typing Γ (ExistsN.unpack [.star, .arrow .star .star] T R e body) R :=
  ExistsN.typing_unpack [.star, .arrow .star .star] T R he hb

-- `Record.proj_tuple_steps`: projecting the middle field of a three-field record of values.
example {Δ : List Kind} {m : Nat} (ts : Fin 3 → Ty Δ .star)
    (es : Fin 3 → Tm Δ m) (hv : ∀ j, Value (es j)) :
    Relation.ReflTransGen Step (Record.proj ts 1 (Record.tuple ts es))
      (es 1) :=
  Record.proj_tuple_steps ts es 1 hv

-- `Exists.unpack_pack_steps`: unpacking a value packed at a concrete type.
example {Δ : List Kind} {m : Nat} (T : Ty (.star :: Δ) .star)
    (R : Ty Δ .star) (e : Tm Δ m) (body : Tm (.star :: Δ) (m + 1))
    (hv : Value e) :
    Relation.ReflTransGen Step
      (Exists.unpack .star T R (Exists.pack .star T (.all (.var .zero)) e)
        body)
      ((body.tySubst (Ty.single (.all (.var .zero)))).instantiate e) :=
  Exists.unpack_pack_steps .star T R (.all (.var .zero)) body hv

-- The commutation laws `Record.ty_rename`, `Record.ty_subst`, `Exists.ty_rename`,
-- `Exists.ty_subst`, `ExistsN.ty_subst`, `Record.tuple_tySubst`, `Record.proj_tySubst`,
-- `Exists.pack_tySubst`, `Exists.unpack_tySubst`, `ExistsN.pack_tySubst` and
-- `ExistsN.unpack_tySubst`, instantiated once each.
example {Δ Ε : List Kind} {n : Nat} (ρ : KRen Δ Ε)
    (ts : Fin n → Ty Δ .star) :
    (Record.ty ts).rename ρ = Record.ty (fun i => (ts i).rename ρ) :=
  Record.ty_rename ρ ts

example {Δ Ε : List Kind} {n : Nat} (σ : Ty.Sub Δ Ε)
    (ts : Fin n → Ty Δ .star) :
    (Record.ty ts).subst σ = Record.ty (fun i => (ts i).subst σ) :=
  Record.ty_subst σ ts

example {Δ Ε : List Kind} (ρ : KRen Δ Ε) (κ : Kind)
    (T : Ty (κ :: Δ) .star) :
    (Exists.ty κ T).rename ρ = Exists.ty κ (T.rename (KRen.lift ρ)) :=
  Exists.ty_rename ρ κ T

example {Δ Ε : List Kind} (σ : Ty.Sub Δ Ε) (κ : Kind)
    (T : Ty (κ :: Δ) .star) :
    (Exists.ty κ T).subst σ = Exists.ty κ (T.subst (Ty.liftSub σ)) :=
  Exists.ty_subst σ κ T

example {Δ Ε : List Kind} (σ : Ty.Sub Δ Ε) (κs : List Kind)
    (T : Ty (κs.reverseAux Δ) .star) :
    (ExistsN.ty κs T).subst σ =
      ExistsN.ty κs (T.subst (Ty.liftSubN κs σ)) :=
  ExistsN.ty_subst σ κs T

example {Δ Ε : List Kind} {m n : Nat} (σ : Ty.Sub Δ Ε)
    (ts : Fin n → Ty Δ .star) (es : Fin n → Tm Δ m) :
    (Record.tuple ts es).tySubst σ =
      Record.tuple (fun i => (ts i).subst σ) (fun i => (es i).tySubst σ) :=
  Record.tuple_tySubst σ ts es

example {Δ Ε : List Kind} {m n : Nat} (σ : Ty.Sub Δ Ε)
    (ts : Fin n → Ty Δ .star) (i : Fin n) (t : Tm Δ m) :
    (Record.proj ts i t).tySubst σ =
      Record.proj (fun j => (ts j).subst σ) i (t.tySubst σ) :=
  Record.proj_tySubst σ ts i t

example {Δ Ε : List Kind} {m : Nat} (σ : Ty.Sub Δ Ε) (κ : Kind)
    (T : Ty (κ :: Δ) .star) (A : Ty Δ κ) (e : Tm Δ m) :
    (Exists.pack κ T A e).tySubst σ =
      Exists.pack κ (T.subst (Ty.liftSub σ)) (A.subst σ) (e.tySubst σ) :=
  Exists.pack_tySubst σ κ T A e

example {Δ Ε : List Kind} {m : Nat} (σ : Ty.Sub Δ Ε) (κ : Kind)
    (T : Ty (κ :: Δ) .star) (R : Ty Δ .star) (e : Tm Δ m)
    (body : Tm (κ :: Δ) (m + 1)) :
    (Exists.unpack κ T R e body).tySubst σ =
      Exists.unpack κ (T.subst (Ty.liftSub σ)) (R.subst σ) (e.tySubst σ)
        (body.tySubst (Ty.liftSub σ)) :=
  Exists.unpack_tySubst σ κ T R e body

example {Δ Ε : List Kind} {m : Nat} (σ : Ty.Sub Δ Ε) (κs : List Kind)
    (T : Ty (κs.reverseAux Δ) .star) (As : TyList Δ κs) (e : Tm Δ m) :
    (ExistsN.pack κs T As e).tySubst σ =
      ExistsN.pack κs (T.subst (Ty.liftSubN κs σ)) (As.subst σ)
        (e.tySubst σ) :=
  ExistsN.pack_tySubst σ κs T As e

example {Δ Ε : List Kind} {m : Nat} (σ : Ty.Sub Δ Ε) (κs : List Kind)
    (T : Ty (κs.reverseAux Δ) .star) (R : Ty Δ .star) (e : Tm Δ m)
    (body : Tm (κs.reverseAux Δ) (m + 1)) :
    (ExistsN.unpack κs T R e body).tySubst σ =
      ExistsN.unpack κs (T.subst (Ty.liftSubN κs σ)) (R.subst σ)
        (e.tySubst σ) (body.tySubst (Ty.liftSubN κs σ)) :=
  ExistsN.unpack_tySubst σ κs T R e body

/-! ### Computation rule for a two-witness telescope -/

/-- The first witness, the type `∀X. X → X` of kind `⋆`. -/
private def witA : Ty [] .star := .all (.arr (.var .zero) (.var .zero))

/-- The second witness, the operator `λX. X → X` of kind `⋆ → ⋆`. -/
private def witF : Ty [] (.arrow .star .star) := .lam (.arr (.var .zero) (.var .zero))

/-- The payload `λx : ∀X. X → X. x`, a value. -/
private def payload : Tm [] 0 := .lam witA (.var 0)

/-- The body `(λy : F A. y) x` over the telescope `A : ⋆, F : ⋆ → ⋆`: the annotation `F A` uses
both witness variables, and the argument is the payload variable `x`. -/
private def body2 : Tm ([.star, .arrow .star .star].reverseAux []) 1 :=
  .app (.lam (.app (.var .zero) (.var (.succ .zero))) (.var 0)) (.var 0)

-- `ExistsN.unpack_pack_steps` on that telescope: the reduct has `witF` applied to `witA` in the
-- annotation, each witness at the position of its type variable, and the payload as the argument.
example (T : Ty ([.star, .arrow .star .star].reverseAux []) .star) (R : Ty [] .star) :
    Relation.ReflTransGen Step
      (ExistsN.unpack [.star, .arrow .star .star] T R
        (ExistsN.pack [.star, .arrow .star .star] T (.cons witA (.cons witF .nil)) payload)
        body2)
      (.app (.lam (.app witF witA) (.var 0)) payload) :=
  ExistsN.unpack_pack_steps [.star, .arrow .star .star] T R (.cons witA (.cons witF .nil)) body2
    (Value.lam _ _)

-- One more beta step reaches the payload, which is a value.
example (T : Ty ([.star, .arrow .star .star].reverseAux []) .star) (R : Ty [] .star) :
    Relation.ReflTransGen Step
      (ExistsN.unpack [.star, .arrow .star .star] T R
        (ExistsN.pack [.star, .arrow .star .star] T (.cons witA (.cons witF .nil)) payload)
        body2)
      payload ∧ Value payload :=
  ⟨(ExistsN.unpack_pack_steps [.star, .arrow .star .star] T R (.cons witA (.cons witF .nil))
      body2 (Value.lam _ _)).tail (Step.beta (Value.lam _ _)), Value.lam _ _⟩

end Cslib.Languages.LambdaCalculus.FOmega.EncodingsTests
