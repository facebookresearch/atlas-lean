/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.FOmega.Syntax
public import CSLibExt.Languages.LambdaCalculus.FOmega.Terms
public import CSLibExt.Languages.LambdaCalculus.FOmega.Typing
public import CSLibExt.Languages.LambdaCalculus.FOmega.Safety
import CSLibExt.Languages.LambdaCalculus.FOmega.Binding
import CSLibExt.Languages.LambdaCalculus.FOmega.TermBinding
public import CSLibExt.Languages.LambdaCalculus.SystemF.Syntax
public import Mathlib.Logic.Relation

/-!
# Church encodings of records and existentials for System F-omega.

Following Girard, Lafont and Taylor, *Proofs and Types* (§11.3.2, §11.3.5),
n-ary records and single existentials are Church encodings: a record is a
polymorphic selector consumer and an existential is its double-negation-style
encoding. N-ary existentials iterate the unary encoding in the style of
Rossberg, Russo and Dreyer ("F-ing Modules", TLDI 2010, §3, Figure 5).

Model boundaries: encodings only, no new primitives are added to the
calculus; record labels are erased and never appear in types or terms.

## References

* Jean-Yves Girard, Yves Lafont, Paul Taylor, *Proofs and Types*, Cambridge University Press
  (1989), Sections 11.3.2, "Product of types", and 11.3.5, "Existential type".
* Andreas Rossberg, Claudio V. Russo, Derek Dreyer, *F-ing Modules*, TLDI 2010 (ACM SIGPLAN
  Workshop on Types in Language Design and Implementation), Section 3, Figure 5, the notational
  abbreviations for Fω.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Languages.LambdaCalculus.FOmega

/-- Right-nested arrow type of the fields `us` ending in `Y`. -/
def Record.fnTy {Δ : List Kind} : {n : Nat} →
    (Fin n → Ty Δ .star) → Ty Δ .star → Ty Δ .star
  | 0, _, Y => Y
  | _k + 1, us, Y => .arr (us 0) (Record.fnTy (fun j => us j.succ) Y)

/-- Left-nested application of `f` to the arguments `as`. -/
def Record.apps {Δ : List Kind} {m : Nat} : {n : Nat} →
    Tm Δ m → (Fin n → Tm Δ m) → Tm Δ m
  | 0, f, _ => f
  | _k + 1, f, as => Record.apps (.app f (as 0)) (fun j => as j.succ)

/-- Lambda prefix binding the field types `ts`, peeling the last binder. -/
def Record.lams {Δ : List Kind} {m : Nat} : {n : Nat} →
    (Fin n → Ty Δ .star) → Tm Δ (m + n) → Tm Δ m
  | 0, _, b => b
  | k + 1, ts, b =>
    Record.lams (fun j : Fin k => ts j.castSucc) (.lam (ts (Fin.last k)) b)

/-- **Record types.** The Church encoding `∀X. (T₀ → … → Tₙ₋₁ → X) → X` of the record type with
field types `ts = (T₀, …, Tₙ₋₁)`, the n-ary form of the product `ΠX. (U → V → X) → X` of *Proofs and
Types*, §11.3.2. -/
def Record.ty {Δ : List Kind} {n : Nat} (ts : Fin n → Ty Δ .star) :
    Ty Δ .star :=
  .all (κ := .star)
    (.arr (Record.fnTy (fun i => (ts i).rename KVar.succ) (.var .zero))
      (.var .zero))

/-- **Tuples.** The Church encoding `ΛX. λs : T₀ → … → Tₙ₋₁ → X. s e₀ … eₙ₋₁` of the tuple of the
field values `es = (e₀, …, eₙ₋₁)` with field types `ts = (T₀, …, Tₙ₋₁)`. -/
def Record.tuple {Δ : List Kind} {m n : Nat} (ts : Fin n → Ty Δ .star)
    (es : Fin n → Tm Δ m) : Tm Δ m :=
  .tabs (κ := .star)
    (.lam (Record.fnTy (fun i => (ts i).rename KVar.succ) (.var .zero))
      (Record.apps (.var 0)
        (fun i => ((es i).tyRename KVar.succ).rename Fin.succ)))

/-- **Projections.** The projection `t [Tᵢ] (λx₀ : T₀. … λxₙ₋₁ : Tₙ₋₁. xᵢ)` of field `i` from the
record `t` with field types `ts = (T₀, …, Tₙ₋₁)`: the record is applied to the field type `Tᵢ` and
to the selector returning its `i`-th argument. -/
def Record.proj {Δ : List Kind} {m n : Nat} (ts : Fin n → Ty Δ .star)
    (i : Fin n) (t : Tm Δ m) : Tm Δ m :=
  .app (.tapp t (ts i)) (Record.lams ts (.var ⟨n - 1 - i.val, by omega⟩))

/-- A spine application is typed when the head has the arrow type of the arguments. -/
private theorem typing_apps {Δ : List Kind} {m : Nat} {Γ : Ctx Δ m} :
    ∀ {n : Nat} (us : Fin n → Ty Δ .star) (Y : Ty Δ .star) {f : Tm Δ m}
      (as : Fin n → Tm Δ m), Typing Γ f (Record.fnTy us Y) →
      (∀ i, Typing Γ (as i) (us i)) → Typing Γ (Record.apps f as) Y
  | 0, _, _, _, _, hf, _ => hf
  | _ + 1, us, Y, _, as, hf, ha =>
    typing_apps (fun j => us j.succ) Y (fun j => as j.succ) (Typing.app hf (ha 0))
      (fun j => ha j.succ)

/-- **Typing of tuples.** If each field value `es i` has its field type `ts i` in the context `Γ`,
then the tuple `Record.tuple ts es` has the record type `Record.ty ts` in `Γ`. -/
theorem Record.typing_tuple {Δ : List Kind} {m n : Nat} {Γ : Ctx Δ m}
    (ts : Fin n → Ty Δ .star) (es : Fin n → Tm Δ m)
    (h : ∀ i, Typing Γ (es i) (ts i)) :
    Typing Γ (Record.tuple ts es) (Record.ty ts) := by
  unfold Record.tuple Record.ty
  refine Typing.tabs (Typing.lam ?_)
  exact typing_apps _ _ _ (Typing.var 0)
    (fun i => ((h i).tyRename KVar.succ).rename Fin.succ (fun _ => rfl))

/-- Arrow types of fields commute with kind substitution. -/
private theorem fnTy_subst {Δ Ε : List Kind} (σ : Ty.Sub Δ Ε) :
    ∀ {n : Nat} (us : Fin n → Ty Δ .star) (Y : Ty Δ .star),
      (Record.fnTy us Y).subst σ = Record.fnTy (fun j => (us j).subst σ) (Y.subst σ)
  | 0, _, _ => rfl
  | _ + 1, us, Y => by
    simp only [Record.fnTy, Ty.subst, fnTy_subst σ (fun j => us j.succ) Y]

/-- The arrow type of fields peels its last field. -/
private theorem fnTy_snoc {Δ : List Kind} :
    ∀ {k : Nat} (ts : Fin (k + 1) → Ty Δ .star) (B : Ty Δ .star),
      Record.fnTy ts B = Record.fnTy (fun j => ts j.castSucc) (.arr (ts (Fin.last k)) B)
  | 0, _, _ => rfl
  | k + 1, ts, B => by
    rw [Record.fnTy, fnTy_snoc (fun j => ts j.succ) B]
    rfl

/-- The context of the body of `lams ts`: `Γ` extended by the fields, last field newest. -/
private def extCtx {Δ : List Kind} {m : Nat} (Γ : Ctx Δ m) :
    {k : Nat} → (Fin k → Ty Δ .star) → Ctx Δ (m + k)
  | 0, _ => Γ
  | k + 1, ts => Fin.cases (ts (Fin.last k)) (extCtx Γ (fun j : Fin k => ts j.castSucc))

/-- A lambda prefix is typed by the arrow type of its fields. -/
private theorem typing_lams {Δ : List Kind} {m : Nat} (Γ : Ctx Δ m) :
    ∀ {k : Nat} (ts : Fin k → Ty Δ .star) (B : Ty Δ .star) {b : Tm Δ (m + k)},
      Typing (extCtx Γ ts) b B → Typing Γ (Record.lams ts b) (Record.fnTy ts B)
  | 0, _, _, _, hb => hb
  | k + 1, ts, B, _, hb => by
    rw [Record.lams, fnTy_snoc]
    exact typing_lams Γ (fun j : Fin k => ts j.castSucc) _ (Typing.lam hb)

/-- The selector variable of field `i` has the field's type in the body context. -/
private theorem extCtx_sel {Δ : List Kind} {m : Nat} (Γ : Ctx Δ m) :
    ∀ {n : Nat} (ts : Fin n → Ty Δ .star) (i : Fin n),
      extCtx Γ ts ⟨n - 1 - i.val, by omega⟩ = ts i
  | 0, _, i => i.elim0
  | k + 1, ts, i => by
    induction i using Fin.lastCases with
    | last =>
      have h0 : (⟨k + 1 - 1 - (Fin.last k).val, by omega⟩ : Fin (m + (k + 1))) = 0 := by
        ext
        simp
      rw [h0]
      rfl
    | cast j =>
      have hs : (⟨k + 1 - 1 - j.castSucc.val, by omega⟩ : Fin (m + (k + 1))) =
          Fin.succ (⟨k - 1 - j.val, by omega⟩ : Fin (m + k)) := by
        ext
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      rw [hs]
      exact extCtx_sel Γ (fun j : Fin k => ts j.castSucc) j

/-- **Typing of projections.** If `t` has the record type `Record.ty ts` in the context `Γ`, then
the projection `Record.proj ts i t` of field `i` has the field type `ts i` in `Γ`. -/
theorem Record.typing_proj {Δ : List Kind} {m n : Nat} {Γ : Ctx Δ m}
    (ts : Fin n → Ty Δ .star) (i : Fin n) {t : Tm Δ m}
    (h : Typing Γ t (Record.ty ts)) :
    Typing Γ (Record.proj ts i t) (ts i) := by
  unfold Record.proj
  have h1 := Typing.tapp (A := ts i) h
  have hA : ∀ j, ((ts j).rename KVar.succ).subst (Ty.single (ts i)) = ts j :=
    fun j => Ty.instantiate_rename_succ (ts j) (ts i)
  have heq : (Ty.arr (Record.fnTy (fun j => (ts j).rename KVar.succ) (Ty.var KVar.zero))
      (Ty.var KVar.zero)).instantiate (ts i) = Ty.arr (Record.fnTy ts (ts i)) (ts i) := by
    change Ty.arr ((Record.fnTy (fun j => (ts j).rename KVar.succ) (Ty.var KVar.zero)).subst
      (Ty.single (ts i))) (ts i) = _
    rw [fnTy_subst]
    simp only [hA]
    rfl
  rw [heq] at h1
  refine Typing.app h1 (typing_lams Γ ts (ts i) ?_)
  have hv := Typing.var (Γ := extCtx Γ ts) ⟨n - 1 - i.val, by omega⟩
  rwa [extCtx_sel] at hv

/-- Arrow types of fields commute with kind renaming. -/
private theorem fnTy_rename {Δ Ε : List Kind} (ρ : KRen Δ Ε) :
    ∀ {n : Nat} (us : Fin n → Ty Δ .star) (Y : Ty Δ .star),
      (Record.fnTy us Y).rename ρ = Record.fnTy (fun j => (us j).rename ρ) (Y.rename ρ)
  | 0, _, _ => rfl
  | _ + 1, us, Y => by
    simp only [Record.fnTy, Ty.rename, fnTy_rename ρ (fun j => us j.succ) Y]

/-- Record types commute with kind renaming. -/
theorem Record.ty_rename {Δ Ε : List Kind} {n : Nat} (ρ : KRen Δ Ε)
    (ts : Fin n → Ty Δ .star) :
    (Record.ty ts).rename ρ = Record.ty (fun i => (ts i).rename ρ) := by
  unfold Record.ty
  simp only [Ty.rename, fnTy_rename, Ty.rename_rename]
  rfl

/-- Record types commute with kind substitution. -/
theorem Record.ty_subst {Δ Ε : List Kind} {n : Nat} (σ : Ty.Sub Δ Ε)
    (ts : Fin n → Ty Δ .star) :
    (Record.ty ts).subst σ = Record.ty (fun i => (ts i).subst σ) := by
  unfold Record.ty
  simp only [Ty.subst, fnTy_subst, Ty.subst_lift_rename]
  rfl

/-- Spine applications commute with type substitution. -/
private theorem apps_tySubst {Δ Ε : List Kind} {m : Nat} (θ : Ty.Sub Δ Ε) :
    ∀ {n : Nat} (f : Tm Δ m) (as : Fin n → Tm Δ m),
      (Record.apps f as).tySubst θ = Record.apps (f.tySubst θ) (fun j => (as j).tySubst θ)
  | 0, _, _ => rfl
  | _ + 1, f, as => apps_tySubst θ (.app f (as 0)) (fun j => as j.succ)

/-- Tuples commute with type substitution in types and values. -/
theorem Record.tuple_tySubst {Δ Ε : List Kind} {m n : Nat} (σ : Ty.Sub Δ Ε)
    (ts : Fin n → Ty Δ .star) (es : Fin n → Tm Δ m) :
    (Record.tuple ts es).tySubst σ =
      Record.tuple (fun i => (ts i).subst σ) (fun i => (es i).tySubst σ) := by
  unfold Record.tuple
  simp only [Tm.tySubst, Ty.subst, fnTy_subst, Ty.subst_lift_rename, apps_tySubst,
    Tm.tySubst_rename, Tm.tyRename_succ_tySubst_liftSub]
  rfl

/-- Lambda prefixes commute with type substitution. -/
private theorem lams_tySubst {Δ Ε : List Kind} {m : Nat} (σ : Ty.Sub Δ Ε) :
    ∀ {n : Nat} (ts : Fin n → Ty Δ .star) (b : Tm Δ (m + n)),
      (Record.lams ts b).tySubst σ = Record.lams (fun j => (ts j).subst σ) (b.tySubst σ)
  | 0, _, _ => rfl
  | k + 1, ts, b => by
    rw [Record.lams, lams_tySubst σ (fun j : Fin k => ts j.castSucc) (.lam (ts (Fin.last k)) b)]
    rfl

/-- Projections commute with type substitution in types and terms. -/
theorem Record.proj_tySubst {Δ Ε : List Kind} {m n : Nat} (σ : Ty.Sub Δ Ε)
    (ts : Fin n → Ty Δ .star) (i : Fin n) (t : Tm Δ m) :
    (Record.proj ts i t).tySubst σ =
      Record.proj (fun j => (ts j).subst σ) i (t.tySubst σ) := by
  unfold Record.proj
  simp only [Tm.tySubst, lams_tySubst]

/-- Substituting the newest term variable cancels term weakening, read through
`Tm.instantiate`. -/
private theorem subst_cases_rename_succ {Δ : List Kind} {m : Nat} (t a : Tm Δ m) :
    (t.rename Fin.succ).subst (Fin.cases a Tm.var) = t :=
  Tm.instantiate_rename_succ t a

/-- Spine applications commute with term substitution. -/
private theorem apps_subst {Δ : List Kind} {m k : Nat} (σ : Fin m → Tm Δ k) :
    ∀ {n : Nat} (f : Tm Δ m) (as : Fin n → Tm Δ m),
      (Record.apps f as).subst σ = Record.apps (f.subst σ) (fun j => (as j).subst σ)
  | 0, _, _ => rfl
  | _ + 1, f, as => apps_subst σ (.app f (as 0)) (fun j => as j.succ)

/-- A spine application peels its last argument. -/
private theorem apps_snoc {Δ : List Kind} {m : Nat} :
    ∀ {k : Nat} (f : Tm Δ m) (as : Fin (k + 1) → Tm Δ m),
      Record.apps f as = .app (Record.apps f (fun j => as j.castSucc)) (as (Fin.last k))
  | 0, _, _ => rfl
  | k + 1, f, as => by
    rw [Record.apps, apps_snoc (.app f (as 0)) (fun j => as j.succ)]
    rfl

/-- A nonempty lambda prefix is a value. -/
private theorem lams_value {Δ : List Kind} {m : Nat} :
    ∀ {k : Nat} (ts : Fin (k + 1) → Ty Δ .star) (b : Tm Δ (m + (k + 1))),
      Value (Record.lams ts b)
  | 0, _, _ => Value.lam _ _
  | k + 1, ts, _ => lams_value (fun j : Fin (k + 1) => ts j.castSucc) _

/-- The environment substitution: the binders of `lams` receive `es`, last binder newest. -/
private def envSub {Δ : List Kind} {m : Nat} :
    {n : Nat} → (Fin n → Tm Δ m) → Fin (m + n) → Tm Δ m
  | 0, _ => Tm.var
  | k + 1, es => Fin.cases (es (Fin.last k)) (envSub (fun j : Fin k => es j.castSucc))

/-- A lambda prefix applied to values steps to its body under the environment
substitution. -/
private theorem apps_lams_steps {Δ : List Kind} {m : Nat} :
    ∀ {n : Nat} (ts : Fin n → Ty Δ .star) (b : Tm Δ (m + n)) (es : Fin n → Tm Δ m),
      (∀ j, Value (es j)) →
        Relation.ReflTransGen Step (Record.apps (Record.lams ts b) es) (b.subst (envSub es))
  | 0, _, b, _, _ => by
    rw [envSub, Tm.subst_id]
    exact .refl
  | k + 1, ts, b, es, hv => by
    rw [apps_snoc, Record.lams]
    have ih := apps_lams_steps (fun j : Fin k => ts j.castSucc) (.lam (ts (Fin.last k)) b)
      (fun j => es j.castSucc) (fun j => hv j.castSucc)
    refine (ih.lift (fun t => Tm.app t (es (Fin.last k))) (fun _ _ hs => Step.appFun hs)).tail ?_
    simp only [Tm.subst]
    have heq : (b.subst (Tm.liftSub (envSub fun j => es j.castSucc))).instantiate
        (es (Fin.last k)) = b.subst (envSub es) := by
      rw [Tm.instantiate, Tm.subst_subst]
      congr 1
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact subst_cases_rename_succ _ _
    rw [← heq]
    exact Step.beta (hv (Fin.last k))

/-- The environment substitution sends the selector variable of field `i` to `es i`. -/
private theorem envSub_sel {Δ : List Kind} {m : Nat} :
    ∀ {n : Nat} (es : Fin n → Tm Δ m) (i : Fin n),
      envSub es ⟨n - 1 - i.val, by omega⟩ = es i
  | 0, _, i => i.elim0
  | k + 1, es, i => by
    induction i using Fin.lastCases with
    | last =>
      have h0 : (⟨k + 1 - 1 - (Fin.last k).val, by omega⟩ : Fin (m + (k + 1))) = 0 := by
        ext
        simp
      rw [h0]
      rfl
    | cast j =>
      have hs : (⟨k + 1 - 1 - j.castSucc.val, by omega⟩ : Fin (m + (k + 1))) =
          Fin.succ (⟨k - 1 - j.val, by omega⟩ : Fin (m + k)) := by
        ext
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      rw [hs]
      exact envSub_sel (fun j : Fin k => es j.castSucc) j

/-- Projecting a tuple of values reduces to the projected field value. -/
theorem Record.proj_tuple_steps {Δ : List Kind} {m n : Nat}
    (ts : Fin n → Ty Δ .star) (es : Fin n → Tm Δ m) (i : Fin n)
    (hv : ∀ j, Value (es j)) :
    Relation.ReflTransGen Step (Record.proj ts i (Record.tuple ts es))
      (es i) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := i.pos; omega⟩
  unfold Record.proj Record.tuple
  refine .head (Step.appFun (Step.tybeta _ (ts i))) ?_
  simp only [Tm.tySubst, apps_tySubst, Tm.tySubst_rename, Tm.tyRename_succ_tySubst_single]
  refine .head (Step.beta (lams_value ts _)) ?_
  rw [Tm.instantiate, apps_subst]
  simp only [Tm.subst, Fin.cases_zero, subst_cases_rename_succ]
  refine (apps_lams_steps ts _ es hv).trans ?_
  simp only [Tm.subst, envSub_sel]
  exact .refl

/-- Lift a kind substitution under the telescope `κs` of binders. -/
def Ty.liftSubN {Δ Ε : List Kind} : (κs : List Kind) → Ty.Sub Δ Ε →
    Ty.Sub (κs.reverseAux Δ) (κs.reverseAux Ε)
  | [], σ => σ
  | _κ :: κs, σ => Ty.liftSubN κs (Ty.liftSub σ)

/-- Weaken a kind variable under the telescope `κs` of binders. -/
def KRen.wkN {Δ : List Kind} : (κs : List Kind) → KRen Δ (κs.reverseAux Δ)
  | [] => fun x => x
  | _κ :: κs => fun x => KRen.wkN κs (.succ x)

/-- Witness type lists indexed by the telescope `κs` of kinds. -/
inductive TyList (Δ : List Kind) : List Kind → Type where
  | nil : TyList Δ []
  | cons {κ : Kind} {κs : List Kind} :
    Ty Δ κ → TyList Δ κs → TyList Δ (κ :: κs)

/-- Apply a kind substitution to every entry of a witness type list. -/
def TyList.subst {Δ Ε : List Kind} {κs : List Kind} (σ : Ty.Sub Δ Ε) :
    TyList Δ κs → TyList Ε κs
  | .nil => .nil
  | .cons A As => .cons (A.subst σ) (As.subst σ)

/-- **Existential types.** The Church encoding `∀Y. (∀X : κ. T → Y) → Y` of the existential type
`∃X : κ. T`, the existential type `ΠY. (ΠX. (V → Y)) → Y` of *Proofs and Types*, §11.3.5, with the
witness kind generalized to `κ`. -/
def Exists.ty {Δ : List Kind} (κ : Kind) (T : Ty (κ :: Δ) .star) :
    Ty Δ .star :=
  .all (κ := .star)
    (.arr
      (.all (κ := κ)
        (.arr (T.rename (KRen.lift KVar.succ)) (.var (.succ .zero))))
      (.var .zero))

/-- **Packing.** The Church encoding `ΛY. λk : (∀X : κ. T → Y). k [A] e` of the package of the
witness type `A` and the value `e`. -/
def Exists.pack {Δ : List Kind} {m : Nat} (κ : Kind) (T : Ty (κ :: Δ) .star)
    (A : Ty Δ κ) (e : Tm Δ m) : Tm Δ m :=
  .tabs (κ := .star)
    (.lam
      (.all (κ := κ)
        (.arr (T.rename (KRen.lift KVar.succ)) (.var (.succ .zero))))
      (.app (.tapp (.var 0) (A.rename KVar.succ))
        ((e.tyRename KVar.succ).rename Fin.succ)))

/-- **Unpacking.** The Church encoding `e [R] (ΛX : κ. λx : T. body)` of unpacking the package `e`
at the result type `R`: in `body`, the witness type is the type variable `X` and the payload is the
term variable `x`. -/
def Exists.unpack {Δ : List Kind} {m : Nat} (κ : Kind) (T : Ty (κ :: Δ) .star)
    (R : Ty Δ .star) (e : Tm Δ m) (body : Tm (κ :: Δ) (m + 1)) : Tm Δ m :=
  .app (.tapp e R) (.tabs (κ := κ) (.lam T body))

/-- **Typing of packages.** If `e` has the type `T.instantiate A`, the body `T` with the witness
type `A` for its bound type variable, in the context `Γ`, then the package `Exists.pack κ T A e`
has the existential type `Exists.ty κ T` in `Γ`. -/
theorem Exists.typing_pack {Δ : List Kind} {m : Nat} {Γ : Ctx Δ m} (κ : Kind)
    (T : Ty (κ :: Δ) .star) (A : Ty Δ κ) {e : Tm Δ m}
    (h : Typing Γ e (T.instantiate A)) :
    Typing Γ (Exists.pack κ T A e) (Exists.ty κ T) := by
  unfold Exists.pack Exists.ty
  refine Typing.tabs (Typing.lam ?_)
  have ht := Typing.tapp (A := A.rename KVar.succ) (Typing.var (Γ := Fin.cases
    (Ty.all (Ty.arr (T.rename (KRen.lift KVar.succ)) (Ty.var (KVar.succ KVar.zero))))
    (fun i => (Γ i).rename KVar.succ)) 0)
  have heq : (Ty.arr (T.rename (KRen.lift KVar.succ))
      (Ty.var (KVar.succ KVar.zero))).instantiate (A.rename KVar.succ) =
      Ty.arr ((T.instantiate A).rename KVar.succ) (Ty.var KVar.zero) := by
    rw [Ty.rename_instantiate]
    rfl
  rw [heq] at ht
  exact Typing.app ht ((h.tyRename KVar.succ).rename Fin.succ (fun _ => rfl))

/-- Instantiating the fresh binder of a weakened body under one binder gives the body back. -/
private theorem rename_lift_succ_subst_liftSub_single {Δ : List Kind} {κ μ : Kind}
    (T : Ty (κ :: Δ) μ) (R : Ty Δ .star) :
    (T.rename (KRen.lift KVar.succ)).subst (Ty.liftSub (Ty.single R)) = T := by
  rw [Ty.subst_rename]
  refine (Ty.subst_congr (τ := Ty.var) (fun x => ?_) T).trans (Ty.subst_id T)
  cases x <;> rfl

/-- **Typing of unpacking.** If `e` has the existential type `Exists.ty κ T` in the context `Γ`,
and `body` has the type `R` weakened past the new type variable of kind `κ`, in the context `Γ`
weakened past that type variable and extended by a term variable of type `T`, then
`Exists.unpack κ T R e body` has the type `R` in `Γ`. -/
theorem Exists.typing_unpack {Δ : List Kind} {m : Nat} {Γ : Ctx Δ m} (κ : Kind)
    (T : Ty (κ :: Δ) .star) (R : Ty Δ .star) {e : Tm Δ m}
    {body : Tm (κ :: Δ) (m + 1)} (he : Typing Γ e (Exists.ty κ T))
    (hb : Typing (Fin.cases T (fun i => (Γ i).rename KVar.succ)) body
      (R.rename KVar.succ)) :
    Typing Γ (Exists.unpack κ T R e body) R := by
  unfold Exists.unpack
  have h1 := Typing.tapp (A := R) he
  have heq : (Ty.arr (Ty.all (Ty.arr (T.rename (KRen.lift KVar.succ))
      (Ty.var (KVar.succ KVar.zero)))) (Ty.var KVar.zero)).instantiate R =
      Ty.arr (Ty.all (Ty.arr T (R.rename KVar.succ))) R := by
    change Ty.arr (Ty.all (Ty.arr ((T.rename (KRen.lift KVar.succ)).subst
      (Ty.liftSub (Ty.single R))) (R.rename KVar.succ))) R = _
    rw [rename_lift_succ_subst_liftSub_single]
  rw [heq] at h1
  exact Typing.app h1 (Typing.tabs (Typing.lam hb))

/-- Weakening under one binder commutes with a doubly lifted renaming. -/
private theorem rename_lift_succ_rename_lift_lift {Δ Ε : List Kind} {κ μ ν : Kind}
    (ρ : KRen Δ Ε) (T : Ty (κ :: Δ) ν) :
    (T.rename (KRen.lift (KVar.succ (μ := μ)))).rename (KRen.lift (KRen.lift ρ)) =
      (T.rename (KRen.lift ρ)).rename (KRen.lift KVar.succ) := by
  rw [Ty.rename_rename, Ty.rename_rename]
  refine Ty.rename_congr (fun x => ?_) T
  cases x <;> rfl

/-- Existential types commute with kind renaming. -/
theorem Exists.ty_rename {Δ Ε : List Kind} (ρ : KRen Δ Ε) (κ : Kind)
    (T : Ty (κ :: Δ) .star) :
    (Exists.ty κ T).rename ρ = Exists.ty κ (T.rename (KRen.lift ρ)) := by
  unfold Exists.ty
  simp only [Ty.rename, rename_lift_succ_rename_lift_lift]
  rfl

/-- Weakening under one binder commutes with a doubly lifted substitution. -/
private theorem rename_lift_succ_subst_liftSub_liftSub {Δ Ε : List Kind} {κ μ ν : Kind}
    (σ : Ty.Sub Δ Ε) (T : Ty (κ :: Δ) ν) :
    (T.rename (KRen.lift (KVar.succ (μ := μ)))).subst (Ty.liftSub (Ty.liftSub σ)) =
      (T.subst (Ty.liftSub σ)).rename (KRen.lift KVar.succ) := by
  rw [Ty.subst_rename, Ty.rename_subst]
  refine Ty.subst_congr (fun x => ?_) T
  cases x with
  | zero => rfl
  | succ y =>
    change Ty.rename KVar.succ (Ty.rename KVar.succ (σ y)) =
      Ty.rename (KRen.lift KVar.succ) (Ty.rename KVar.succ (σ y))
    rw [Ty.rename_rename, Ty.rename_rename]
    rfl

/-- Existential types commute with kind substitution. -/
theorem Exists.ty_subst {Δ Ε : List Kind} (σ : Ty.Sub Δ Ε) (κ : Kind)
    (T : Ty (κ :: Δ) .star) :
    (Exists.ty κ T).subst σ = Exists.ty κ (T.subst (Ty.liftSub σ)) := by
  unfold Exists.ty
  simp only [Ty.subst, rename_lift_succ_subst_liftSub_liftSub]
  rfl

/-- Packs commute with type substitution in types and values. -/
theorem Exists.pack_tySubst {Δ Ε : List Kind} {m : Nat} (σ : Ty.Sub Δ Ε)
    (κ : Kind) (T : Ty (κ :: Δ) .star) (A : Ty Δ κ) (e : Tm Δ m) :
    (Exists.pack κ T A e).tySubst σ =
      Exists.pack κ (T.subst (Ty.liftSub σ)) (A.subst σ) (e.tySubst σ) := by
  unfold Exists.pack
  simp only [Tm.tySubst, Ty.subst, rename_lift_succ_subst_liftSub_liftSub,
    Ty.subst_lift_rename, Tm.tySubst_rename, Tm.tyRename_succ_tySubst_liftSub]
  rfl

/-- Unpacks commute with type substitution in types and terms. -/
theorem Exists.unpack_tySubst {Δ Ε : List Kind} {m : Nat} (σ : Ty.Sub Δ Ε)
    (κ : Kind) (T : Ty (κ :: Δ) .star) (R : Ty Δ .star) (e : Tm Δ m)
    (body : Tm (κ :: Δ) (m + 1)) :
    (Exists.unpack κ T R e body).tySubst σ =
      Exists.unpack κ (T.subst (Ty.liftSub σ)) (R.subst σ) (e.tySubst σ)
        (body.tySubst (Ty.liftSub σ)) := by
  rfl

/-- Unpacking a packed value reduces to the instantiated body. -/
theorem Exists.unpack_pack_steps {Δ : List Kind} {m : Nat} (κ : Kind)
    (T : Ty (κ :: Δ) .star) (R : Ty Δ .star) (A : Ty Δ κ) {e : Tm Δ m}
    (body : Tm (κ :: Δ) (m + 1)) (hv : Value e) :
    Relation.ReflTransGen Step
      (Exists.unpack κ T R (Exists.pack κ T A e) body)
      ((body.tySubst (Ty.single A)).instantiate e) := by
  unfold Exists.unpack Exists.pack
  have hA : (A.rename KVar.succ).subst (Ty.single R) = A := Ty.instantiate_rename_succ A R
  refine .head (Step.appFun (Step.tybeta _ R)) ?_
  simp only [Tm.tySubst, Tm.tySubst_rename, Tm.tyRename_succ_tySubst_single, hA]
  refine .head (Step.beta (Value.tabs _)) ?_
  simp only [Tm.instantiate, Tm.subst, Fin.cases_zero, subst_cases_rename_succ]
  refine .head (Step.appFun (Step.tybeta _ A)) ?_
  simp only [Tm.tySubst]
  exact .single (Step.beta hv)

/-- Instantiate the telescope `κs` of `T` with the witness list `As`. -/
def ExistsN.inst {Δ : List Kind} : (κs : List Kind) → TyList Δ κs →
    Ty (κs.reverseAux Δ) .star → Ty Δ .star
  | [], .nil, T => T
  | _κ :: κs, .cons A As, T =>
    ExistsN.inst κs As (T.subst (Ty.liftSubN κs (Ty.single A)))

/-- Instantiate the telescope `κs` of type variables of the term `b` with the witness list `As`,
in the order of `ExistsN.inst`. -/
def ExistsN.instTm {Δ : List Kind} {m : Nat} :
    (κs : List Kind) → TyList Δ κs → Tm (κs.reverseAux Δ) m → Tm Δ m
  | [], .nil, b => b
  | _κ :: κs, .cons A As, b =>
    ExistsN.instTm κs As (b.tySubst (Ty.liftSubN κs (Ty.single A)))

/-- Iterated existential type over the telescope `κs` with body `T`. -/
def ExistsN.ty {Δ : List Kind} : (κs : List Kind) →
    Ty (κs.reverseAux Δ) .star → Ty Δ .star
  | [], T => T
  | κ :: κs, T => Exists.ty κ (ExistsN.ty (Δ := κ :: Δ) κs T)

/-- Iterated pack of the witness list `As` and the value `e`. -/
def ExistsN.pack {Δ : List Kind} {m : Nat} : (κs : List Kind) →
    (T : Ty (κs.reverseAux Δ) .star) → TyList Δ κs → Tm Δ m → Tm Δ m
  | [], _, .nil, e => e
  | κ :: κs, T, .cons A As, e =>
    Exists.pack κ (ExistsN.ty (Δ := κ :: Δ) κs T) A
      (ExistsN.pack κs (T.subst (Ty.liftSubN κs (Ty.single A))) As e)

/-- Iterated unpack of `e` continuing with `body` at result type `R`. -/
def ExistsN.unpack {Δ : List Kind} {m : Nat} : (κs : List Kind) →
    (T : Ty (κs.reverseAux Δ) .star) → (R : Ty Δ .star) → Tm Δ m →
    Tm (κs.reverseAux Δ) (m + 1) → Tm Δ m
  | [], T, _R, e, body => .app (.lam T body) e
  | κ :: κs, T, R, e, body =>
    Exists.unpack κ (ExistsN.ty (Δ := κ :: Δ) κs T) R e
      (ExistsN.unpack (Δ := κ :: Δ) κs T (R.rename KVar.succ) (.var 0)
        (body.rename (SystemF.liftRen Fin.succ)))

/-- Iterated existential types commute with kind substitution. -/
theorem ExistsN.ty_subst {Δ Ε : List Kind} (σ : Ty.Sub Δ Ε) (κs : List Kind)
    (T : Ty (κs.reverseAux Δ) .star) :
    (ExistsN.ty κs T).subst σ =
      ExistsN.ty κs (T.subst (Ty.liftSubN κs σ)) :=
  match κs, T with
  | [], _ => rfl
  | κ :: κs, T => by
    simp only [ExistsN.ty]
    rw [Exists.ty_subst, ExistsN.ty_subst (Ty.liftSub σ) κs T]
    rfl

/-- **Typing of iterated packages.** If `e` has the type `ExistsN.inst κs As T`, the body `T` with
the witness types `As` for its telescope `κs` of bound type variables, in the context `Γ`, then the
iterated package `ExistsN.pack κs T As e` has the iterated existential type `ExistsN.ty κs T` in
`Γ`. -/
theorem ExistsN.typing_pack {Δ : List Kind} {m : Nat} {Γ : Ctx Δ m}
    (κs : List Kind) (T : Ty (κs.reverseAux Δ) .star) (As : TyList Δ κs)
    {e : Tm Δ m} (h : Typing Γ e (ExistsN.inst κs As T)) :
    Typing Γ (ExistsN.pack κs T As e) (ExistsN.ty κs T) := by
  induction κs generalizing Δ m Γ e with
  | nil => cases As; exact h
  | cons κ κs ih =>
    cases As with
    | cons A As =>
      simp only [ExistsN.pack, ExistsN.ty]
      refine Exists.typing_pack κ _ A ?_
      have h2 : (ExistsN.ty (Δ := κ :: Δ) κs T).subst (Ty.single A) =
          ExistsN.ty κs (T.subst (Ty.liftSubN κs (Ty.single A))) :=
        ExistsN.ty_subst (Ty.single A) κs T
      convert ih _ As h using 1
      exact h2

/-- **Typing of iterated unpacking.** If `e` has the iterated existential type `ExistsN.ty κs T`
in the context `Γ`, and `body` has the type `R` weakened past the telescope `κs` of new type
variables, in the context `Γ` weakened past that telescope and extended by a term variable of type
`T`, then `ExistsN.unpack κs T R e body` has the type `R` in `Γ`. -/
theorem ExistsN.typing_unpack {Δ : List Kind} {m : Nat} {Γ : Ctx Δ m}
    (κs : List Kind) (T : Ty (κs.reverseAux Δ) .star) (R : Ty Δ .star)
    {e : Tm Δ m} {body : Tm (κs.reverseAux Δ) (m + 1)}
    (he : Typing Γ e (ExistsN.ty κs T))
    (hb : Typing (Fin.cases T (fun i => (Γ i).rename (KRen.wkN κs))) body
      (R.rename (KRen.wkN κs))) :
    Typing Γ (ExistsN.unpack κs T R e body) R := by
  induction κs generalizing Δ m Γ R e with
  | nil =>
    have hctx : (fun i => (Γ i).rename (KRen.wkN [])) = Γ :=
      funext fun i => Ty.rename_id (Γ i)
    have hR : R.rename (KRen.wkN []) = R := Ty.rename_id R
    rw [hctx, hR] at hb
    exact Typing.app (Typing.lam hb) he
  | cons κ κs ih =>
    refine Exists.typing_unpack κ (ExistsN.ty κs T) R he ?_
    refine ih (Γ := Fin.cases (ExistsN.ty κs T) (fun i => (Γ i).rename KVar.succ))
      (R := R.rename KVar.succ) (e := .var 0) (body := body.rename (SystemF.liftRen Fin.succ))
      T (Typing.var 0) ?_
    rw [Ty.rename_rename]
    refine hb.rename (SystemF.liftRen Fin.succ) (fun i => ?_)
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact Ty.rename_rename KVar.succ (KRen.wkN κs) (Γ j)

/-- Pointwise-equal substitutions stay pointwise equal under a telescope of binders. -/
private theorem liftSubN_congr {Δ Ε : List Kind} :
    ∀ (κs : List Kind) {σ τ : Ty.Sub Δ Ε}, (∀ {ν} (x : KVar Δ ν), σ x = τ x) →
      ∀ {ν} (x : KVar (κs.reverseAux Δ) ν), Ty.liftSubN κs σ x = Ty.liftSubN κs τ x
  | [], _, _, h, _, x => h x
  | _ :: κs, σ, τ, h, _, x => by
    refine liftSubN_congr κs (σ := Ty.liftSub σ) (τ := Ty.liftSub τ) (fun y => ?_) x
    cases y with
    | zero => rfl
    | succ y => exact congrArg (Ty.rename KVar.succ) (h y)

/-- The lifted substitutions of a composite compose pointwise under a telescope of
binders. -/
private theorem liftSubN_comp {Δ Ε Ζ : List Kind} :
    ∀ (κs : List Kind) (σ : Ty.Sub Δ Ε) (τ : Ty.Sub Ε Ζ) {ν} (x : KVar (κs.reverseAux Δ) ν),
      (Ty.liftSubN κs σ x).subst (Ty.liftSubN κs τ) =
        Ty.liftSubN κs (fun {_} y => (σ y).subst τ) x
  | [], _, _, _, _ => rfl
  | _ :: κs, σ, τ, _, x => by
    refine (liftSubN_comp κs (Ty.liftSub σ) (Ty.liftSub τ) x).trans ?_
    exact liftSubN_congr κs (fun y => Ty.liftSub_comp σ τ y) x

/-- Substituting after a single instantiation is instantiating after the lifted
substitution. -/
private theorem single_subst_comm {Δ Ε : List Kind} {κ : Kind} (σ : Ty.Sub Δ Ε) (A : Ty Δ κ) :
    ∀ {ν} (y : KVar (κ :: Δ) ν),
      (Ty.single A y).subst σ = (Ty.liftSub σ y).subst (Ty.single (A.subst σ)) := by
  intro ν y
  cases y with
  | zero => rfl
  | succ y => exact (Ty.instantiate_rename_succ (σ y) (A.subst σ)).symm

/-- Iterated packs commute with type substitution in types and values. -/
theorem ExistsN.pack_tySubst {Δ Ε : List Kind} {m : Nat} (σ : Ty.Sub Δ Ε)
    (κs : List Kind) (T : Ty (κs.reverseAux Δ) .star) (As : TyList Δ κs)
    (e : Tm Δ m) :
    (ExistsN.pack κs T As e).tySubst σ =
      ExistsN.pack κs (T.subst (Ty.liftSubN κs σ)) (As.subst σ)
        (e.tySubst σ) := by
  induction κs with
  | nil =>
    cases As
    rfl
  | cons κ κs ih =>
    cases As with
    | cons A As =>
      have key : (T.subst (Ty.liftSubN κs (Ty.single A))).subst (Ty.liftSubN κs σ) =
          (T.subst (Ty.liftSubN κs (Ty.liftSub σ))).subst
            (Ty.liftSubN κs (Ty.single (A.subst σ))) :=
        (Ty.subst_subst _ _ T).trans ((Ty.subst_congr (fun x =>
          (liftSubN_comp κs _ _ x).trans
            ((liftSubN_congr κs (fun y => single_subst_comm σ A y) x).trans
              (liftSubN_comp κs _ _ x).symm)) T).trans (Ty.subst_subst _ _ T).symm)
      simp only [ExistsN.pack, TyList.subst]
      rw [Exists.pack_tySubst, ih, key]
      exact congrArg (fun X => Exists.pack κ X (A.subst σ) _)
        (ExistsN.ty_subst (Ty.liftSub σ) κs T)

/-- Iterated unpacks commute with type substitution in types and terms. -/
theorem ExistsN.unpack_tySubst {Δ Ε : List Kind} {m : Nat} (σ : Ty.Sub Δ Ε)
    (κs : List Kind) (T : Ty (κs.reverseAux Δ) .star) (R : Ty Δ .star)
    (e : Tm Δ m) (body : Tm (κs.reverseAux Δ) (m + 1)) :
    (ExistsN.unpack κs T R e body).tySubst σ =
      ExistsN.unpack κs (T.subst (Ty.liftSubN κs σ)) (R.subst σ)
        (e.tySubst σ) (body.tySubst (Ty.liftSubN κs σ)) := by
  induction κs generalizing Δ Ε m R e σ with
  | nil => rfl
  | cons κ κs ih =>
    have h1 := ih (σ := Ty.liftSub (μ := κ) σ) (T := T) (R := R.rename KVar.succ)
      (e := .var 0) (body := body.rename (SystemF.liftRen Fin.succ))
    have h2 : (R.rename (KVar.succ (μ := κ))).subst (Ty.liftSub σ) =
        (R.subst σ).rename KVar.succ :=
      Ty.subst_lift_rename σ R
    have h3 : (body.rename (SystemF.liftRen Fin.succ)).tySubst (Ty.liftSubN κs (Ty.liftSub σ)) =
        (body.tySubst (Ty.liftSubN κs (Ty.liftSub σ))).rename (SystemF.liftRen Fin.succ) :=
      Tm.tySubst_rename _ _ body
    rw [h2] at h1
    exact congrArg₂ (fun X Y => Exists.unpack κ X (R.subst σ) (e.tySubst σ) Y)
      (ExistsN.ty_subst (Ty.liftSub σ) κs T)
      (h1.trans (congrArg (ExistsN.unpack κs (T.subst (Ty.liftSubN κs (Ty.liftSub σ)))
        ((R.subst σ).rename KVar.succ) (.var 0)) h3))

/-- An iterated pack of a value is a value. -/
private theorem pack_value {Δ : List Kind} {m : Nat} :
    ∀ (κs : List Kind) (T : Ty (κs.reverseAux Δ) .star) (As : TyList Δ κs) {e : Tm Δ m},
      Value e → Value (ExistsN.pack κs T As e)
  | [], _, .nil, _, hv => hv
  | _ :: _, _, .cons _ _, _, _ => Value.tabs _

/-- Renaming the kinded variables of a term by the empty telescope weakening fixes it. -/
private theorem tyRename_wkN_nil {Δ : List Kind} {m : Nat} (t : Tm Δ m) :
    t.tyRename (KRen.wkN (Δ := Δ) []) = t :=
  (Tm.tySubst_congr (fun _ => rfl) t).trans (Tm.tySubst_id t)

/-- Successive renamings of the kinded variables of a term compose. -/
private theorem tyRename_tyRename {Δ Ε Ζ : List Kind} {m : Nat} (ρ : KRen Δ Ε) (ρ' : KRen Ε Ζ)
    (t : Tm Δ m) : (t.tyRename ρ).tyRename ρ' = t.tyRename (fun x => ρ' (ρ x)) := by
  simp only [Tm.tyRename]
  rw [Tm.tySubst_tySubst]
  rfl

/-- Renaming term variables commutes with renaming kinded variables. -/
private theorem tyRename_rename {Δ Ε : List Kind} {m k : Nat} (ρ : KRen Δ Ε)
    (τ : Fin m → Fin k) (t : Tm Δ m) : (t.rename τ).tyRename ρ = (t.tyRename ρ).rename τ :=
  Tm.tySubst_rename _ τ t

/-- The body clause of `unpack_subst`: substituting the body of the inner unpack, which skips the
package variable, is substituting the outer body and then skipping the package variable. -/
private theorem unpack_body_subst {Δ : List Kind} {κ : Kind} {m k : Nat} (κs : List Kind)
    (σ : Fin m → Tm Δ k) (body : Tm (κs.reverseAux (κ :: Δ)) (m + 1)) :
    (body.rename (SystemF.liftRen Fin.succ)).subst
        (Tm.liftSub fun i =>
          ((Tm.liftSub fun i => (σ i).tyRename (KVar.succ (μ := κ))) i).tyRename (KRen.wkN κs)) =
      (body.subst (Tm.liftSub fun i =>
          ((σ i).tyRename (KRen.wkN (κ :: κs)) : Tm (κs.reverseAux (κ :: Δ)) k))).rename
        (SystemF.liftRen Fin.succ) := by
  rw [Tm.subst_rename, Tm.rename_subst]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    simp only [Tm.liftSub, Fin.cases_succ, SystemF.liftRen, tyRename_rename, tyRename_tyRename,
      Tm.rename_rename]
    rfl

/-- Term substitution passes through an iterated unpack: the scrutinee is substituted, and the
body is substituted beneath its payload binder, with the substituted terms weakened past the
telescope of type binders. -/
private theorem unpack_subst {Δ : List Kind} {m k : Nat} :
    ∀ (κs : List Kind) (T : Ty (κs.reverseAux Δ) .star) (R : Ty Δ .star) (e : Tm Δ m)
      (body : Tm (κs.reverseAux Δ) (m + 1)) (σ : Fin m → Tm Δ k),
      (ExistsN.unpack κs T R e body).subst σ =
        ExistsN.unpack κs T R (e.subst σ)
          (body.subst (Tm.liftSub fun i => (σ i).tyRename (KRen.wkN κs)))
  | [], T, R, e, body, σ => by
    simp only [ExistsN.unpack, Tm.subst, tyRename_wkN_nil]
    rfl
  | κ :: κs, T, R, e, body, σ => by
    simp only [ExistsN.unpack, Exists.unpack, Tm.subst]
    rw [unpack_subst κs T (R.rename KVar.succ) (.var 0) (body.rename (SystemF.liftRen Fin.succ))]
    congr 4
    exact unpack_body_subst κs σ body

/-- Instantiating the package variable of an iterated unpack whose body skips that variable
unpacks the instantiating term. -/
private theorem unpack_var_zero_instantiate {Δ : List Kind} {m : Nat} (κs : List Kind)
    (T : Ty (κs.reverseAux Δ) .star) (R : Ty Δ .star) (body : Tm (κs.reverseAux Δ) (m + 1))
    (a : Tm Δ m) :
    (ExistsN.unpack κs T R (.var 0) (body.rename (SystemF.liftRen Fin.succ))).instantiate a =
      ExistsN.unpack κs T R a body := by
  rw [Tm.instantiate, unpack_subst, Tm.subst_rename]
  congr 1
  refine (congrArg (fun σ => Tm.subst σ body) (funext fun i => ?_)).trans (Tm.subst_id body)
  cases i using Fin.cases <;> rfl

/-- One level of the computation rule: after the unary unpack step, substituting the witness and
the inner package into the inner unpack gives the iterated unpack of the inner package. -/
private theorem unpack_tySubst_single_instantiate {Δ : List Kind} {κ : Kind} {m : Nat}
    (κs : List Kind) (T : Ty (κs.reverseAux (κ :: Δ)) .star) (R : Ty Δ .star) (A : Ty Δ κ)
    (body : Tm (κs.reverseAux (κ :: Δ)) (m + 1)) (a : Tm Δ m) :
    ((ExistsN.unpack κs T (R.rename KVar.succ) (.var 0)
        (body.rename (SystemF.liftRen Fin.succ))).tySubst (Ty.single A)).instantiate a =
      ExistsN.unpack κs (T.subst (Ty.liftSubN κs (Ty.single A))) R a
        (body.tySubst (Ty.liftSubN κs (Ty.single A))) := by
  have hR : (R.rename (KVar.succ (μ := κ))).subst (Ty.single A) = R :=
    Ty.instantiate_rename_succ R A
  rw [ExistsN.unpack_tySubst, Tm.tySubst_rename, hR]
  exact unpack_var_zero_instantiate κs _ R _ a

/-- **Computation rule for iterated packages.** Unpacking an iterated package of the witness
types `As` and a value `e` reduces to the body with the witness types substituted for the
telescope `κs` of type variables and `e` for the payload variable. The innermost step is the
`let` redex `(λx : T. body) e`. -/
theorem ExistsN.unpack_pack_steps {Δ : List Kind} {m : Nat} (κs : List Kind)
    (T : Ty (κs.reverseAux Δ) .star) (R : Ty Δ .star) (As : TyList Δ κs) {e : Tm Δ m}
    (body : Tm (κs.reverseAux Δ) (m + 1)) (hv : Value e) :
    Relation.ReflTransGen Step (ExistsN.unpack κs T R (ExistsN.pack κs T As e) body)
      ((ExistsN.instTm κs As body).instantiate e) := by
  induction κs with
  | nil =>
    cases As
    exact .single (Step.beta hv)
  | cons κ κs ih =>
    cases As with
    | cons A As =>
      have h1 := Exists.unpack_pack_steps κ (ExistsN.ty (Δ := κ :: Δ) κs T) R A
        (ExistsN.unpack (Δ := κ :: Δ) κs T (R.rename KVar.succ) (.var 0)
          (Tm.rename (SystemF.liftRen Fin.succ) (body : Tm (κs.reverseAux (κ :: Δ)) (m + 1))))
        (pack_value κs (T.subst (Ty.liftSubN κs (Ty.single A))) As hv)
      have heq := unpack_tySubst_single_instantiate κs T R A body
        (ExistsN.pack κs (T.subst (Ty.liftSubN κs (Ty.single A))) As e)
      exact (Eq.mp (congrArg (Relation.ReflTransGen Step _) heq) h1).trans
        (ih (T := T.subst (Ty.liftSubN κs (Ty.single A))) (As := As)
          (body := (body : Tm (κs.reverseAux (κ :: Δ)) (m + 1)).tySubst
            (Ty.liftSubN κs (Ty.single A))))

end Cslib.Languages.LambdaCalculus.FOmega
