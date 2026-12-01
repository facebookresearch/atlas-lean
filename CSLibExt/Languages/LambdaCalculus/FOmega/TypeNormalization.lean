/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.FOmega.Confluence
public import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.FullBeta
import Cslib.Foundations.Relation.Termination

/-! # Strong normalization of pure Fω type operators

Type-level beta reduction of intrinsically kinded Fω type operators is strongly normalizing, and
every well-kinded type operator, in any kind context, reduces to exactly one beta normal form.
Given a beta normal form `n` reached from a type operator `a`, a type operator `b` is convertible
with `a` exactly when `b` reduces to `n`. The intrinsic kinding matters: on raw operator syntax
the self-application `D D`, with `D = λX. X X`, contracts only to itself and has no normal form,
and it is excluded here because it has no kind.

The proof translates λω constructors into the simply typed lambda calculus, an approach in the
spirit of Barendregt's treatment of the λ-cube: kinds become simple types over one base type,
type operators become simply typed terms, and every type-level step becomes a full beta step of
the image. Strong normalization is then pulled back from strong normalization of the simply typed
calculus. Uniqueness of normal forms uses the
existing confluence of parallel type reduction.

## Representation

The kind `*` becomes `o ⇒ o` over the base type `o`, so that every translated kind has a closed
inhabitant. The type arrow becomes the first projection at the translated `*`, in place of a
constant, and a universal type `∀ X : κ. B` becomes the redex `(λ X. B) d` with `d` a closed
inhabitant of the translated `κ`, in place of a substitution of a constant.

## References

* H. P. Barendregt, *Lambda calculi with types*, in *Handbook of Logic in Computer Science*,
  Vol. 2, Oxford University Press (1992), Section 5.3.
* J.-Y. Girard, Y. Lafont and P. Taylor, *Proofs and Types*, Cambridge University Press (1989),
  Chapter 6.
* M. Takahashi, *Parallel reductions in λ-calculus*, *Information and Computation* 118(1),
  pp. 120-127 (1995).
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.FOmega

/-- **Kinds as simple types.** The kind `*` becomes `o ⇒ o` over the single base type `o`, and an
arrow kind becomes the arrow of the translated kinds. -/
def Kind.toStlc : Kind → Stlc.Ty Unit
  | .star => .arr (.base ()) (.base ())
  | .arrow κ μ => .arr κ.toStlc μ.toStlc

/-- **Translated type variables.** A type variable keeps its position and its kind becomes the
translated simple type. -/
def KVar.toStlc : {Δ : List Kind} → {κ : Kind} → KVar Δ κ →
    Stlc.Var (Δ.map Kind.toStlc) κ.toStlc
  | _, _, .zero => .zero
  | _, _, .succ x => .succ x.toStlc

/-- **Closed inhabitants of translated kinds.** At `*` the identity on the base type; at an arrow
kind the constant function returning the inhabitant of the result kind. -/
def Kind.inhabitant : (κ : Kind) → {Γ : List (Stlc.Ty Unit)} → Stlc.Tm Γ κ.toStlc
  | .star, _ => .lam (.var .zero)
  | .arrow _ μ, _ => .lam μ.inhabitant

/-- **The image of the type arrow.** The first projection at the translated kind `*`, used in
place of an arrow constant in the translation. -/
def Ty.arrConst {Γ : List (Stlc.Ty Unit)} :
    Stlc.Tm Γ (.arr (Kind.toStlc .star) (.arr (Kind.toStlc .star) (Kind.toStlc .star))) :=
  .lam (.lam (.var (.succ .zero)))

/-- **Type operators as simply typed terms.** Variables, operator abstraction and operator
application translate to themselves; an arrow type applies the image of the arrow to both sides;
a universal type `∀ X : κ. B` becomes the redex `(λ X. B) d` with `d` the closed inhabitant of the
translated `κ`. -/
def Ty.toStlc : {Δ : List Kind} → {κ : Kind} → Ty Δ κ → Stlc.Tm (Δ.map Kind.toStlc) κ.toStlc
  | _, _, .var x => .var x.toStlc
  | _, _, .lam b => .lam b.toStlc
  | _, _, .app f a => .app f.toStlc a.toStlc
  | _, _, .arr a b => .app (.app Ty.arrConst a.toStlc) b.toStlc
  | _, _, .all (κ := κ) b => .app (.lam b.toStlc) κ.inhabitant

/-- **Translated kind renamings.** The variable renaming of translated contexts induced by a
kind renaming. -/
def KRen.toStlc {Ε : List Kind} : {Δ : List Kind} → KRen Δ Ε → {A : Stlc.Ty Unit} →
    Stlc.Var (Δ.map Kind.toStlc) A → Stlc.Var (Ε.map Kind.toStlc) A
  | [], _, _, x => nomatch x
  | _ :: _, ρ, _, .zero => (ρ .zero).toStlc
  | _ :: _, ρ, _, .succ y => KRen.toStlc (fun z => ρ (.succ z)) y

/-- **Translated kind substitutions.** The term substitution of translated contexts induced by a
substitution of type operators. -/
def Ty.Sub.toStlc {Ε : List Kind} : {Δ : List Kind} → Ty.Sub Δ Ε → {A : Stlc.Ty Unit} →
    Stlc.Var (Δ.map Kind.toStlc) A → Stlc.Tm (Ε.map Kind.toStlc) A
  | [], _, _, x => nomatch x
  | _ :: _, σ, _, .zero => (σ .zero).toStlc
  | _ :: _, σ, _, .succ y => Ty.Sub.toStlc (fun z => σ (.succ z)) y

private theorem KRen.toStlc_toStlc {Δ Ε : List Kind} {κ : Kind} (ρ : KRen Δ Ε)
    (x : KVar Δ κ) : KRen.toStlc ρ x.toStlc = (ρ x).toStlc := by
  induction x with
  | zero => rfl
  | succ x ih => exact ih _

private theorem Ty.Sub.toStlc_toStlc {Δ Ε : List Kind} {κ : Kind} (σ : Ty.Sub Δ Ε)
    (x : KVar Δ κ) : Ty.Sub.toStlc σ x.toStlc = (σ x).toStlc := by
  induction x with
  | zero => rfl
  | succ x ih => exact ih _

private theorem KRen.toStlc_succ {Δ Ε : List Kind} {μ : Kind} (ρ : KRen Δ Ε)
    {A : Stlc.Ty Unit} (y : Stlc.Var (Δ.map Kind.toStlc) A) :
    KRen.toStlc (Ε := μ :: Ε) (fun z => KVar.succ (ρ z)) y = Stlc.Var.succ (KRen.toStlc ρ y) := by
  induction Δ with
  | nil => exact nomatch y
  | cons ν Δ ih =>
    cases y with
    | zero => rfl
    | succ y => exact ih _ y

private theorem KRen.toStlc_id {Δ : List Kind} {A : Stlc.Ty Unit}
    (y : Stlc.Var (Δ.map Kind.toStlc) A) : KRen.toStlc (fun z => z) y = y := by
  induction Δ with
  | nil => exact nomatch y
  | cons ν Δ ih =>
    cases y with
    | zero => rfl
    | succ y =>
      change KRen.toStlc (fun z => KVar.succ z) y = _
      rw [KRen.toStlc_succ (fun z => z) y, ih]

private theorem KRen.toStlc_lift {Δ Ε : List Kind} {μ : Kind} (ρ : KRen Δ Ε)
    {A : Stlc.Ty Unit} (y : Stlc.Var ((μ :: Δ).map Kind.toStlc) A) :
    KRen.toStlc (KRen.lift ρ) y = Stlc.Var.lift (KRen.toStlc ρ) y := by
  cases y with
  | zero => rfl
  | succ y => exact KRen.toStlc_succ ρ y

private theorem Ty.arrConst_rename {Γ Γ' : List (Stlc.Ty Unit)} (ρ : Stlc.Ren Γ Γ') :
    Stlc.Tm.rename ρ Ty.arrConst = Ty.arrConst := rfl

private theorem Kind.inhabitant_rename (κ : Kind) {Γ Γ' : List (Stlc.Ty Unit)}
    (ρ : Stlc.Ren Γ Γ') : Stlc.Tm.rename ρ (Kind.inhabitant κ) = Kind.inhabitant κ := by
  induction κ generalizing Γ Γ' with
  | star => rfl
  | arrow κ μ _ ihμ => exact congrArg Stlc.Tm.lam (ihμ (Stlc.Var.lift ρ))

private theorem Ty.arrConst_subst {Γ Γ' : List (Stlc.Ty Unit)} (σ : Stlc.Sub Γ Γ') :
    Stlc.Tm.subst σ Ty.arrConst = Ty.arrConst := rfl

private theorem Kind.inhabitant_subst (κ : Kind) {Γ Γ' : List (Stlc.Ty Unit)}
    (σ : Stlc.Sub Γ Γ') : Stlc.Tm.subst σ (Kind.inhabitant κ) = Kind.inhabitant κ := by
  induction κ generalizing Γ Γ' with
  | star => rfl
  | arrow κ μ _ ihμ => exact congrArg Stlc.Tm.lam (ihμ (Stlc.Sub.lift σ))

namespace Ty

/-- **Translation commutes with renaming.** -/
theorem toStlc_rename {Δ Ε : List Kind} {κ : Kind} (ρ : KRen Δ Ε) (t : Ty Δ κ) :
    (t.rename ρ).toStlc = Stlc.Tm.rename (KRen.toStlc ρ) t.toStlc := by
  induction t generalizing Ε with
  | var x => exact congrArg Stlc.Tm.var (KRen.toStlc_toStlc ρ x).symm
  | lam b ih =>
    change Stlc.Tm.lam (b.rename (KRen.lift ρ)).toStlc =
      Stlc.Tm.lam (Stlc.Tm.rename (Stlc.Var.lift (KRen.toStlc ρ)) b.toStlc)
    rw [ih, Stlc.Tm.rename_congr (fun y => KRen.toStlc_lift ρ y)]
  | app f a ihf iha =>
    change Stlc.Tm.app (f.rename ρ).toStlc (a.rename ρ).toStlc =
      Stlc.Tm.app (Stlc.Tm.rename (KRen.toStlc ρ) f.toStlc)
        (Stlc.Tm.rename (KRen.toStlc ρ) a.toStlc)
    rw [ihf, iha]
    rfl
  | arr a b iha ihb =>
    change Stlc.Tm.app (Stlc.Tm.app Ty.arrConst (a.rename ρ).toStlc) (b.rename ρ).toStlc =
      Stlc.Tm.app (Stlc.Tm.app (Stlc.Tm.rename (KRen.toStlc ρ) Ty.arrConst)
        (Stlc.Tm.rename (KRen.toStlc ρ) a.toStlc)) (Stlc.Tm.rename (KRen.toStlc ρ) b.toStlc)
    rw [iha, ihb, Ty.arrConst_rename]
  | all b ih =>
    change Stlc.Tm.app (Stlc.Tm.lam (b.rename (KRen.lift ρ)).toStlc) (Kind.inhabitant _) =
      Stlc.Tm.app (Stlc.Tm.lam (Stlc.Tm.rename (Stlc.Var.lift (KRen.toStlc ρ)) b.toStlc))
        (Stlc.Tm.rename (KRen.toStlc ρ) (Kind.inhabitant _))
    rw [ih, Kind.inhabitant_rename, Stlc.Tm.rename_congr (fun y => KRen.toStlc_lift ρ y)]

private theorem Sub.toStlc_rename_succ {Δ Ε : List Kind} {μ : Kind} (σ : Ty.Sub Δ Ε)
    {A : Stlc.Ty Unit} (y : Stlc.Var (Δ.map Kind.toStlc) A) :
    Ty.Sub.toStlc (Ε := μ :: Ε) (fun z => Ty.rename KVar.succ (σ z)) y =
      Stlc.Tm.weaken (Ty.Sub.toStlc σ y) := by
  induction Δ with
  | nil => exact nomatch y
  | cons ν Δ ih =>
    cases y with
    | zero =>
      change (Ty.rename KVar.succ (σ .zero)).toStlc = _
      rw [toStlc_rename]
      unfold Stlc.Tm.weaken
      exact Stlc.Tm.rename_congr (fun z => by
        change KRen.toStlc (fun w => KVar.succ w) z = _
        rw [KRen.toStlc_succ (fun w => w) z, KRen.toStlc_id]) _
    | succ y => exact ih _ y

private theorem Sub.toStlc_lift {Δ Ε : List Kind} {μ : Kind} (σ : Ty.Sub Δ Ε)
    {A : Stlc.Ty Unit} (y : Stlc.Var ((μ :: Δ).map Kind.toStlc) A) :
    Ty.Sub.toStlc (Ty.liftSub σ) y = Stlc.Sub.lift (Ty.Sub.toStlc σ) y := by
  cases y with
  | zero => rfl
  | succ y => exact Sub.toStlc_rename_succ σ y

private theorem Sub.toStlc_var {Δ Ε : List Kind} (ρ : KRen Δ Ε) {A : Stlc.Ty Unit}
    (y : Stlc.Var (Δ.map Kind.toStlc) A) :
    Ty.Sub.toStlc (fun z => Ty.var (ρ z)) y = Stlc.Tm.var (KRen.toStlc ρ y) := by
  induction Δ with
  | nil => exact nomatch y
  | cons ν Δ ih =>
    cases y with
    | zero => rfl
    | succ y => exact ih _ y

private theorem Sub.toStlc_single {Δ : List Kind} {μ : Kind} (a : Ty Δ μ) {A : Stlc.Ty Unit}
    (y : Stlc.Var ((μ :: Δ).map Kind.toStlc) A) :
    Ty.Sub.toStlc (Ty.single a) y = Stlc.Sub.single a.toStlc y := by
  cases y with
  | zero => rfl
  | succ y =>
    change Ty.Sub.toStlc (fun z => Ty.var z) y = _
    rw [Sub.toStlc_var (fun z => z) y, KRen.toStlc_id]
    rfl

/-- **Translation commutes with substitution.** -/
theorem toStlc_subst {Δ Ε : List Kind} {κ : Kind} (σ : Ty.Sub Δ Ε) (t : Ty Δ κ) :
    (t.subst σ).toStlc = Stlc.Tm.subst (Ty.Sub.toStlc σ) t.toStlc := by
  induction t generalizing Ε with
  | var x => exact (Ty.Sub.toStlc_toStlc σ x).symm
  | lam b ih =>
    change Stlc.Tm.lam (b.subst (Ty.liftSub σ)).toStlc =
      Stlc.Tm.lam (Stlc.Tm.subst (Stlc.Sub.lift (Ty.Sub.toStlc σ)) b.toStlc)
    rw [ih, Stlc.Tm.subst_congr (fun y => Sub.toStlc_lift σ y)]
  | app f a ihf iha =>
    change Stlc.Tm.app (f.subst σ).toStlc (a.subst σ).toStlc =
      Stlc.Tm.app (Stlc.Tm.subst (Ty.Sub.toStlc σ) f.toStlc)
        (Stlc.Tm.subst (Ty.Sub.toStlc σ) a.toStlc)
    rw [ihf, iha]
    rfl
  | arr a b iha ihb =>
    change Stlc.Tm.app (Stlc.Tm.app Ty.arrConst (a.subst σ).toStlc) (b.subst σ).toStlc =
      Stlc.Tm.app (Stlc.Tm.app (Stlc.Tm.subst (Ty.Sub.toStlc σ) Ty.arrConst)
        (Stlc.Tm.subst (Ty.Sub.toStlc σ) a.toStlc)) (Stlc.Tm.subst (Ty.Sub.toStlc σ) b.toStlc)
    rw [iha, ihb, Ty.arrConst_subst]
  | all b ih =>
    change Stlc.Tm.app (Stlc.Tm.lam (b.subst (Ty.liftSub σ)).toStlc) (Kind.inhabitant _) =
      Stlc.Tm.app (Stlc.Tm.lam (Stlc.Tm.subst (Stlc.Sub.lift (Ty.Sub.toStlc σ)) b.toStlc))
        (Stlc.Tm.subst (Ty.Sub.toStlc σ) (Kind.inhabitant _))
    rw [ih, Kind.inhabitant_subst, Stlc.Tm.subst_congr (fun y => Sub.toStlc_lift σ y)]

/-- **Translation commutes with instantiation.** -/
theorem toStlc_instantiate {Δ : List Kind} {κ μ : Kind} (b : Ty (μ :: Δ) κ) (a : Ty Δ μ) :
    (b.instantiate a).toStlc = Stlc.Tm.instantiate b.toStlc a.toStlc := by
  unfold Ty.instantiate Stlc.Tm.instantiate
  rw [toStlc_subst]
  exact Stlc.Tm.subst_congr (fun y => Sub.toStlc_single a y) _

/-- **One type-level beta step.** Contract one type-beta redex anywhere in a type operator: under
an operator abstraction, on either side of an operator application or an arrow, or under a
universal binder. -/
inductive Step : {Δ : List Kind} → {κ : Kind} → Ty Δ κ → Ty Δ κ → Prop where
  | beta {Δ : List Kind} {κ μ : Kind} (b : Ty (κ :: Δ) μ) (a : Ty Δ κ) :
      Step (.app (.lam b) a) (b.instantiate a)
  | lam {Δ : List Kind} {κ μ : Kind} {b b' : Ty (κ :: Δ) μ} (h : Step b b') :
      Step (.lam b) (.lam b')
  | appL {Δ : List Kind} {κ μ : Kind} {f f' : Ty Δ (.arrow κ μ)} (h : Step f f')
      (a : Ty Δ κ) : Step (.app f a) (.app f' a)
  | appR {Δ : List Kind} {κ μ : Kind} (f : Ty Δ (.arrow κ μ)) {a a' : Ty Δ κ}
      (h : Step a a') : Step (.app f a) (.app f a')
  | arrL {Δ : List Kind} {a a' : Ty Δ .star} (h : Step a a') (b : Ty Δ .star) :
      Step (.arr a b) (.arr a' b)
  | arrR {Δ : List Kind} (a : Ty Δ .star) {b b' : Ty Δ .star} (h : Step b b') :
      Step (.arr a b) (.arr a b')
  | all {Δ : List Kind} {κ : Kind} {b b' : Ty (κ :: Δ) .star} (h : Step b b') :
      Step (.all b) (.all b')

/-- **Finitely many type-level beta steps**, including none. -/
abbrev Steps {Δ : List Kind} {κ : Kind} (a b : Ty Δ κ) : Prop :=
  Relation.ReflTransGen Step a b

/-- **A type-level step is a full beta step of the translation.** -/
theorem Step.toStlc {Δ : List Kind} {κ : Kind} {a b : Ty Δ κ} (h : Step a b) :
    Stlc.FullBeta a.toStlc b.toStlc := by
  induction h with
  | beta b a =>
    change Stlc.FullBeta (Stlc.Tm.app (Stlc.Tm.lam b.toStlc) a.toStlc) (b.instantiate a).toStlc
    rw [toStlc_instantiate]
    exact Stlc.FullBeta.beta _ _
  | lam _ ih => exact Stlc.FullBeta.lam ih
  | appL _ _ ih => exact Stlc.FullBeta.appFun ih _
  | appR _ _ ih => exact Stlc.FullBeta.appArg _ ih
  | arrL _ _ ih => exact Stlc.FullBeta.appFun (Stlc.FullBeta.appArg _ ih) _
  | arrR _ _ ih => exact Stlc.FullBeta.appArg _ ih
  | all _ ih => exact Stlc.FullBeta.appFun (Stlc.FullBeta.lam ih) _

/-- **Strong normalization of type-level beta.** Every well-kinded Fω type operator, at every kind
and in every kind context, is strongly normalizing under single-redex type-level beta
reduction. -/
theorem stronglyNormalizing {Δ : List Kind} {κ : Kind} (a : Ty Δ κ) :
    Relation.SN (Step (Δ := Δ) (κ := κ)) a := by
  exact (Relation.SN.onFun_of_image (f := Ty.toStlc)
    a.toStlc.fullBeta_stronglyNormalizing).of_le (fun _ _ h => h.toStlc)

/-- **A type-level step is a parallel step.** -/
theorem Step.par {Δ : List Kind} {κ : Kind} {a b : Ty Δ κ} (h : Step a b) : Par a b := by
  induction h with
  | beta b a => exact .beta (Par.refl b) (Par.refl a)
  | lam _ ih => exact .lam ih
  | appL _ a ih => exact .app ih (Par.refl a)
  | appR f _ ih => exact .app (Par.refl f) ih
  | arrL _ b ih => exact .arr ih (Par.refl b)
  | arrR a _ ih => exact .arr (Par.refl a) ih
  | all _ ih => exact .all ih

private theorem Steps.lam {Δ : List Kind} {κ μ : Kind} {b b' : Ty (κ :: Δ) μ}
    (h : Steps b b') : Steps (.lam b) (.lam b') := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail (Step.lam s)

private theorem Steps.all {Δ : List Kind} {κ : Kind} {b b' : Ty (κ :: Δ) .star}
    (h : Steps b b') : Steps (.all b) (.all b') := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail (Step.all s)

private theorem Steps.app {Δ : List Kind} {κ μ : Kind} {f f' : Ty Δ (.arrow κ μ)}
    {a a' : Ty Δ κ} (hf : Steps f f') (ha : Steps a a') : Steps (.app f a) (.app f' a') := by
  have h1 : Steps (.app f a) (.app f' a) := by
    induction hf with
    | refl => exact .refl
    | tail _ s ih => exact ih.tail (Step.appL s a)
  have h2 : Steps (.app f' a) (.app f' a') := by
    induction ha with
    | refl => exact .refl
    | tail _ s ih => exact ih.tail (Step.appR f' s)
  exact h1.trans h2

private theorem Steps.arr {Δ : List Kind} {a a' b b' : Ty Δ .star} (ha : Steps a a')
    (hb : Steps b b') : Steps (.arr a b) (.arr a' b') := by
  have h1 : Steps (.arr a b) (.arr a' b) := by
    induction ha with
    | refl => exact .refl
    | tail _ s ih => exact ih.tail (Step.arrL s b)
  have h2 : Steps (.arr a' b) (.arr a' b') := by
    induction hb with
    | refl => exact .refl
    | tail _ s ih => exact ih.tail (Step.arrR a' s)
  exact h1.trans h2

/-- **A parallel step is finitely many type-level steps.** -/
theorem Par.steps {Δ : List Kind} {κ : Kind} {a b : Ty Δ κ} (h : Par a b) : Steps a b := by
  induction h with
  | var x => exact .refl
  | lam _ ih => exact Steps.lam ih
  | app _ _ ihf iha => exact Steps.app ihf iha
  | arr _ _ iha ihb => exact Steps.arr iha ihb
  | all _ ih => exact Steps.all ih
  | beta _ _ ihb iha => exact (Steps.app (Steps.lam ihb) iha).tail (Step.beta _ _)

/-- **Parallel and single-redex type-level beta reduction have the same closure.** Parallel
β-reduction and single-redex type-level β-reduction have the same reflexive-transitive closure:
`a` reduces to `b` in finitely many parallel steps exactly when it does so in finitely many
single-redex steps. The one-step relations differ; a variable steps to itself in parallel but
takes no single-redex step. -/
theorem red_iff_steps {Δ : List Kind} {κ : Kind} {a b : Ty Δ κ} : Red a b ↔ Steps a b := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ p ih => exact ih.trans p.steps
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ s ih => exact ih.tail s.par

/-- **Unique normal forms.** Every well-kinded Fω type operator, in any kind context, reduces to
exactly one β-normal form. -/
theorem existsUnique_normalForm {Δ : List Kind} {κ : Kind} (a : Ty Δ κ) :
    ∃! n, Steps a n ∧ Relation.Normal (Step (Δ := Δ) (κ := κ)) n := by
  obtain ⟨n, hn, hnorm⟩ := (stronglyNormalizing a).normalizable
  refine ⟨n, ⟨hn, hnorm⟩, ?_⟩
  rintro m ⟨hm, hmnorm⟩
  obtain ⟨d, hnd, hmd⟩ := par_confluent (red_iff_steps.mpr hn) (red_iff_steps.mpr hm)
  have e1 := hnorm.reflTransGen_eq (red_iff_steps.mp hnd)
  have e2 := hmnorm.reflTransGen_eq (red_iff_steps.mp hmd)
  rw [e2, e1]

/-- **Conversion via a given β-normal form.** If `a` reduces to the normal form `n`, then `a`
and `b` are convertible exactly when `b` reduces to `n`. -/
theorem conv_iff_normalForm {Δ : List Kind} {κ : Kind} {a b n : Ty Δ κ} (ha : Steps a n)
    (hn : Relation.Normal (Step (Δ := Δ) (κ := κ)) n) : Conv a b ↔ Steps b n := by
  constructor
  · intro h
    obtain ⟨c, hac, hbc⟩ := conv_iff_join.mp h
    obtain ⟨d, hnd, hcd⟩ := par_confluent (red_iff_steps.mpr ha) hac
    have e : n = d := hn.reflTransGen_eq (red_iff_steps.mp hnd)
    subst e
    exact (red_iff_steps.mp hbc).trans (red_iff_steps.mp hcd)
  · intro hb
    exact conv_iff_join.mpr ⟨n, red_iff_steps.mpr ha, red_iff_steps.mpr hb⟩

end Ty

end Cslib.Languages.LambdaCalculus.FOmega
