/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.SystemT.Reduction
public import Cslib.Foundations.Relation.Termination

/-!
# Strong normalization of System T

Every term of System T is strongly normalizing under full reduction, by Tait's reducibility
method. Reducibility is defined by recursion on types, for terms in a fixed context: a term of
type `nat` is reducible if it is strongly normalizing, and a term of type `A ⇒ B` is reducible if
its application to every reducible term of type `A` is reducible. A neutral term (a variable, an
application or a recursor term) is reducible as soon as all its one-step reducts are. Every type
has a canonical term, `zero` at `nat` and the abstraction of the canonical term of `B` at
`A ⇒ B`, and it is reducible; it plays the part of the fresh variable in the usual argument, so
the context never changes.

The recursor case uses well-founded induction on one-step reduction together with the removal of
a leading successor, which is well founded on strongly normalizing terms. This replaces the
measure of the source, which adds the length of the longest reduction sequence and the size of
the normal form, so neither Kőnig's lemma nor the uniqueness of normal forms is needed. The
fundamental lemma says that a term with reducible terms substituted for its variables is
reducible, and strong normalization follows at the identity substitution.

The calculus has natural numbers and the recursor as a term former, and no booleans or pairs, so
the neutral terms are the variables, the applications and the recursor terms.

## Main definitions

* `Tm.Neutral`: variables, applications and recursor terms.
* `Reducible`: Tait reducibility at a fixed context.
* `canon`: the canonical term of a type.

## Main statements

* `Reducible.sn`, `Reducible.step`, `reducible_of_neutral`: the reducibility properties
  (CR 1)-(CR 3); `reducible_var` and `reducible_canon`.
* `reducible_lam`: abstraction.
* `reducible_natRec`: the recursor lemma.
* `reducible_subst`: the fundamental lemma.
* `Tm.sn`: strong normalization.

## References

* J.-Y. Girard, Y. Lafont, P. Taylor, *Proofs and Types*, Cambridge University Press, 1989:
  Chapter 6 (reducibility, (CR 1)-(CR 3), §6.3.2) and Chapter 7, §7.2 (the normalization
  theorem for T, items 2 and 4).
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.SystemT

open scoped CslibStlc
open Tm

/-- **Neutral terms of System T.** A term is neutral when it is a variable, an application or a
recursor term $\mathsf{R}\,u\,v\,t$, that is, when it is not an abstraction, $\mathsf{zero}$ or a
successor $\mathsf{succ}\,t$. -/
def Tm.Neutral {Γ : List Ty} {A : Ty} : Tm Γ A → Prop
  | .var _ => True
  | .app _ _ => True
  | .natRec _ _ _ => True
  | .lam _ => False
  | .zero => False
  | .succ _ => False

/-- **Strong normalization of the function of an application.** If an application $f\,a$ is
strongly normalizing under full reduction, then so is $f$. -/
theorem sn_of_sn_app {Γ : List Ty} {A B : Ty} {f : Tm Γ (A ⇒ B)} {a : Tm Γ A}
    (h : Relation.SN Step (.app f a)) : Relation.SN Step f := by
  exact (Relation.SN.onFun_of_image (f := fun g => Tm.app g a) h).of_le
    fun _ _ hs => Step.appFun hs

/-- **Strong normalization of a successor.** A successor $\mathsf{succ}\,s$ is strongly
normalizing under full reduction if and only if $s$ is. -/
theorem sn_succ_iff {Γ : List Ty} {s : Tm Γ .nat} :
    Relation.SN Step (.succ s) ↔ Relation.SN Step s := by
  constructor
  · intro h
    exact (Relation.SN.onFun_of_image (f := Tm.succ) h).of_le fun _ _ hs => Step.succ hs
  · intro h
    induction h with
    | intro s _ ih =>
      refine Relation.SN.intro fun y hy => ?_
      cases hy with
      | succ hs => exact ih _ hs

/-- **Strong normalization of an abstraction body.** If the instantiation $b[u]$ of an
abstraction body $b$ with a term $u$ is strongly normalizing under full reduction, then so is
$b$. -/
theorem sn_of_sn_instantiate {Γ : List Ty} {A B : Ty} {b : Tm (A :: Γ) B} {u : Tm Γ A}
    (h : Relation.SN Step (b.instantiate u)) : Relation.SN Step b := by
  exact (Relation.SN.onFun_of_image (f := fun c => c.instantiate u) h).of_le
    fun _ _ hs => Step.subst (Sub.single u) hs

/-- **Reducible terms of System T.** Reducibility is defined by recursion on types, for terms in
a fixed context $\Gamma$: a term of type $\mathsf{nat}$ is reducible if it is strongly normalizing
under full reduction, and a term $f$ of type $A \Rightarrow B$ is reducible if for every
reducible term $u$ of type $A$ in $\Gamma$ the application $f\,u$ is reducible. -/
def Reducible : (A : Ty) → {Γ : List Ty} → Tm Γ A → Prop
  | .base _, _, t => Relation.SN Step t
  | .arr A B, Γ, f => ∀ u : Tm Γ A, Reducible A u → Reducible B (.app f u)

/-- **The canonical term of a type.** In every context, the canonical term of type
$\mathsf{nat}$ is $\mathsf{zero}$, and the canonical term of type $A \Rightarrow B$ is the
abstraction $\lambda.\,c_B$ of the canonical term $c_B$ of type $B$, which ignores its
argument. -/
def canon : (A : Ty) → {Γ : List Ty} → Tm Γ A
  | .base (), _ => .zero
  | .arr _ B, _ => .lam (canon B)

/-- Substitution fixes canonical terms. -/
private theorem canon_subst : ∀ (A : Ty) {Γ Δ : List Ty} (σ : Sub Γ Δ),
    (canon A).subst σ = canon A
  | .base (), _, _, _ => rfl
  | .arr _ B, _, _, σ => by
    change Tm.lam ((canon B).subst (Sub.lift σ)) = Tm.lam (canon B)
    rw [canon_subst B]

/-- The reducibility properties at one type: (CR 1)-(CR 3) and reducibility of the canonical
term of the type. -/
private structure CR (A : Ty) : Prop where
  sn : ∀ {Γ : List Ty} {t : Tm Γ A}, Reducible A t → Relation.SN Step t
  step : ∀ {Γ : List Ty} {t t' : Tm Γ A}, Reducible A t → Step t t' → Reducible A t'
  neutral : ∀ {Γ : List Ty} {t : Tm Γ A}, t.Neutral → (∀ t', Step t t' → Reducible A t') →
    Reducible A t
  canon : ∀ {Γ : List Ty}, Reducible A (canon A : Tm Γ A)

/-- Abstraction, from the reducibility properties at the argument type and the result type: by
induction on strong normalization of the body, then of the argument. -/
private theorem lam_reducible {A B : Ty} (hA : CR A) (hB : CR B) {Γ : List Ty}
    (body : Tm (A :: Γ) B) (h : ∀ u, Reducible A u → Reducible B (body.instantiate u)) :
    Reducible (A ⇒ B) (.lam body) := by
  intro u hu
  have hb : Relation.SN Step body := sn_of_sn_instantiate (hB.sn (h u hu))
  induction hb generalizing u with
  | intro b _ ihb =>
    induction hA.sn hu with
    | intro u _ ihu =>
      refine hB.neutral trivial fun s hs => ?_
      cases hs with
      | beta => exact h u hu
      | appFun hf =>
        cases hf with
        | lam hb' =>
          exact ihb _ hb' (fun v hv => hB.step (h v hv) (Step.subst (Sub.single v) hb')) u hu
      | appArg hu' => exact ihu _ hu' (hA.step hu hu')

/-- The reducibility properties hold at every type, by recursion on the type; nonemptiness at an
arrow type is abstraction applied to the canonical term of the result type. -/
private theorem cr : ∀ A : Ty, CR A
  | .base () =>
    { sn := id
      step := fun h hs => Relation.SN.of_rel h hs
      neutral := fun _ h => Relation.SN.intro h
      canon := Relation.SN.intro fun _ h => by cases h }
  | .arr A B => by
    have hA := cr A
    have hB := cr B
    exact
      { sn := fun hf => sn_of_sn_app (hB.sn (hf (canon A) hA.canon))
        step := fun hf hs u hu => hB.step (hf u hu) (Step.appFun hs)
        neutral := by
          intro Γ f hn h u hu
          induction hA.sn hu with
          | intro u _ ihu =>
            refine hB.neutral trivial fun s hs => ?_
            cases hs with
            | beta => exact hn.elim
            | appFun hf => exact h _ hf u hu
            | appArg hu' => exact ihu _ hu' (hA.step hu hu')
        canon := lam_reducible hA hB _ fun u _ => by
          change Reducible B ((canon B).subst (Sub.single u))
          rw [canon_subst]
          exact hB.canon }

/-- **(CR 1) Reducible terms are strongly normalizing.** For every type $A$, every reducible term
of type $A$ is strongly normalizing under full reduction. -/
theorem Reducible.sn {A : Ty} {Γ : List Ty} {t : Tm Γ A} (h : Reducible A t) :
    Relation.SN Step t := (cr A).sn h

/-- **(CR 2) Reducibility is preserved by reduction.** For every type $A$, if $t$ is a reducible
term of type $A$ and $t \to t'$, then $t'$ is reducible. -/
theorem Reducible.step {A : Ty} {Γ : List Ty} {t t' : Tm Γ A} (h : Reducible A t)
    (hs : Step t t') : Reducible A t' := (cr A).step h hs

/-- **(CR 3) Neutral terms with reducible reducts are reducible.** For every type $A$, if $t$ is a
neutral term of type $A$ and every term $t'$ with $t \to t'$ is reducible, then $t$ is
reducible. -/
theorem reducible_of_neutral {A : Ty} {Γ : List Ty} {t : Tm Γ A} (hn : t.Neutral)
    (h : ∀ t', Step t t' → Reducible A t') : Reducible A t := (cr A).neutral hn h

/-- **Variables are reducible.** Every variable, of any type and in any context, is a reducible
term. -/
theorem reducible_var {A : Ty} {Γ : List Ty} (x : Var Γ A) : Reducible A (.var x) := by
  exact reducible_of_neutral trivial fun _ hs => by cases hs

/-- **Canonical terms are reducible.** For every type $A$, the canonical term of type $A$ is
reducible in every context. -/
theorem reducible_canon (A : Ty) {Γ : List Ty} : Reducible A (canon A : Tm Γ A) := (cr A).canon

/-- **Abstraction.** Let $b$ be a term of type $B$ in the context $\Gamma$ extended by a newest
variable of type $A$. If the instantiation $b[u]$ is reducible for every reducible term $u$ of
type $A$ in $\Gamma$, then the abstraction $\lambda b$ is reducible
(Girard-Lafont-Taylor §6.3.2). -/
theorem reducible_lam {A B : Ty} {Γ : List Ty} (body : Tm (A :: Γ) B)
    (h : ∀ u, Reducible A u → Reducible B (body.instantiate u)) :
    Reducible (A ⇒ B) (.lam body) := lam_reducible (cr A) (cr B) body h

/-- One full step, or removal of a leading successor. -/
private def StepOrPred {Γ : List Ty} (t' t : Tm Γ .nat) : Prop := Step t t' ∨ t = .succ t'

/-- A term is accessible for one step or removal of a leading successor as soon as all its
one-step reducts are: the reducts of `succ s` are the successors of the reducts of `s`. -/
private theorem acc_aux {Γ : List Ty} :
    (x : Tm Γ .nat) → (∀ y, Step x y → Acc StepOrPred y) → Acc StepOrPred x
  | .succ s, h => Acc.intro _ fun t' ht' => Or.elim ht' (h t') fun heq => by
      cases heq
      exact acc_aux s fun y hy => (h (.succ y) (.succ hy)).inv (.inr rfl)
  | .var _, h => Acc.intro _ fun t' ht' => Or.elim ht' (h t') fun heq => by cases heq
  | .app _ _, h => Acc.intro _ fun t' ht' => Or.elim ht' (h t') fun heq => by cases heq
  | .zero, h => Acc.intro _ fun t' ht' => Or.elim ht' (h t') fun heq => by cases heq
  | .natRec _ _ _, h => Acc.intro _ fun t' ht' => Or.elim ht' (h t') fun heq => by cases heq

/-- Strongly normalizing terms of type `nat` are accessible for one step or removal of a
leading successor. -/
private theorem acc_of_sn {Γ : List Ty} {t : Tm Γ .nat} (h : Relation.SN Step t) :
    Acc StepOrPred t := by
  induction h with
  | intro t _ ih => exact acc_aux t fun y hy => ih y hy

/-- Accessibility for one step or removal of a leading successor gives strong normalization. -/
private theorem sn_of_acc {Γ : List Ty} {t : Tm Γ .nat} (h : Acc StepOrPred t) :
    Relation.SN Step t := by
  induction h with
  | intro t _ ih => exact Relation.SN.intro fun y hy => ih y (.inl hy)

/-- **The recursor lemma.** Let $u$ be a reducible term of type $A$, $v$ a reducible term of type
$A \Rightarrow \mathsf{nat} \Rightarrow A$ and $t$ a strongly normalizing term of type
$\mathsf{nat}$, all in the context $\Gamma$. Then the recursor term $\mathsf{R}\,u\,v\,t$ is
reducible (Girard-Lafont-Taylor §7.2, item 4). -/
theorem reducible_natRec {A : Ty} {Γ : List Ty} {u : Tm Γ A} {v : Tm Γ (A ⇒ Ty.nat ⇒ A)}
    {t : Tm Γ .nat} (hu : Reducible A u) (hv : Reducible (A ⇒ Ty.nat ⇒ A) v)
    (ht : Relation.SN Step t) : Reducible A (.natRec u v t) := by
  have hA := cr A
  have hV := cr (A ⇒ Ty.nat ⇒ A)
  have hacc := acc_of_sn ht
  clear ht
  induction hacc generalizing u v with
  | intro t hacc iht =>
    induction hA.sn hu generalizing v with
    | intro u _ ihu =>
      induction hV.sn hv with
      | intro v _ ihv =>
        refine hA.neutral trivial fun s hs => ?_
        cases hs with
        | natRecZero => exact hu
        | natRecSucc => exact hv _ (iht _ (.inr rfl) hu hv) _ (sn_of_acc (hacc _ (.inr rfl)))
        | natRecBase hu' => exact ihu _ hu' (hA.step hu hu') hv
        | natRecStep hv' => exact ihv _ hv' (hV.step hv hv')
        | natRecArg ht' => exact iht _ (.inl ht') hu hv

/-- **The fundamental lemma.** Let $t$ be a term of type $A$ in the context $\Gamma$ and $\sigma$
a substitution from $\Gamma$ to $\Delta$ that sends every variable to a reducible term. Then the
substituted term $t[\sigma]$ is reducible. -/
theorem reducible_subst {Γ Δ : List Ty} {A : Ty} (t : Tm Γ A) (σ : Sub Γ Δ)
    (hσ : ∀ {B : Ty} (x : Var Γ B), Reducible B (σ x)) : Reducible A (t.subst σ) := by
  induction t generalizing Δ with
  | var x => exact hσ x
  | lam body ih =>
    refine reducible_lam _ fun u hu => ?_
    rw [Tm.instantiate_subst_lift]
    refine ih (Sub.cons u σ) fun x => ?_
    cases x with
    | zero => exact hu
    | succ x => exact hσ x
  | app f a ihf iha => exact ihf σ hσ _ (iha σ hσ)
  | zero => exact reducible_canon Ty.nat
  | succ t ih => exact sn_succ_iff.mpr (ih σ hσ)
  | natRec u v t ihu ihv iht => exact reducible_natRec (ihu σ hσ) (ihv σ hσ) (iht σ hσ)

/-- **Strong normalization of System T.** Every term of System T, of any type and in any context,
is strongly normalizing under full reduction: there is no infinite sequence of reduction steps
starting from it (Girard-Lafont-Taylor §7.2). -/
theorem Tm.sn {Γ : List Ty} {A : Ty} (t : Tm Γ A) : Relation.SN Step t := by
  have h := reducible_subst t Sub.id fun x => reducible_var x
  rw [Tm.subst_id] at h
  exact h.sn

end Cslib.Languages.LambdaCalculus.SystemT
