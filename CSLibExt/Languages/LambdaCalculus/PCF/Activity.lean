/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.PCF.SmallStep
public import CSLibExt.Languages.LambdaCalculus.PCF.Adequacy

/-!
# A strictness consequence of the activity lemma for PCF

A consequence, for ground results, of Plotkin's activity lemma (G. D. Plotkin, *LCF considered
as a programming language*, TCS 5, 1977, §4, Lemma 4.2) for the call-by-name PCF of this
library. Plotkin's program context `C[-, …, -]` with closed fillers becomes an open term
`t : Tm Γ nat` with a closing substitution: the holes are the variables of `Γ`, filling them is
substitution, and a hole used several times is a variable with several occurrences. If one
filling makes `t` evaluate to the numeral `n`, then either every filling does, or there is a
variable on which the result is strict: no filling that puts a term denoting `⊥` at that
variable makes `t` evaluate. The closed term `loop A = fix (λx. x)` denotes `⊥` at every type,
and so does a λ-abstraction whose body denotes `⊥`.

Plotkin's second alternative says more: it supplies a residual context and a position such that
every filling reduces to the corresponding instance of that context, with its active program in
that position. That operational witness is not part of the statements here. The variable the
lemma selects need not occur in evaluation position in `t` itself (`Tm.Active`): in `(λy. y) x`
the variable `x` is strict, but only the β-step exposes it.

* `Tm.loop`, `Tm.denote_loop`: the closed term `fix (λx. x)` at every type, which denotes `⊥`.
* `Tm.Active`, `Tm.not_eval_of_active`: a variable in the position that evaluation demands first;
  a filler denoting `⊥` there prevents a ground term from evaluating.
* `Tm.activity`: the strictness consequence of the activity lemma for open terms of ground type.
* `Tm.activity_app₁`, `Tm.activity_app₂`: the same for a closed function applied to one or two
  closed arguments.
* `Tm.diverges_or_ignores₁`, `Tm.diverges_or_ignores₂`: a closed function of natural-number
  result either has no evaluation on the canonical loops `loop A` (and `loop B`), or returns the
  same numeral on every argument (pair of arguments).
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.PCF

open scoped CslibStlc

namespace Tm

/-- **The fixed point of the identity at every PCF type.** For every PCF type $A$, `loop A` is
the closed term $\mathsf{fix}\,(\lambda x.\, x)$ of type $A$, the fixed point of the identity
function on $A$. -/
def loop (A : Ty) : Tm [] A := .fix (.lam (.var .zero))

/-- **The fixed point of the identity denotes bottom.** For every PCF type $A$, the denotation
of the closed term $\mathsf{fix}\,(\lambda x.\, x)$ of type $A$ is the least element $\bot$ of
the domain of $A$. -/
theorem denote_loop (A : Ty) : denote (loop A) PUnit.unit = ⊥ := by
  rw [loop, denote_fix]
  exact le_bot_iff.mp (OmegaCompletePartialOrder.ContinuousHom.lfp_le _ le_rfl)

/-- **Variables in the position evaluation demands first.** Let $x$ be a variable of type $B$ in a
typing context $\Gamma$. The variable $x$ is active in a PCF term in context $\Gamma$ when it
occupies the position whose value call-by-name evaluation of the term demands first: $x$ is
active in the term $x$ itself; if $x$ is active in $f$, then it is active in every application
$f\,a$; and if $x$ is active in a term $t$ of the ground type of natural numbers, then it is
active in $\mathsf{succ}\,t$, in $\mathsf{pred}\,t$ and in every zero test
$\mathsf{ifz}\,t\,s_1\,s_2$. No rule looks inside a λ-abstraction or an argument, so a variable
that only a later β-step brings into this position, such as $x$ in $(\lambda y.\, y)\,x$, is
not active. -/
inductive Active {Γ : List Ty} {B : Ty} (x : Var Γ B) : {A : Ty} → Tm Γ A → Prop
  /-- A variable is active in itself. -/
  | var : Active x (.var x)
  /-- A variable active in the function part of an application is active in the
  application. -/
  | app {A C : Ty} {f : Tm Γ (A ⇒ C)} {a : Tm Γ A} : Active x f → Active x (.app f a)
  /-- A variable active in `t` is active in `succ t`. -/
  | succ {t : Tm Γ .nat} : Active x t → Active x (.succ t)
  /-- A variable active in `t` is active in `pred t`. -/
  | pred {t : Tm Γ .nat} : Active x t → Active x (.pred t)
  /-- A variable active in the tested term of a zero test is active in the zero test. -/
  | ifz {t s₁ s₂ : Tm Γ .nat} : Active x t → Active x (.ifz t s₁ s₂)

/-- A term whose active variable denotes `⊥` denotes `⊥`. -/
private theorem denote_eq_bot_of_active {Γ : List Ty} {B : Ty} {x : Var Γ B} {A : Ty}
    {t : Tm Γ A} (hx : Active x t) (η : Env Γ) (hη : Env.lookup x η = ⊥) :
    denote t η = ⊥ := by
  induction hx with
  | var => exact hη
  | app _ ih =>
    rw [denote_app, ih]
    rfl
  | succ _ ih =>
    rw [denote_succ, ih]
    exact Part.map_none _
  | pred _ ih =>
    rw [denote_pred, ih]
    exact Part.map_none _
  | ifz _ ih =>
    rw [denote_ifz, ih]
    exact Part.bind_none _

/-- **A bottom-denoting filler at an active variable prevents a ground term from evaluating.**
Let $t$ be a PCF
term of the ground type of natural numbers in typing context $\Gamma$, and let $x$ be a
variable of type $B$ that is active in $t$. For every substitution $\sigma$ of closed terms for
the variables of $\Gamma$ such that $x\sigma$ denotes $\bot$, the closed term $t\sigma$ has no
evaluation. -/
theorem not_eval_of_active {Γ : List Ty} {B : Ty} {x : Var Γ B} {t : Tm Γ .nat}
    (hx : Active x t) (σ : Sub Γ []) (hσ : denote (σ x) PUnit.unit = ⊥) :
    ¬ ∃ v, Eval (subst σ t) v := by
  rw [terminates_iff_dom, denote_subst,
    denote_eq_bot_of_active hx _ (by rw [Env.lookup_ofFun]; exact hσ)]
  exact id

/-- Canonical forms of open terms: λ-abstractions and numerals. -/
private inductive Canon : {Γ : List Ty} → {A : Ty} → Tm Γ A → Prop
  | lam {Γ : List Ty} {A B : Ty} (body : Tm (A :: Γ) B) : Canon (.lam body)
  | numeral {Γ : List Ty} (n : ℕ) : Canon (numeral n : Tm Γ .nat)

/-- Every open term is canonical, has an active variable, or steps uniformly under every
closing substitution. -/
private theorem uniform_step {Γ : List Ty} {A : Ty} (t : Tm Γ A) :
    Canon t ∨ (∃ (B : Ty) (x : Var Γ B), Active x t) ∨
      ∃ t' : Tm Γ A, ∀ σ : Sub Γ [], Step (subst σ t) (subst σ t') := by
  induction t with
  | var x => exact .inr (.inl ⟨_, x, .var⟩)
  | lam body _ => exact .inl (.lam body)
  | app f a ihf _ =>
    rcases ihf with hf | ⟨B, x, hx⟩ | ⟨f', hf'⟩
    · cases hf with
      | lam body =>
        refine .inr (.inr ⟨subst (Sub.cons a Sub.id) body, fun σ => ?_⟩)
        rw [subst_subst, subst_congr (τ := Sub.cons (subst σ a) σ) (fun y => by cases y <;> rfl),
          ← instantiate_subst_lift]
        exact Step.beta
    · exact .inr (.inl ⟨B, x, .app hx⟩)
    · refine .inr (.inr ⟨.app f' a, fun σ => ?_⟩)
      rw [subst_app, subst_app]
      exact .appLeft (hf' σ)
  | zero => exact .inl (.numeral 0)
  | succ t ih =>
    rcases ih with ht | ⟨B, x, hx⟩ | ⟨t', ht'⟩
    · cases ht with
      | numeral n => exact .inl (.numeral (n + 1))
    · exact .inr (.inl ⟨B, x, .succ hx⟩)
    · refine .inr (.inr ⟨.succ t', fun σ => ?_⟩)
      rw [subst_succ, subst_succ]
      exact .succ (ht' σ)
  | pred t ih =>
    rcases ih with ht | ⟨B, x, hx⟩ | ⟨t', ht'⟩
    · cases ht with
      | numeral n =>
        cases n with
        | zero => exact .inr (.inr ⟨.zero, fun σ => Step.predZero⟩)
        | succ n =>
          refine .inr (.inr ⟨numeral n, fun σ => ?_⟩)
          rw [subst_pred, subst_numeral, subst_numeral]
          exact .predSucc n
    · exact .inr (.inl ⟨B, x, .pred hx⟩)
    · refine .inr (.inr ⟨.pred t', fun σ => ?_⟩)
      rw [subst_pred, subst_pred]
      exact .pred (ht' σ)
  | ifz t s₁ s₂ ih _ _ =>
    rcases ih with ht | ⟨B, x, hx⟩ | ⟨t', ht'⟩
    · cases ht with
      | numeral n =>
        cases n with
        | zero => exact .inr (.inr ⟨s₁, fun σ => Step.ifzZero⟩)
        | succ n =>
          refine .inr (.inr ⟨s₂, fun σ => ?_⟩)
          rw [subst_ifz, subst_numeral]
          exact .ifzSucc n
    · exact .inr (.inl ⟨B, x, .ifz hx⟩)
    · refine .inr (.inr ⟨.ifz t' s₁ s₂, fun σ => ?_⟩)
      rw [subst_ifz, subst_ifz]
      exact .ifz (ht' σ)
  | fix t _ =>
    refine .inr (.inr ⟨.app t (.fix t), fun σ => ?_⟩)
    rw [subst_fix, subst_app, subst_fix]
    exact .fix

/-- A term that evaluates and steps evaluates after the step, to the same value. -/
private theorem eval_of_step_of_eval {A : Ty} {t t' v : Tm [] A} (hs : Step t t')
    (he : Eval t v) : Eval t' v := by
  obtain ⟨hsteps, hv⟩ := eval_iff_steps.mp he
  rcases Relation.ReflTransGen.cases_head hsteps with rfl | ⟨c, hc, hcv⟩
  · exact absurd hs (Value.not_step hv)
  · rw [Step.deterministic hs hc]
    exact Steps.eval hcv hv

/-- The activity lemma, by induction on the reduction sequence of one closed instance. -/
private theorem activity_aux {Γ : List Ty} (σ : Sub Γ []) {n : ℕ} {s : Tm [] .nat}
    (hs : Steps s (numeral n)) : ∀ t : Tm Γ .nat, subst σ t = s →
      (∀ σ' : Sub Γ [], Eval (subst σ' t) (numeral n)) ∨
        ∃ (B : Ty) (x : Var Γ B), ∀ σ' : Sub Γ [], denote (σ' x) PUnit.unit = ⊥ →
          ¬ ∃ v, Eval (subst σ' t) v := by
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro t ht
    rcases uniform_step t with hc | ⟨B, x, hx⟩ | ⟨t', ht'⟩
    · cases hc with
      | numeral m =>
        rw [subst_numeral] at ht
        refine .inl fun σ' => ?_
        rw [subst_numeral, ht]
        exact Eval.numeral n
    · exact .inr ⟨B, x, fun σ' h => not_eval_of_active hx σ' h⟩
    · have h := ht' σ
      rw [ht] at h
      exact absurd h (numeral_not_step n)
  | head hstep _ ih =>
    intro t ht
    subst ht
    rcases uniform_step t with hc | ⟨B, x, hx⟩ | ⟨t', ht'⟩
    · cases hc with
      | numeral m =>
        rw [subst_numeral] at hstep
        exact absurd hstep (numeral_not_step m)
    · exact .inr ⟨B, x, fun σ' h => not_eval_of_active hx σ' h⟩
    · rcases ih t' (Step.deterministic (ht' σ) hstep) with h | ⟨B, x, hx⟩
      · exact .inl fun σ' => (ht' σ').eval (h σ')
      · exact .inr ⟨B, x, fun σ' hσ' ⟨v, hv⟩ =>
          hx σ' hσ' ⟨v, eval_of_step_of_eval (ht' σ') hv⟩⟩

/-- **The strictness consequence of Plotkin's activity lemma for PCF.** Let $t$ be a PCF term of
the ground type of natural numbers in typing context $\Gamma$, and let $\sigma$ be a
substitution of closed terms for the variables of $\Gamma$ such that $t\sigma$ evaluates to the
numeral $n$. Then either $t\sigma'$ evaluates to the numeral $n$ for every substitution
$\sigma'$ of closed terms for the variables of $\Gamma$, or there is a variable $x$ of $\Gamma$
such that $t\sigma'$ has no evaluation for every such $\sigma'$ for which $x\sigma'$ denotes
$\bot$. The variable $x$ need not be active in $t$. This is a consequence of Plotkin's Lemma 4.2,
whose second alternative also gives a residual context and uniform reductions to it; those are
not part of this statement. -/
theorem activity {Γ : List Ty} (t : Tm Γ .nat) (σ : Sub Γ []) {n : ℕ}
    (h : Eval (subst σ t) (numeral n)) :
    (∀ σ' : Sub Γ [], Eval (subst σ' t) (numeral n)) ∨
      ∃ (B : Ty) (x : Var Γ B), ∀ σ' : Sub Γ [], denote (σ' x) PUnit.unit = ⊥ →
        ¬ ∃ v, Eval (subst σ' t) v := by
  exact activity_aux σ (eval_iff_steps.mp h).1 t rfl

/-- Substituting into a renamed closed term gives the closed term back. -/
private theorem subst_rename_closed {Γ : List Ty} {B : Ty} (ρ : Ren [] Γ) (σ : Sub Γ [])
    (M : Tm [] B) : subst σ (rename ρ M) = M := by
  rw [subst_rename, subst_congr (τ := Sub.id) (fun (x : Var [] _) => nomatch x), subst_id]

/-- **The strictness consequence of the activity lemma for one argument.** Let $M$ be a closed
PCF term of type $A \to \mathsf{nat}$ and $N$ a closed term of type $A$ such that $M\,N$
evaluates to the numeral $n$. Then either $M\,P$ evaluates to $n$ for every closed term $P$ of
type $A$, or $M\,P$ has no evaluation for every closed term $P$ of type $A$ that denotes
$\bot$. -/
theorem activity_app₁ {A : Ty} (M : Tm [] (A ⇒ Ty.nat)) (N : Tm [] A) {n : ℕ}
    (h : Eval (.app M N) (numeral n)) :
    (∀ P : Tm [] A, Eval (.app M P) (numeral n)) ∨
      ∀ P : Tm [] A, denote P PUnit.unit = ⊥ → ¬ ∃ v, Eval (.app M P) v := by
  have heq : ∀ P : Tm [] A, subst (Sub.single P) (.app (weaken M) (.var .zero)) = .app M P :=
    fun P => by rw [subst_app, subst_var, Sub.single_zero, weaken, subst_rename_closed]
  rcases activity (.app (weaken M) (.var .zero)) (Sub.single N) (by rw [heq]; exact h) with
    hall | ⟨C, x, hx⟩
  · exact .inl fun P => heq P ▸ hall (Sub.single P)
  · refine .inr fun P hP => ?_
    cases x with
    | zero => exact heq P ▸ hx (Sub.single P) hP
    | succ y => exact nomatch y

/-- **The strictness consequence of the activity lemma for two arguments.** Let $M$ be a closed
PCF term of type $A \to B \to \mathsf{nat}$, and $N_1$ and $N_2$ closed terms of types $A$ and
$B$ such that $M\,N_1\,N_2$ evaluates to the numeral $n$. Then one of three things holds for all
closed terms $P_1$ of type $A$ and $P_2$ of type $B$: $M\,P_1\,P_2$ evaluates to $n$; or
$M\,P_1\,P_2$ has no evaluation whenever $P_1$ denotes $\bot$; or $M\,P_1\,P_2$ has no evaluation
whenever $P_2$ denotes $\bot$. -/
theorem activity_app₂ {A B : Ty} (M : Tm [] (A ⇒ B ⇒ Ty.nat)) (N₁ : Tm [] A) (N₂ : Tm [] B)
    {n : ℕ} (h : Eval (.app (.app M N₁) N₂) (numeral n)) :
    (∀ (P₁ : Tm [] A) (P₂ : Tm [] B), Eval (.app (.app M P₁) P₂) (numeral n)) ∨
      (∀ (P₁ : Tm [] A) (P₂ : Tm [] B), denote P₁ PUnit.unit = ⊥ →
        ¬ ∃ v, Eval (.app (.app M P₁) P₂) v) ∨
      (∀ (P₁ : Tm [] A) (P₂ : Tm [] B), denote P₂ PUnit.unit = ⊥ →
        ¬ ∃ v, Eval (.app (.app M P₁) P₂) v) := by
  have heq : ∀ (P₁ : Tm [] A) (P₂ : Tm [] B),
      subst (Sub.cons P₂ (Sub.single P₁))
        (.app (.app (weaken (weaken M)) (.var (.succ .zero))) (.var .zero)) =
        .app (.app M P₁) P₂ := fun P₁ P₂ => by
    rw [subst_app, subst_app, subst_var, subst_var, Sub.cons_zero, Sub.cons_succ,
      Sub.single_zero, weaken, weaken, rename_rename, subst_rename_closed]
  rcases activity (.app (.app (weaken (weaken M)) (.var (.succ .zero))) (.var .zero))
      (Sub.cons N₂ (Sub.single N₁)) (by rw [heq]; exact h) with hall | ⟨C, x, hx⟩
  · exact .inl fun P₁ P₂ => heq P₁ P₂ ▸ hall (Sub.cons P₂ (Sub.single P₁))
  · cases x with
    | zero => exact .inr (.inr fun P₁ P₂ hP => heq P₁ P₂ ▸ hx (Sub.cons P₂ (Sub.single P₁)) hP)
    | succ y =>
      cases y with
      | zero => exact .inr (.inl fun P₁ P₂ hP => heq P₁ P₂ ▸ hx (Sub.cons P₂ (Sub.single P₁)) hP)
      | succ z => exact nomatch z

/-- **If a closed natural-result function evaluates on the canonical loop, it returns the same
numeral on every argument.** For every closed PCF term $M$ of type $A \to \mathsf{nat}$, either
$M$ applied to the specific closed term $\mathsf{fix}\,(\lambda x.\, x)$ of type $A$ has no
evaluation, or there is a natural number $n$ such that $M\,P$ evaluates to the numeral $n$ for
every closed term $P$ of type $A$. -/
theorem diverges_or_ignores₁ {A : Ty} (M : Tm [] (A ⇒ Ty.nat)) :
    (¬ ∃ v, Eval (.app M (loop A)) v) ∨ ∃ n : ℕ, ∀ P : Tm [] A, Eval (.app M P) (numeral n) := by
  by_cases hM : ∃ v, Eval (.app M (loop A)) v
  · obtain ⟨v, hv⟩ := hM
    obtain ⟨n, rfl⟩ := hv.value.eq_numeral
    rcases activity_app₁ M (loop A) hv with hall | hdiv
    · exact .inr ⟨n, hall⟩
    · exact absurd ⟨_, hv⟩ (hdiv (loop A) (denote_loop A))
  · exact .inl hM

/-- **If a closed natural-result function evaluates on the two canonical loops, it returns the
same numeral on every pair.** For every closed PCF term $M$ of type
$A \to B \to \mathsf{nat}$, either $M$ applied to the specific closed terms
$\mathsf{fix}\,(\lambda x.\, x)$ at types $A$ and $B$ has no evaluation, or there is a natural
number $n$ such that $M\,P_1\,P_2$ evaluates to the numeral $n$ for all closed terms $P_1$ of
type $A$ and $P_2$ of type $B$. -/
theorem diverges_or_ignores₂ {A B : Ty} (M : Tm [] (A ⇒ B ⇒ Ty.nat)) :
    (¬ ∃ v, Eval (.app (.app M (loop A)) (loop B)) v) ∨
      ∃ n : ℕ, ∀ (P₁ : Tm [] A) (P₂ : Tm [] B), Eval (.app (.app M P₁) P₂) (numeral n) := by
  by_cases hM : ∃ v, Eval (.app (.app M (loop A)) (loop B)) v
  · obtain ⟨v, hv⟩ := hM
    obtain ⟨n, rfl⟩ := hv.value.eq_numeral
    rcases activity_app₂ M (loop A) (loop B) hv with hall | hdiv | hdiv
    · exact .inr ⟨n, hall⟩
    · exact absurd ⟨_, hv⟩ (hdiv (loop A) (loop B) (denote_loop A))
    · exact absurd ⟨_, hv⟩ (hdiv (loop A) (loop B) (denote_loop B))
  · exact .inl hM

end Tm

end Cslib.Languages.LambdaCalculus.PCF
