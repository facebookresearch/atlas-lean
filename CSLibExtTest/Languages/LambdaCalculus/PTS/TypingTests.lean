/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.PTS.Typing

/-!
# Tests for pure type systems

* Signature pins for every public declaration of `CSLibExt.Languages.LambdaCalculus.PTS.Typing`,
  for the fields of `Spec` and for the constructors of `Ctx`, `Typing` and `CubeSort`.
* T5: the axioms and rules of `lambdaC` are those of Barendregt's Example 5.2.4(2).
* T6: the polymorphic identity $\lambda\alpha{:}*.\,\lambda a{:}\alpha.\,a$ has type
  $\Pi\alpha{:}*.\,\Pi a{:}\alpha.\,\alpha$ in λC, and that type has sort $*$.
* T7: the sort $\square$ has no type in the empty context.
* T8: an axiom whose subject is not a sort: $\vdash 0 : *$ in the system λτ (Example 5.2.4(5)).
* T9: $A{:}*, b{:}A \vdash (\lambda\alpha{:}*.\,\lambda a{:}\alpha.\,a)\,A\,b : A$, weakening
  shifts a type that mentions a variable, and context lookup shifts the declared types.
* T10: the rules of λ→ and λ2 differ: $(\square, *)$ is a rule of λ2 and not of λ→, and the type
  $\Pi\alpha{:}*.\,\Pi a{:}\alpha.\,\alpha$ of the polymorphic identity has sort $*$ in λ2.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.PTS.Tests

universe u

open CubeSort

/-! ### Signature pins -/

example : Type u → Type u := Spec
example {C : Type u} (S : Spec C) : C → Prop := S.IsSort
example {C : Type u} (S : Spec C) : C → C → Prop := S.Axiom
example {C : Type u} (S : Spec C) : C → C → C → Prop := S.Rule
example {C : Type u} (S : Spec C) {c s : C} (h : S.Axiom c s) : S.IsSort s := S.axiom_isSort h
example {C : Type u} (S : Spec C) {s₁ s₂ s₃ : C} (h : S.Rule s₁ s₂ s₃) :
    S.IsSort s₁ ∧ S.IsSort s₂ ∧ S.IsSort s₃ := S.rule_isSort h

example : Type u → ℕ → Type u := Ctx
example {C : Type u} : Ctx C 0 := Ctx.nil
example {C : Type u} {n : ℕ} : Ctx C n → Tm C n → Ctx C (n + 1) := Ctx.snoc
example {C : Type u} {n : ℕ} : Ctx C n → Fin n → Tm C n := Ctx.lookup

example {C : Type u} (S : Spec C) {n : ℕ} : Ctx C n → Tm C n → Tm C n → Prop := Typing S
example {C : Type u} {S : Spec C} {c s : C} (h : S.Axiom c s) :
    Typing S .nil (.const c) (.const s) := .ax h
example {C : Type u} {S : Spec C} {n : ℕ} {Γ : Ctx C n} {A : Tm C n} {s : C} (hs : S.IsSort s)
    (h : Typing S Γ A (.const s)) : Typing S (.snoc Γ A) (.var 0) (A.rename Fin.succ) :=
  .start hs h
example {C : Type u} {S : Spec C} {n : ℕ} {Γ : Ctx C n} {a B D : Tm C n} {s : C}
    (hs : S.IsSort s) (h : Typing S Γ a B) (hD : Typing S Γ D (.const s)) :
    Typing S (.snoc Γ D) (a.rename Fin.succ) (B.rename Fin.succ) :=
  .weaken hs h hD
example {C : Type u} {S : Spec C} {n : ℕ} {Γ : Ctx C n} {A : Tm C n} {B : Tm C (n + 1)}
    {s₁ s₂ s₃ : C} (hr : S.Rule s₁ s₂ s₃) (hA : Typing S Γ A (.const s₁))
    (hB : Typing S (.snoc Γ A) B (.const s₂)) : Typing S Γ (.pi A B) (.const s₃) :=
  .product hr hA hB
example {C : Type u} {S : Spec C} {n : ℕ} {Γ : Ctx C n} {F A a : Tm C n} {B : Tm C (n + 1)}
    (hF : Typing S Γ F (.pi A B)) (ha : Typing S Γ a A) :
    Typing S Γ (.app F a) (B.instantiate a) :=
  .app hF ha
example {C : Type u} {S : Spec C} {n : ℕ} {Γ : Ctx C n} {A : Tm C n} {b B : Tm C (n + 1)}
    {s : C} (hs : S.IsSort s) (hb : Typing S (.snoc Γ A) b B)
    (hP : Typing S Γ (.pi A B) (.const s)) : Typing S Γ (.lam A b) (.pi A B) :=
  .abs hs hb hP
example {C : Type u} {S : Spec C} {n : ℕ} {Γ : Ctx C n} {a B B' : Tm C n} {s : C}
    (hs : S.IsSort s) (ha : Typing S Γ a B) (hB : Typing S Γ B' (.const s)) (hc : Conv B B') :
    Typing S Γ a B' :=
  .conv hs ha hB hc

example : Type := CubeSort
example : CubeSort := star
example : CubeSort := box
example : Spec CubeSort := lambdaC
example : Spec CubeSort := lambdaArrow
example : Spec CubeSort := lambda2

/-! ### T5: the specification of λC -/

/-- **T5: the axiom of λC.** $* : \square$ is an axiom of λC. -/
theorem lambdaC_axiom : lambdaC.Axiom star box := ⟨rfl, rfl⟩

/-- **T5: no other axiom.** Neither $\square : *$, nor $* : *$, nor $\square : \square$ is an
axiom of λC. -/
theorem lambdaC_not_axiom :
    ¬ lambdaC.Axiom box star ∧ ¬ lambdaC.Axiom star star ∧ ¬ lambdaC.Axiom box box :=
  ⟨(fun (h : CubeSort.box = .star ∧ CubeSort.star = .box) => nomatch h.1),
    (fun (h : CubeSort.star = .star ∧ CubeSort.star = .box) => nomatch h.2),
    (fun (h : CubeSort.box = .star ∧ CubeSort.box = .box) => nomatch h.1)⟩

/-- **T5: the rules of λC.** The four rules $(*, *)$, $(\square, *)$, $(*, \square)$ and
$(\square, \square)$, each with its third sort equal to its second. -/
theorem lambdaC_rules :
    lambdaC.Rule star star star ∧ lambdaC.Rule box star star ∧ lambdaC.Rule star box box ∧
      lambdaC.Rule box box box :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **T5: a triple that is not a rule.** $(*, \square, *)$ is not a rule of λC. -/
theorem lambdaC_not_rule : ¬ lambdaC.Rule star box star := fun h => nomatch h

/-! ### T6: the polymorphic identity -/

/-- **T6: the type of the polymorphic identity is a type.**
$\vdash \Pi\alpha{:}*.\,\Pi a{:}\alpha.\,\alpha : *$ in λC, by the rules $(*, *)$ and
$(\square, *)$. -/
theorem polyId_type_star :
    Typing lambdaC .nil (.pi (.const star) (.pi (.var 0) (.var 1))) (.const star) := by
  have hstar : Typing lambdaC .nil (.const star) (.const box) := .ax ⟨rfl, rfl⟩
  have hα : Typing lambdaC (.snoc .nil (.const star)) (.var 0) (.const star) :=
    .start (s := box) trivial hstar
  have hα' : Typing lambdaC (.snoc (.snoc .nil (.const star)) (.var 0)) (.var 1) (.const star) :=
    .weaken (s := star) trivial hα hα
  have hpi : Typing lambdaC (.snoc .nil (.const star)) (.pi (.var 0) (.var 1)) (.const star) :=
    .product (s₁ := star) (s₂ := star) rfl hα hα'
  exact .product (s₁ := box) (s₂ := star) rfl hstar hpi

/-- **T6: the polymorphic identity.**
$\vdash \lambda\alpha{:}*.\,\lambda a{:}\alpha.\,a : \Pi\alpha{:}*.\,\Pi a{:}\alpha.\,\alpha$ in
λC (Barendregt, *Lambda calculi with types*, Examples 5.1.15(2), in λ2 and so in λC); the bound
variables are de Bruijn indices. -/
theorem polyId_typed :
    Typing lambdaC .nil (.lam (.const star) (.lam (.var 0) (.var 0)))
      (.pi (.const star) (.pi (.var 0) (.var 1))) := by
  have hstar : Typing lambdaC .nil (.const star) (.const box) := .ax ⟨rfl, rfl⟩
  have hα : Typing lambdaC (.snoc .nil (.const star)) (.var 0) (.const star) :=
    .start (s := box) trivial hstar
  have hαα : Typing lambdaC (.snoc (.snoc .nil (.const star)) (.var 0)) (.var 0) (.var 1) :=
    .start (s := star) trivial hα
  have hα' : Typing lambdaC (.snoc (.snoc .nil (.const star)) (.var 0)) (.var 1) (.const star) :=
    .weaken (s := star) trivial hα hα
  have hpi : Typing lambdaC (.snoc .nil (.const star)) (.pi (.var 0) (.var 1)) (.const star) :=
    .product (s₁ := star) (s₂ := star) rfl hα hα'
  have hinner : Typing lambdaC (.snoc .nil (.const star)) (.lam (.var 0) (.var 0))
      (.pi (.var 0) (.var 1)) := .abs (s := star) trivial hαα hpi
  exact .abs (s := star) trivial hinner polyId_type_star

/-! ### T7: a negative control -/

/-- **T7: $\square$ has no type in the empty context.** No axiom of λC has subject $\square$, so no
derivation in the empty context types $\square$. -/
theorem box_untyped {A : Tm CubeSort 0} : ¬ Typing lambdaC .nil (.const box) A := by
  suffices h : ∀ {n : ℕ} {Γ : Ctx CubeSort n} {t B : Tm CubeSort n},
      Typing lambdaC Γ t B → n = 0 → t = .const box → False from
    fun hA => h hA rfl rfl
  intro n Γ t B hd hn ht
  induction hd with
  | ax hax => cases ht; exact nomatch hax.1
  | start => cases ht
  | weaken => omega
  | product => cases ht
  | app => cases ht
  | abs => cases ht
  | conv _ _ _ _ ih _ => exact ih hn ht

/-! ### T8: constants beyond the sorts -/

/-- **Constants of the system λτ.** The constant $0$ and the sort $*$. -/
inductive TauConst : Type where
  | zero
  | star

/-- **The system λτ.** The pure type system with the single sort $*$, the axiom $0 : *$ and the
rule $(*, *)$ (Barendregt, *Lambda calculi with types*, Example 5.2.4(5)). -/
def lambdaTau : Spec TauConst where
  IsSort s := s = .star
  Axiom c s := c = .zero ∧ s = .star
  Rule s₁ s₂ s₃ := s₁ = .star ∧ s₂ = .star ∧ s₃ = .star
  axiom_isSort h := h.2
  rule_isSort h := h

/-- **T8: an axiom whose subject is not a sort.** In λτ, $\vdash 0 : *$. -/
theorem lambdaTau_zero : Typing lambdaTau .nil (.const .zero) (.const .star) := .ax ⟨rfl, rfl⟩

/-! ### T9: application, weakening and lookup in an open context -/

/-- **T9: the polymorphic identity applied.**
$A{:}*, b{:}A \vdash (\lambda\alpha{:}*.\,\lambda a{:}\alpha.\,a)\,A\,b : A$ in λC (Barendregt,
*Lambda calculi with types*, Examples 5.1.15(2)). In this context $A$ is the index $1$ and $b$
the index $0$, and the type of each application is computed by instantiation. -/
theorem polyId_app_typed :
    Typing lambdaC (.snoc (.snoc .nil (.const star)) (.var 0))
      (.app (.app (.lam (.const star) (.lam (.var 0) (.var 0))) (.var 1)) (.var 0)) (.var 1) := by
  have hstar : Typing lambdaC .nil (.const star) (.const box) := .ax ⟨rfl, rfl⟩
  have hα : Typing lambdaC (.snoc .nil (.const star)) (.var 0) (.const star) :=
    .start (s := box) trivial hstar
  have h1 : Typing lambdaC (.snoc .nil (.const star)) (.lam (.const star) (.lam (.var 0) (.var 0)))
      (.pi (.const star) (.pi (.var 0) (.var 1))) := .weaken (s := box) trivial polyId_typed hstar
  have h2 : Typing lambdaC (.snoc (.snoc .nil (.const star)) (.var 0))
      (.lam (.const star) (.lam (.var 0) (.var 0))) (.pi (.const star) (.pi (.var 0) (.var 1))) :=
    .weaken (s := star) trivial h1 hα
  have hA : Typing lambdaC (.snoc (.snoc .nil (.const star)) (.var 0)) (.var 1) (.const star) :=
    .weaken (s := star) trivial hα hα
  have hb : Typing lambdaC (.snoc (.snoc .nil (.const star)) (.var 0)) (.var 0) (.var 1) :=
    .start (s := star) trivial hα
  exact .app (.app h2 hA) hb

/-- **T9: weakening shifts the type.** $A{:}*, b{:}A, c{:}A \vdash b : A$: after the declaration
of $c$, the variable $b$ is the index $1$ and its type $A$ is the index $2$. -/
theorem weaken_open_type :
    Typing lambdaC (.snoc (.snoc (.snoc .nil (.const star)) (.var 0)) (.var 1)) (.var 1)
      (.var 2) := by
  have hstar : Typing lambdaC .nil (.const star) (.const box) := .ax ⟨rfl, rfl⟩
  have hα : Typing lambdaC (.snoc .nil (.const star)) (.var 0) (.const star) :=
    .start (s := box) trivial hstar
  have hb : Typing lambdaC (.snoc (.snoc .nil (.const star)) (.var 0)) (.var 0) (.var 1) :=
    .start (s := star) trivial hα
  have hA : Typing lambdaC (.snoc (.snoc .nil (.const star)) (.var 0)) (.var 1) (.const star) :=
    .weaken (s := star) trivial hα hα
  exact .weaken (s := star) trivial hb hA

/-- **T9: lookup shifts the declared types.** In the context $A{:}*, b{:}A$, the type of $b$ is
$A$, the index $1$, and the type of $A$ is $*$. -/
theorem lookup_open :
    (Ctx.snoc (.snoc .nil (.const star)) (.var 0) : Ctx CubeSort 2).lookup 0 = .var 1 ∧
      (Ctx.snoc (.snoc .nil (.const star)) (.var 0) : Ctx CubeSort 2).lookup 1 = .const star :=
  ⟨rfl, rfl⟩

/-! ### T10: the specifications of λ→ and λ2 -/

/-- **T10: the axiom of λ→ and λ2.** $* : \square$ is an axiom of both systems. -/
example : lambdaArrow.Axiom star box ∧ lambda2.Axiom star box := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- **T10: the rule $(*, *)$.** Both systems have the rule $(*, *, *)$. -/
example : lambdaArrow.Rule star star star ∧ lambda2.Rule star star star :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- **T10: the rule $(\square, *)$ tells λ2 from λ→.** $(\square, *, *)$ is a rule of λ2 and not of
λ→. -/
theorem lambda2_rule_not_lambdaArrow :
    lambda2.Rule box star star ∧ ¬ lambdaArrow.Rule box star star :=
  ⟨⟨rfl, rfl⟩,
    fun (h : CubeSort.box = .star ∧ CubeSort.star = .star ∧ CubeSort.star = .star) => nomatch h.1⟩

/-- **T10: rules into $\square$.** Neither λ→ nor λ2 has the rule $(*, \square)$, which λC has. -/
example : ¬ lambdaArrow.Rule star box box ∧ ¬ lambda2.Rule star box box ∧
    lambdaC.Rule star box box :=
  ⟨(fun (h : CubeSort.star = .star ∧ CubeSort.box = .star ∧ CubeSort.box = .star) =>
      nomatch h.2.1),
    (fun (h : CubeSort.box = .star ∧ CubeSort.box = .star) => nomatch h.1), rfl⟩

/-- **T10: the type of the polymorphic identity in λ2.**
$\vdash \Pi\alpha{:}*.\,\Pi a{:}\alpha.\,\alpha : *$ in λ2, by the rules $(*, *)$ and
$(\square, *)$. -/
theorem polyId_type_star_lambda2 :
    Typing lambda2 .nil (.pi (.const star) (.pi (.var 0) (.var 1))) (.const star) := by
  have hstar : Typing lambda2 .nil (.const star) (.const box) := .ax ⟨rfl, rfl⟩
  have hα : Typing lambda2 (.snoc .nil (.const star)) (.var 0) (.const star) :=
    .start (s := box) trivial hstar
  have hα' : Typing lambda2 (.snoc (.snoc .nil (.const star)) (.var 0)) (.var 1) (.const star) :=
    .weaken (s := star) trivial hα hα
  have hpi : Typing lambda2 (.snoc .nil (.const star)) (.pi (.var 0) (.var 1)) (.const star) :=
    .product (s₁ := star) (s₂ := star) ⟨rfl, rfl⟩ hα hα'
  exact .product (s₁ := box) (s₂ := star) ⟨rfl, rfl⟩ hstar hpi

end Cslib.Languages.LambdaCalculus.PTS.Tests
