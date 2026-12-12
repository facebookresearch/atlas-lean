/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.Syntax

/-!
# PCF with the parallel conditional: syntax

Plotkin's PCF (*LCF considered as a programming language*, TCS 5, 1977, Section 2) has the two
ground types `o` of truth values and `ι` of natural numbers and the function types `σ → τ`. Its
constants are `tt`, `ff`, the numerals `k_n`, the successor `(+1)`, the predecessor `(-1)`, the
zero test `Z`, the sequential conditionals `⊃_σ` at the ground types and the fixed-point
combinators `Y_σ` at every type. The language `L_PA` of Section 4 adds the parallel conditionals
`:⊃_σ : o → σ → σ → σ` at the ground types; the terms without them are those of PCF.

This language differs from the PCF of `CSLibExt.Languages.LambdaCalculus.PCF`, which has a single
ground type of natural numbers and whose predecessor of zero is zero. Terms are intrinsically
typed de Bruijn terms over the simple types of `CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc`,
with the constants as term formers; renaming and substitution follow the STLC development. The
terms defined at the end include parallel or, sequential or, the sequential conditional recovered
from the parallel one, and the terms `M_n` (`Tm.parallelOrTest`), of which `M₀` and `M₁` are
Plotkin's terms of Section 4.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.PlotkinPCF

open scoped CslibStlc

/-- **Ground types of PCF.** The ground types are `o`, the type of truth values, and `ι`, the type
of natural numbers. (Plotkin, *LCF considered as a programming language*, Section 2.) -/
inductive Ground where
  /-- The type of truth values. -/
  | o
  /-- The type of natural numbers. -/
  | ι
  deriving DecidableEq, Repr

/-- **Types of PCF.** The simple types over the two ground types `o` and `ι`. -/
abbrev Ty := Stlc.Ty Ground

/-- The ground type `o` of truth values. -/
abbrev Ty.o : Ty := .base .o

/-- The ground type `ι` of natural numbers. -/
abbrev Ty.ι : Ty := .base .ι

/-- **Variables.** Typed de Bruijn variables over the types of PCF: `zero : Var (A :: Γ) A` is the
newest variable, and `succ x : Var (B :: Γ) A` is the variable `x : Var Γ A` of the older
context. -/
abbrev Var := @Stlc.Var Ground

/-- **Terms of PCF with the parallel conditional.** The intrinsically typed terms of `L_PA` of type
`A` in a context `Γ` are the variables, the abstractions and applications of the simply typed
λ-calculus, and the constants: `tt, ff : o`; the numerals `k_n : ι`; `(+1), (-1) : ι → ι`;
`Z : ι → o`; the sequential conditionals `⊃_σ : o → σ → σ → σ` and the parallel conditionals
`:⊃_σ : o → σ → σ → σ` for each ground type `σ`; and `Y_A : (A → A) → A` for each type `A`.
(Plotkin, *LCF considered as a programming language*, Section 2 and the definition of `L_PA` in
Section 4.) -/
inductive Tm : List Ty → Ty → Type where
  /-- A variable. -/
  | var {Γ : List Ty} {A : Ty} : Var Γ A → Tm Γ A
  /-- An abstraction. -/
  | lam {Γ : List Ty} {A B : Ty} : Tm (A :: Γ) B → Tm Γ (A ⇒ B)
  /-- An application. -/
  | app {Γ : List Ty} {A B : Ty} : Tm Γ (A ⇒ B) → Tm Γ A → Tm Γ B
  /-- The truth value `tt`. -/
  | tt {Γ : List Ty} : Tm Γ Ty.o
  /-- The truth value `ff`. -/
  | ff {Γ : List Ty} : Tm Γ Ty.o
  /-- The numeral `k_n`. -/
  | num {Γ : List Ty} (n : ℕ) : Tm Γ Ty.ι
  /-- The successor `(+1)`. -/
  | succ {Γ : List Ty} : Tm Γ (Ty.ι ⇒ Ty.ι)
  /-- The predecessor `(-1)`. -/
  | pred {Γ : List Ty} : Tm Γ (Ty.ι ⇒ Ty.ι)
  /-- The zero test `Z`. -/
  | isZero {Γ : List Ty} : Tm Γ (Ty.ι ⇒ Ty.o)
  /-- The sequential conditional `⊃_σ` at a ground type `σ`. -/
  | cond {Γ : List Ty} (σ : Ground) : Tm Γ (Ty.o ⇒ .base σ ⇒ .base σ ⇒ .base σ)
  /-- The parallel conditional `:⊃_σ` at a ground type `σ`. -/
  | pcond {Γ : List Ty} (σ : Ground) : Tm Γ (Ty.o ⇒ .base σ ⇒ .base σ ⇒ .base σ)
  /-- The fixed-point combinator `Y_A` at a type `A`. -/
  | fix {Γ : List Ty} (A : Ty) : Tm Γ ((A ⇒ A) ⇒ A)

/-- **Renamings.** A renaming from `Γ` to `Δ` sends each variable of `Γ` to a variable of `Δ` of
the same type. -/
abbrev Ren (Γ Δ : List Ty) := Stlc.Ren Γ Δ

/-- **Substitutions.** A substitution from `Γ` to `Δ` sends each variable of `Γ` to a term in `Δ`
of the same type. -/
abbrev Sub (Γ Δ : List Ty) := ∀ {A}, Var Γ A → Tm Δ A

namespace Tm

variable {Γ Δ : List Ty} {A B : Ty}

/-- **Renaming of terms.** Apply a renaming to every variable of a term, lifting it under each
abstraction; constants are unchanged. -/
def rename : {Γ Δ : List Ty} → Ren Γ Δ → {A : Ty} → Tm Γ A → Tm Δ A
  | _, _, ρ, _, .var x => .var (ρ x)
  | _, _, ρ, _, .lam body => .lam (rename (Stlc.Var.lift ρ) body)
  | _, _, ρ, _, .app f a => .app (rename ρ f) (rename ρ a)
  | _, _, _, _, .tt => .tt
  | _, _, _, _, .ff => .ff
  | _, _, _, _, .num n => .num n
  | _, _, _, _, .succ => .succ
  | _, _, _, _, .pred => .pred
  | _, _, _, _, .isZero => .isZero
  | _, _, _, _, .cond σ => .cond σ
  | _, _, _, _, .pcond σ => .pcond σ
  | _, _, _, _, .fix A => .fix A

/-- **Lifting a substitution under a binder.** The new variable `0` is sent to itself, and every
other variable to the weakening of its image. -/
def Sub.lift (σ : Sub Γ Δ) : Sub (A :: Γ) (A :: Δ)
  | _, .zero => .var .zero
  | _, .succ x => rename .succ (σ x)

/-- **Substitution in terms.** Replace every variable of a term by its image under a substitution,
lifting the substitution under each abstraction; constants are unchanged. -/
def subst : {Γ Δ : List Ty} → Sub Γ Δ → {A : Ty} → Tm Γ A → Tm Δ A
  | _, _, σ, _, .var x => σ x
  | _, _, σ, _, .lam body => .lam (subst (Sub.lift σ) body)
  | _, _, σ, _, .app f a => .app (subst σ f) (subst σ a)
  | _, _, _, _, .tt => .tt
  | _, _, _, _, .ff => .ff
  | _, _, _, _, .num n => .num n
  | _, _, _, _, .succ => .succ
  | _, _, _, _, .pred => .pred
  | _, _, _, _, .isZero => .isZero
  | _, _, _, _, .cond σ => .cond σ
  | _, _, _, _, .pcond σ => .pcond σ
  | _, _, _, _, .fix A => .fix A

/-- **Single substitution.** The substitution of `a` for the variable `0`, which shifts every other
variable down by one. -/
def Sub.single (a : Tm Γ A) : Sub (A :: Γ) Γ
  | _, .zero => a
  | _, .succ x => .var x

/-- **Instantiation.** `body.instantiate a` is `[a/x] body`, the substitution of `a` for the bound
variable of `λx. body`. -/
def instantiate (body : Tm (A :: Γ) B) (a : Tm Γ A) : Tm Γ B :=
  subst (Sub.single a) body

/-- **Constants of ground type.** The constants of a ground type `σ`: `tt` and `ff` at `o`, and the
numerals `k_n` at `ι`. They are the possible results of programs. -/
inductive IsGroundConst : {σ : Ground} → Tm [] (.base σ) → Prop
  | tt : IsGroundConst .tt
  | ff : IsGroundConst .ff
  | num (n : ℕ) : IsGroundConst (.num n)

/-- **Terms of PCF.** A term of `L_PA` is a term of Plotkin's PCF (the language `L_A`) when it does
not contain the parallel conditional. -/
def IsSequential : {Γ : List Ty} → {A : Ty} → Tm Γ A → Prop
  | _, _, .lam body => IsSequential body
  | _, _, .app f a => IsSequential f ∧ IsSequential a
  | _, _, .pcond _ => False
  | _, _, _ => True

@[simp] theorem isSequential_rename (ρ : Ren Γ Δ) (t : Tm Γ A) :
    (t.rename ρ).IsSequential ↔ t.IsSequential := by
  induction t generalizing Δ with
  | lam body ih => exact ih _
  | app f a ihf iha => exact and_congr (ihf ρ) (iha ρ)
  | _ => exact Iff.rfl

/-! ### Some terms -/

/-- **The identity** `λx. x` at a type `A`. -/
def idTm {Γ : List Ty} (A : Ty) : Tm Γ (A ⇒ A) := .lam (.var .zero)

/-- **A divergent term** `Ω_A = Y_A (λx. x)`. -/
def omega {Γ : List Ty} (A : Ty) : Tm Γ A := .app (.fix A) (idTm A)

/-- **Parallel or**, `V = λp q. :⊃ p tt q`. (Plotkin, *LCF considered as a programming language*,
Section 4.) -/
def parallelOr {Γ : List Ty} : Tm Γ (Ty.o ⇒ Ty.o ⇒ Ty.o) :=
  .lam (.lam (.app (.app (.app (.pcond .o) (.var (.succ .zero))) .tt) (.var .zero)))

/-- **Sequential or**, `λp q. ⊃ p tt q`, which evaluates its first argument first. -/
def sequentialOr {Γ : List Ty} : Tm Γ (Ty.o ⇒ Ty.o ⇒ Ty.o) :=
  .lam (.lam (.app (.app (.app (.cond .o) (.var (.succ .zero))) .tt) (.var .zero)))

/-- **The sequential conditional from the parallel one**:
`λp a b. :⊃ p (:⊃ p a Ω) (:⊃ p Ω b)`. (Plotkin, *LCF considered as a programming language*,
Section 4.) -/
def condOfPcond {Γ : List Ty} (σ : Ground) :
    Tm Γ (Ty.o ⇒ .base σ ⇒ .base σ ⇒ .base σ) :=
  .lam (.lam (.lam
    (.app (.app (.app (.pcond σ) (.var (.succ (.succ .zero))))
      (.app (.app (.app (.pcond σ) (.var (.succ (.succ .zero)))) (.var (.succ .zero)))
        (omega _)))
      (.app (.app (.app (.pcond σ) (.var (.succ (.succ .zero)))) (omega _)) (.var .zero)))))

/-- **The terms $M_n$ of Plotkin's counterexample.** For a natural number $n$, `parallelOrTest n`
is the closed term $M_n$ of type $(o \to o \to o) \to \iota$ given by

$$
M_n = \lambda a.\ \mathrm{if}\ a\,\mathit{tt}\,\Omega_o
\ \mathrm{then}\ \bigl(\mathrm{if}\ a\,\Omega_o\,\mathit{tt}
\ \mathrm{then}\ (\mathrm{if}\ a\,\mathit{ff}\,\mathit{ff}\ \mathrm{then}\ \Omega_\iota
\ \mathrm{else}\ k_n)\ \mathrm{else}\ \Omega_\iota\bigr)\ \mathrm{else}\ \Omega_\iota,
$$

where $\mathrm{if}\ L\ \mathrm{then}\ M\ \mathrm{else}\ N$ is ${\supset_\iota}\,L\,M\,N$, with the
sequential conditional $\supset_\iota$ (`cond .ι`), $k_n$ is the numeral of $n$, and
$\Omega_\sigma = Y_\sigma\,(\lambda x.\,x)$ (`omega`). Plotkin's terms $M_0$ and $M_1$ are
`parallelOrTest 0` and `parallelOrTest 1`. Plotkin defines $M_0$ and $M_1$ (Fig. 5); the family
for every $n$ is defined here.

Source: G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer
Science* 5(3):223–255, 1977, <https://homepages.inf.ed.ac.uk/gdp/publications/LCF.pdf>,
Section 4: the terms $M_0, M_1$ of Fig. 5. -/
def parallelOrTest (n : ℕ) : Tm [] ((Ty.o ⇒ Ty.o ⇒ Ty.o) ⇒ Ty.ι) :=
  .lam
    (.app (.app (.app (.cond .ι) (.app (.app (.var .zero) .tt) (omega Ty.o)))
      (.app (.app (.app (.cond .ι) (.app (.app (.var .zero) (omega Ty.o)) .tt))
        (.app (.app (.app (.cond .ι) (.app (.app (.var .zero) .ff) .ff)) (omega Ty.ι))
          (.num n)))
        (omega Ty.ι)))
      (omega Ty.ι))

theorem parallelOrTest_isSequential (n : ℕ) : (parallelOrTest n).IsSequential := by
  trivial

end Tm

end Cslib.Languages.LambdaCalculus.PlotkinPCF
