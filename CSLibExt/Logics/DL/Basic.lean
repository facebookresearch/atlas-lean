/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation
public import Mathlib.Basic.Real.Basic

/-!
# Differential dynamic logic (dL): syntax and discrete semantics

Syntax of differential dynamic logic: real-valued states and a
rational-coefficient polynomial term fragment, then hybrid programs and
formulas by simultaneous induction. The program and formula grammars follow
Platzer, _Overview of Logical Foundations of Cyber-Physical Systems_
(arXiv:1910.11232, Defs 1 and 3), plus the nondeterministic assignment
`x := *` used in KeYmaera X; the polynomial-terms remark after Def 1
motivates the term fragment (the overview gives no term grammar). The
ODE program construct is raw syntax here: an equation system is a list
of variable-term pairs, so empty systems and systems giving two
equations to one variable are representable, and dL well-formedness
(each variable bound at most once) is not enforced. Its meaning is a
parameter `Evolution` that a continuous semantics defined elsewhere
would instantiate. Everything discrete is interpreted directly, following Defs 2
and 4 (with `x := *` choosing any real value): assignments (deterministic
and nondeterministic), tests, choice, sequencing, loops, first order real
arithmetic over states, boxes and diamonds.

Main results: box/diamond duality, as a satisfaction identity
(`sat_dia_iff_not_box_not`) and as a valid formula (`valid_dual`), the Fig. 2
axiom for the diamond.
-/

@[expose] public section

namespace Cslib
namespace DL

universe u

/-- **States.** A state assigns a real value to every variable. -/
abbrev State (V : Type u) := V → ℝ

/-- **Terms.** The rational-coefficient polynomial fragment implemented here:
variables, rational constants, sums and products over variables `V`
(arXiv:1910.11232, polynomial-terms remark after Def 1; the overview gives
no separate term grammar). -/
inductive Term (V : Type u) where
  | var (x : V) : Term V
  | const (c : ℚ) : Term V
  | add (e f : Term V) : Term V
  | mul (e f : Term V) : Term V

/-- **Term evaluation.** The real value of a term in a state. -/
def Term.eval {V : Type u} (s : State V) : Term V → ℝ
  | .var x => s x
  | .const c => (c : ℝ)
  | .add e f => e.eval s + f.eval s
  | .mul e f => e.eval s * f.eval s

mutual
/-- **Formulas.** The formulas of dL over variables `V`: comparisons of terms,
propositional connectives, real quantifiers over state variables, and the box
$[\alpha]P$ and diamond $\langle\alpha\rangle P$ modalities over a hybrid
program $\alpha$ (arXiv:1910.11232, Def 3). Formulas and programs are defined
by simultaneous induction. -/
inductive Formula (V : Type u) where
  | eq (e f : Term V) : Formula V
  | ge (e f : Term V) : Formula V
  | not (P : Formula V) : Formula V
  | and (P Q : Formula V) : Formula V
  | or (P Q : Formula V) : Formula V
  | imp (P Q : Formula V) : Formula V
  | all (x : V) (P : Formula V) : Formula V
  | ex (x : V) (P : Formula V) : Formula V
  | box (α : Program V) (P : Formula V) : Formula V
  | dia (α : Program V) (P : Formula V) : Formula V

/-- **Hybrid programs.** The hybrid programs of dL over variables `V` are
discrete assignments $x := e$, nondeterministic assignments $x := *$ (a
standard extension beyond Def 1, as used in KeYmaera X), tests $?Q$,
differential equations with evolution domains, nondeterministic choice,
sequential composition, and repetition (arXiv:1910.11232, Def 1). This
is raw syntax: the equation list of an ODE program may be empty or name
a variable more than once; dL well-formedness is not enforced. -/
inductive Program (V : Type u) where
  | assign (x : V) (e : Term V) : Program V
  | assignAny (x : V) : Program V
  | test (Q : Formula V) : Program V
  | ode (sys : List (V × Term V)) (dom : Formula V) : Program V
  | choice (α β : Program V) : Program V
  | seq (α β : Program V) : Program V
  | loop (α : Program V) : Program V
end

/-- **Bi-implication.** The defined connective $P \leftrightarrow Q$
(arXiv:1910.11232, Def 3 remark). -/
def Formula.iff {V : Type u} (P Q : Formula V) : Formula V :=
  .and (.imp P Q) (.imp Q P)

/-- **Evolution relation parameter.** The meaning of an ODE program: given the
equation system and the set of states satisfying the evolution domain, a
relation between start and end states. A continuous semantics defined
elsewhere instantiates `Evolution`. Only the `ode` case of `ProgRel`
calls this parameter directly. -/
abbrev Evolution (V : Type u) :=
  List (V × Term V) → Set (State V) → State V → State V → Prop

mutual
/-- **Transition relation.** The transition relation of a hybrid program. The
discrete clauses follow Def 2 of arXiv:1910.11232, with the KeYmaera X
nondeterministic assignment extension: assignment updates the state at the
assigned variable; nondeterministic assignment updates it to an arbitrary real;
a test passes only in states satisfying the test formula; loops are the
reflexive-transitive closure. ODE transitions use the supplied relation `ev`
applied to the system and the set of states satisfying the domain formula. -/
def ProgRel {V : Type u} [DecidableEq V] (ev : Evolution V) :
    Program V → State V → State V → Prop
  | .assign x e, s, t => t = Function.update s x (e.eval s)
  | .assignAny x, s, t => ∃ r : ℝ, t = Function.update s x r
  | .test Q, s, t => t = s ∧ Sat ev Q s
  | .ode sys Q, s, t => ev sys {u | Sat ev Q u} s t
  | .choice α β, s, t => ProgRel ev α s t ∨ ProgRel ev β s t
  | .seq α β, s, t => ∃ u, ProgRel ev α s u ∧ ProgRel ev β u t
  | .loop α, s, t => Relation.ReflTransGen (ProgRel ev α) s t

/-- **Satisfaction.** Truth of a dL formula at a state, for a chosen evolution
relation `ev` (arXiv:1910.11232, Def 4): comparisons evaluate their terms; the
quantifiers range over real values of the quantified variable; $[\alpha]P$
holds when $P$ holds at every $\alpha$-successor, and
$\langle\alpha\rangle P$ when some $\alpha$-successor satisfies $P$. -/
def Sat {V : Type u} [DecidableEq V] (ev : Evolution V) :
    Formula V → State V → Prop
  | .eq e f, s => e.eval s = f.eval s
  | .ge e f, s => f.eval s ≤ e.eval s
  | .not P, s => ¬ Sat ev P s
  | .and P Q, s => Sat ev P s ∧ Sat ev Q s
  | .or P Q, s => Sat ev P s ∨ Sat ev Q s
  | .imp P Q, s => Sat ev P s → Sat ev Q s
  | .all x P, s => ∀ r : ℝ, Sat ev P (Function.update s x r)
  | .ex x P, s => ∃ r : ℝ, Sat ev P (Function.update s x r)
  | .box α P, s => ∀ t, ProgRel ev α s t → Sat ev P t
  | .dia α P, s => ∃ t, ProgRel ev α s t ∧ Sat ev P t
end

/-- **Validity.** A formula is valid (for `ev`) when it holds at every state. -/
def Valid {V : Type u} [DecidableEq V] (ev : Evolution V) (P : Formula V) : Prop :=
  ∀ s, Sat ev P s

/-- **Box/diamond duality.** $\langle\alpha\rangle P$ holds at a state iff
$\neg[\alpha]\neg P$ does (arXiv:1910.11232, Fig. 2). -/
theorem sat_dia_iff_not_box_not {V : Type u} [DecidableEq V] (ev : Evolution V)
    (α : Program V) (P : Formula V) (s : State V) :
    Sat ev (.dia α P) s ↔ Sat ev (.not (.box α (.not P))) s := by
  simp only [Sat]
  constructor
  · rintro ⟨t, hRt, hPt⟩ hAll
    exact hAll t hRt hPt
  · intro h
    by_contra hEx
    apply h
    intro t hRt hPt
    exact hEx ⟨t, hRt, hPt⟩

/-- **Duality as a valid formula.** The diamond axiom of Fig. 2 is valid:
$\langle\alpha\rangle P \leftrightarrow \neg[\alpha]\neg P$ at every state. -/
theorem valid_dual {V : Type u} [DecidableEq V] (ev : Evolution V)
    (α : Program V) (P : Formula V) :
    Valid ev (.iff (.dia α P) (.not (.box α (.not P)))) := by
  intro s
  have h := sat_dia_iff_not_box_not ev α P s
  simp only [Formula.iff, Sat] at h ⊢
  exact ⟨h.mp, h.mpr⟩

end DL
end Cslib
