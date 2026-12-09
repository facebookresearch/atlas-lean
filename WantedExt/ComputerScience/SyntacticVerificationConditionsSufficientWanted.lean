/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.IMP.SyntacticVCG

public section

universe u v w

namespace Cslib.IMP.SyntacticVCG

open FirstOrder FirstOrder.Language

/-- **Unannotated while commands.** For a first-order language `L` and a type `Var` of program
variables: an assignment stores a variable and an `L`-term over `Var`; a conditional has an
`L`-formula over `Var` as its guard and two branches; a while loop has a formula as its guard
and a body, with no invariant; a sequence composes two commands. These are the commands obtained
from `AnnotatedCmd` by erasing annotations. There is no skip or empty sequence. -/
inductive Cmd (L : Language.{u, v}) (Var : Type w) where
  | assign (name : Var) (value : L.Term Var)
  | ite (guard : L.Formula Var) (thenBranch elseBranch : Cmd L Var)
  | whileLoop (guard : L.Formula Var) (body : Cmd L Var)
  | seq (first second : Cmd L Var)

/-- **Erasing annotations.** The unannotated command underlying a properly annotated command:
assignments, guards and bodies are kept; loop invariants and sequence assertions are dropped;
each appended command becomes a binary sequence. -/
def erase {L : Language.{u, v}} {Var : Type w} : {b : Bool} → AnnotatedCmd L Var b → Cmd L Var
  | _, .assign name value => .assign name value
  | _, .ite guard thenBranch elseBranch => .ite guard (erase thenBranch) (erase elseBranch)
  | _, .whileLoop guard _ body => .whileLoop guard (erase body)
  | _, .seqAssign first name value => .seq (erase first) (.assign name value)
  | _, .seq first _ last => .seq (erase first) (erase last)

/-- **Derivability in Hoare logic over an assertion proof system.** Let `T` map each formula of a
first-order language `L` over `Var` to the proposition that it is provable in the assertion proof
system. Derivability of triples `{P} c {Q}` over unannotated commands is the least relation closed
under: the assignment axiom `{Q[E/V]} V := E {Q}` with capture-avoiding substitution; sequencing,
which combines `{P} c₁ {R}` and `{R} c₂ {Q}` to derive `{P} c₁; c₂ {Q}`; the conditional rule,
which combines `{P ∧ S} c₁ {Q}` and `{P ∧ ¬S} c₂ {Q}` to derive `{P} if S then c₁ else c₂ {Q}`;
the while rule from `{R ∧ S} body {R}` to `{R} while S do body {R ∧ ¬S}`; precondition
strengthening, from `T (P ⇒ P')` and `{P'} c {Q}` to `{P} c {Q}`; and postcondition weakening,
from `{P} c {Q'}` and `T (Q' ⇒ Q)` to `{P} c {Q}`. The consequence step is split into these two
separate rules, following Gordon, so the assignment case needs only precondition strengthening
and no reflexivity hypothesis on `T` is required.
See Mike Gordon, *Background reading on Hoare Logic*, §3.5,
<https://www.cl.cam.ac.uk/archive/mjcg/HL/Notes/Notes.pdf>. -/
inductive HoareDerivable {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]
    (T : L.Formula Var → Prop) : L.Formula Var → Cmd L Var → L.Formula Var → Prop where
  | assign (Q : L.Formula Var) (V : Var) (E : L.Term Var) :
      HoareDerivable T (Q.subst (Function.update Term.var V E)) (.assign V E) Q
  | seq {P R Q : L.Formula Var} {c₁ c₂ : Cmd L Var}
      (h₁ : HoareDerivable T P c₁ R) (h₂ : HoareDerivable T R c₂ Q) :
      HoareDerivable T P (.seq c₁ c₂) Q
  | ite {P Q : L.Formula Var} {S : L.Formula Var} {c₁ c₂ : Cmd L Var}
      (h₁ : HoareDerivable T (P ⊓ S) c₁ Q)
      (h₂ : HoareDerivable T (P ⊓ S.not) c₂ Q) :
      HoareDerivable T P (.ite S c₁ c₂) Q
  | whileLoop {R S : L.Formula Var} {body : Cmd L Var}
      (h : HoareDerivable T (R ⊓ S) body R) :
      HoareDerivable T R (.whileLoop S body) (R ⊓ S.not)
  | strengthen {P P' Q : L.Formula Var} {c : Cmd L Var}
      (hP : T (P.imp P')) (h : HoareDerivable T P' c Q) :
      HoareDerivable T P c Q
  | weaken {P Q Q' : L.Formula Var} {c : Cmd L Var}
      (h : HoareDerivable T P c Q') (hQ : T (Q'.imp Q)) :
      HoareDerivable T P c Q

/-- **Syntactic verification conditions are sufficient.** Let `{P} C {Q}` be a properly annotated
specification with `C : AnnotatedCmd L Var b`, let `erase C` be `C` with its annotations removed,
and let `T` be a proof system for the assertion language, as a provability predicate on formulas.
If every syntactic verification condition in `conditions P C Q` is provable in `T`, then
`{P} erase C {Q}` is derivable in the Hoare logic over `T`, which uses Gordon's separate
precondition-strengthening and postcondition-weakening rules. Decidable equality on `Var` is
required by `conditions` and by the substitution in the assignment axiom. Only sufficiency is
stated: the converse fails in general, and the semantic reading of the derivation via soundness
of Hoare logic is an application of the soundness theorem, not claimed here.

Sources: M. Gordon, *Background reading on Hoare Logic*, University of Cambridge Computer
Laboratory, 2016, §3.5 (the theorem, proved by induction on the command, and the non-necessity
example), <https://www.cl.cam.ac.uk/archive/mjcg/HL/Notes/Notes.pdf>;
S. A. Cook, "Soundness and completeness of an axiom system for program verification",
*SIAM Journal on Computing* 7(1):70–90, 1978, §5,
<http://www.cs.utoronto.ca/~sacook/homepage/soundness.pdf>, for the semantic reading only. -/
theorem_wanted conditions_sufficient {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]
    (T : L.Formula Var → Prop) (P Q : L.Formula Var) {b : Bool} (C : AnnotatedCmd L Var b) :
    (∀ φ ∈ conditions P C Q, T φ) → HoareDerivable T P (erase C) Q

end Cslib.IMP.SyntacticVCG
