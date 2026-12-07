/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LambdaCalculus.SystemF.Typing
public import CSLibExt.Logics.Propositional.SecondOrderIntuitionistic

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.SystemF

open Cslib.Logic.QuantifiedPL (Formula Derives)

/-- Read type variables as propositions, arrows as implications, and type binders as universals. -/
def Ty.toFormula {n : Nat} : Ty n → Formula n
  | .var i => .var i
  | .arr A B => .imp A.toFormula B.toFormula
  | .all C => .all C.toFormula

/-- The set of declared types, forgetting term-variable identities, order, and repetitions. -/
def ctxHyps {n m : Nat} (Γ : Ctx n m) : Finset (Formula n) :=
  Finset.univ.image (fun i => (Γ i).toFormula)

/-- Formulas built only from propositional variables, implication, and universal quantification. -/
def IsArrowAll {n : Nat} : Formula n → Prop
  | .var _ => True
  | .imp P Q => IsArrowAll P ∧ IsArrowAll Q
  | .all P => IsArrowAll P
  | .falsum | .and _ _ | .or _ _ | .ex _ => False

/-- A certificate of derivability using only the assumption, implication, and universal rules of
`Derives`, with all hypotheses and universal instances in the arrow–universal fragment.
Since `Derives` is proposition-valued, this certifies that its sequent admits a fragment derivation;
it does not distinguish proof trees having the same sequent. -/
inductive FragmentCertificate : {n : Nat} → {Δ : Finset (Formula n)} →
    {P : Formula n} → Derives Δ P → Prop where
  | ax {n : Nat} {Δ : Finset (Formula n)} {P : Formula n}
      (hΔ : ∀ Q ∈ Δ, IsArrowAll Q) (h : P ∈ Δ) :
      FragmentCertificate (Derives.ax h)
  | impI {n : Nat} {Δ : Finset (Formula n)} {P Q : Formula n}
      {d : Derives (insert P Δ) Q} :
      IsArrowAll P → FragmentCertificate d → FragmentCertificate (Derives.impI d)
  | impE {n : Nat} {Δ : Finset (Formula n)} {P Q : Formula n}
      {d : Derives Δ (.imp P Q)} {e : Derives Δ P} :
      FragmentCertificate d → FragmentCertificate e → FragmentCertificate (Derives.impE d e)
  | allI {n : Nat} {Δ : Finset (Formula n)} {P : Formula (n + 1)}
      {d : Derives (Δ.image (Formula.rename Fin.succ)) P} :
      FragmentCertificate d → FragmentCertificate (Derives.allI d)
  | allE {n : Nat} {Δ : Finset (Formula n)} {P : Formula (n + 1)}
      {d : Derives Δ (.all P)} (Q : Formula n) :
      IsArrowAll Q → FragmentCertificate d → FragmentCertificate (Derives.allE Q d)

/-- **Curry–Howard correspondence for second-order propositional logic.** System F types are
exactly the arrow–universal formulas. For every scoped context and type, some Church-style term
has that type precisely when its formula is derivable from the set of context formulas using
only the arrow–universal fragment of second-order intuitionistic natural deduction.

Type abstraction corresponds to universal introduction in a scope fresh for the hypotheses;
type application corresponds to universal elimination with capture-avoiding instantiation.
The type argument is arbitrary, including universally quantified types (impredicativity).
Contexts may be empty or contain repeated types; no bijection of raw terms and proof trees is
asserted.

Source: M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*,
May 1998, §12.3, Definitions 12.3.1–12.3.2 and Theorem 12.3.5. -/
theorem_wanted curry_howard {n m : Nat} (Γ : Ctx n m) :
    (∀ P : Formula n, IsArrowAll P ↔ ∃! A : Ty n, A.toFormula = P) ∧
    (∀ A : Ty n, (∃ t : Tm n m, Typing Γ t A) ↔
      ∃ d : Derives (ctxHyps Γ) A.toFormula, FragmentCertificate d) ∧
    (∀ C : Ty (n + 1),
      ctxHyps (fun i => (Γ i).rename Fin.succ) =
        (ctxHyps Γ).image (Formula.rename Fin.succ) ∧
      ((∃ b : Tm (n + 1) m, Typing Γ (.tabs b) (.all C)) ↔
        ∃ d : Derives ((ctxHyps Γ).image (Formula.rename Fin.succ)) C.toFormula,
          FragmentCertificate d ∧ FragmentCertificate (Derives.allI d))) ∧
    (∀ (C : Ty (n + 1)) (A : Ty n),
      (C.instantiate A).toFormula = C.toFormula.instantiate A.toFormula ∧
      ((∃ f : Tm n m, Typing Γ f (.all C) ∧ Typing Γ (.tapp f A) (C.instantiate A)) ↔
        ∃ d : Derives (ctxHyps Γ) (.all C.toFormula),
          FragmentCertificate d ∧ FragmentCertificate (Derives.allE A.toFormula d)))

end Cslib.Languages.LambdaCalculus.SystemF
