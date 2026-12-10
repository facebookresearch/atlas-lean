/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Finite.Defs

/-!
# Intuitionistic modal formulas

The language `L` of intuitionistic modal logic over a countably infinite set of
propositional letters, with primitive conjunction, disjunction, implication, box and
diamond, together with its diamond-free fragment `L_□`.
-/

@[expose] public section

namespace WantedExt.Logic.IntuitionisticModalFormulasWanted

universe u

/-- **Intuitionistic modal syntax.** A characterized presentation of the free modal
language over atoms `Atom`: a carrier type `Formula` with the seven free constructors
(atoms, falsity, conjunction, disjunction, implication, box, diamond), pinned down up to
unique isomorphism by initiality (`initial`: every algebra of the same signature admits
a unique homomorphism out of `Formula`). The two abbreviations (`neg`, `top`), the
primitivity of diamond (`dia_primitive`), and the diamond-free predicate (`diamondFree`
with its per-constructor characterization) are part of the same package. -/
structure IntuitionisticModalSyntax (Atom : Type u) where
  /-- The type of formulas. -/
  Formula : Type u
  /-- Propositional letters. -/
  atom : Atom → Formula
  /-- Falsity. -/
  falsum : Formula
  /-- Primitive conjunction. -/
  and : Formula → Formula → Formula
  /-- Primitive disjunction. -/
  or : Formula → Formula → Formula
  /-- Primitive implication. -/
  imp : Formula → Formula → Formula
  /-- Primitive necessity. -/
  box : Formula → Formula
  /-- Primitive possibility. -/
  dia : Formula → Formula
  /-- Freeness: `Formula` is initial among algebras of this signature. -/
  initial : ∀ (T : Type u) (aT : Atom → T) (fT : T)
      (andT orT impT : T → T → T) (boxT diaT : T → T),
      ∃! (f : Formula → T),
        (∀ p, f (atom p) = aT p) ∧
        f falsum = fT ∧
        (∀ φ ψ, f (and φ ψ) = andT (f φ) (f ψ)) ∧
        (∀ φ ψ, f (or φ ψ) = orT (f φ) (f ψ)) ∧
        (∀ φ ψ, f (imp φ ψ) = impT (f φ) (f ψ)) ∧
        (∀ φ, f (box φ) = boxT (f φ)) ∧
        ∀ φ, f (dia φ) = diaT (f φ)
  /-- Negation abbreviation. -/
  neg : Formula → Formula
  /-- `¬φ` is `φ → ⊥`. -/
  neg_eq : ∀ φ, neg φ = imp φ falsum
  /-- Truth abbreviation. -/
  top : Formula
  /-- `⊤` is `¬⊥`. -/
  top_eq : top = neg falsum
  /-- Diamond is primitive, never the defined formula `¬□¬φ`. -/
  dia_primitive : ∀ φ, dia φ ≠ neg (box (neg φ))
  /-- The diamond-free predicate. -/
  diamondFree : Formula → Prop
  /-- Atoms are diamond-free. -/
  diamondFree_atom : ∀ p, diamondFree (atom p)
  /-- Falsity is diamond-free. -/
  diamondFree_falsum : diamondFree falsum
  /-- Conjunction case. -/
  diamondFree_and : ∀ φ ψ, diamondFree (and φ ψ) ↔ diamondFree φ ∧ diamondFree ψ
  /-- Disjunction case. -/
  diamondFree_or : ∀ φ ψ, diamondFree (or φ ψ) ↔ diamondFree φ ∧ diamondFree ψ
  /-- Implication case. -/
  diamondFree_imp : ∀ φ ψ, diamondFree (imp φ ψ) ↔ diamondFree φ ∧ diamondFree ψ
  /-- Box case. -/
  diamondFree_box : ∀ φ, diamondFree (box φ) ↔ diamondFree φ
  /-- Diamond case: never diamond-free. -/
  diamondFree_dia : ∀ φ, ¬ diamondFree (dia φ)

/-- **The diamond-free sublanguage `L_□`.** The formulas satisfying `diamondFree`,
as a subtype; its constructors below are the same primitives of `L`, restricted. -/
def BoxFormula {Atom : Type u} (S : IntuitionisticModalSyntax Atom) :=
  { φ : S.Formula // S.diamondFree φ }

/-- Atoms in `L_□`. -/
def boxFormulaAtom {Atom : Type u} (S : IntuitionisticModalSyntax Atom) (p : Atom) :
    BoxFormula S :=
  ⟨S.atom p, S.diamondFree_atom p⟩

/-- Falsity in `L_□`. -/
def boxFormulaFalsum {Atom : Type u} (S : IntuitionisticModalSyntax Atom) : BoxFormula S :=
  ⟨S.falsum, S.diamondFree_falsum⟩

/-- Primitive conjunction in `L_□` (the same `and`). -/
def boxFormulaAnd {Atom : Type u} (S : IntuitionisticModalSyntax Atom)
    (φ ψ : BoxFormula S) : BoxFormula S :=
  ⟨S.and φ.1 ψ.1, (S.diamondFree_and φ.1 ψ.1).mpr ⟨φ.2, ψ.2⟩⟩

/-- Primitive disjunction in `L_□` (the same `or`). -/
def boxFormulaOr {Atom : Type u} (S : IntuitionisticModalSyntax Atom)
    (φ ψ : BoxFormula S) : BoxFormula S :=
  ⟨S.or φ.1 ψ.1, (S.diamondFree_or φ.1 ψ.1).mpr ⟨φ.2, ψ.2⟩⟩

/-- Primitive implication in `L_□` (the same `imp`). -/
def boxFormulaImp {Atom : Type u} (S : IntuitionisticModalSyntax Atom)
    (φ ψ : BoxFormula S) : BoxFormula S :=
  ⟨S.imp φ.1 ψ.1, (S.diamondFree_imp φ.1 ψ.1).mpr ⟨φ.2, ψ.2⟩⟩

/-- Primitive box in `L_□` (the same `box`); there is no diamond constructor. -/
def boxFormulaBox {Atom : Type u} (S : IntuitionisticModalSyntax Atom)
    (φ : BoxFormula S) : BoxFormula S :=
  ⟨S.box φ.1, (S.diamondFree_box φ.1).mpr φ.2⟩

/-- Inclusion of `L_□` into `L`. -/
def boxFormulaVal {Atom : Type u} (S : IntuitionisticModalSyntax Atom) :
    BoxFormula S → S.Formula := Subtype.val

/-- **Intuitionistic modal formulas.** Over a countably infinite atom type, the free
syntax of intuitionistic modal logic: falsity with primitive conjunction, disjunction,
implication, box and diamond (`IntuitionisticModalSyntax`, pinned down by initiality).
Negation `¬φ` is `φ → ⊥` and `⊤` is `¬⊥`. Both modalities are primitive: `◇φ` is a
constructor, never the defined formula `¬□¬φ`. The diamond-free fragment `L_□`
(`BoxFormula`) is the subgrammar without `◇`, with the same primitive Boolean
connectives and box.

Source: J. de Groot, I. Shillito and R. Clouston, *Semantical Analysis of Intuitionistic
Modal Logics between CK and IK*, LICS 2025, §III (grammar and abbreviations) and §VII
(diamond-free fragment), https://doi.org/10.1109/LICS65433.2025.00020;
arXiv:2408.00262v3, PDF pp. 3 and 9, https://arxiv.org/pdf/2408.00262v3. -/
public def_wanted intuitionisticModalFormulas (Atom : Type u)
    [Countable Atom] [Infinite Atom] : IntuitionisticModalSyntax Atom

end WantedExt.Logic.IntuitionisticModalFormulasWanted
