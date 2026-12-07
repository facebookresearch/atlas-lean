/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.FirstOrder.Arithmetic
public import CSLibExt.Logics.FirstOrder.NaturalDeduction
public import Mathlib.Computability.PartrecCode

@[expose] public section

namespace Cslib.Logic.FOL.Arithmetic.ProvablyTotal

open FirstOrder FirstOrder.Language Nat.Partrec

/-- Primitive recursive programs are the codes built without unbounded minimization. -/
def IsPrimitive : Code → Prop
  | .zero | .succ | .left | .right => True
  | .pair f g | .comp f g | .prec f g => IsPrimitive f ∧ IsPrimitive g
  | .rfind' _ => False

/-- Arithmetic symbols, pairing, and a distinct name for each primitive recursive program. -/
inductive Functions : ℕ → Type
  | arithmetic {n : ℕ} (f : ArithmeticFunctions n) : Functions n
  | pairing : Functions 2
  | program (c : Code) (h : IsPrimitive c) : Functions 1

/-- The language with names for primitive recursive algorithms. -/
def language : FirstOrder.Language where
  Functions := Functions
  Relations := fun _ => Empty

/-- The inclusion of the original arithmetic language. -/
def inclusion : ArithmeticLanguage →ᴸ language where
  onFunction := fun _ f => Functions.arithmetic f
  onRelation := fun _ r => r.elim

/-- The zero term in the extended language. -/
def zero {α : Type*} : language.Term α := .func (.arithmetic .zero) Fin.elim0

/-- Successor in the extended language. -/
def succ {α : Type*} (x : language.Term α) : language.Term α :=
  .func (.arithmetic .succ) ![x]

/-- Addition in the extended language. -/
def add {α : Type*} (x y : language.Term α) : language.Term α :=
  .func (.arithmetic .add) ![x, y]

/-- Multiplication in the extended language. -/
def mul {α : Type*} (x y : language.Term α) : language.Term α :=
  .func (.arithmetic .mul) ![x, y]

/-- Primitive recursive pairing, with the defining equations of `Nat.pair`. -/
def pair {α : Type*} (x y : language.Term α) : language.Term α :=
  .func .pairing ![x, y]

/-- Application of a named primitive recursive program. -/
def apply {α : Type*} (c : Code) (h : IsPrimitive c) (x : language.Term α) :
    language.Term α := .func (.program c h) ![x]

/-- Universal closure of a formula with finitely many free variables. -/
def close {n : ℕ} (φ : language.Formula (Fin n)) : language.Sentence :=
  (BoundedFormula.relabel (Sum.inr : Fin n → Empty ⊕ Fin n) φ).alls

/-- Universal closure of an equation. -/
def equation {n : ℕ} (s t : language.Term (Fin n)) : language.Sentence :=
  close (s.equal t)

/-- Strict order expressed in the arithmetic language: `x < y` iff `∃z, y = x + S z`. -/
def less {α : Type*} (x y : language.Term α) : language.Formula α :=
  (BoundedFormula.equal (y.relabel Sum.inl)
    (add (x.relabel Sum.inl) (succ (.var (Sum.inr 0))))).ex

/-- The defining equations for pairing and the primitive recursive program constructors. -/
inductive DefiningEquation : language.Sentence → Prop
  | pairing : DefiningEquation (close (n := 2)
      (((less (.var 0) (.var 1)).imp
        ((pair (.var 0) (.var 1)).equal (add (mul (.var 1) (.var 1)) (.var 0)))) ⊓
      (((less (.var 0) (.var 1)).not).imp
        ((pair (.var 0) (.var 1)).equal
          (add (add (mul (.var 0) (.var 0)) (.var 0)) (.var 1))))))
  | left : DefiningEquation (equation (n := 2)
      (apply .left trivial (pair (.var 0) (.var 1))) (.var 0))
  | right : DefiningEquation (equation (n := 2)
      (apply .right trivial (pair (.var 0) (.var 1))) (.var 1))
  | zero : DefiningEquation (equation (n := 1) (apply .zero trivial (.var 0)) zero)
  | succ : DefiningEquation (equation (n := 1)
      (apply .succ trivial (.var 0)) (succ (.var 0)))
  | pair (f g : Code) (hf : IsPrimitive f) (hg : IsPrimitive g) :
      DefiningEquation (equation (n := 1) (apply (.pair f g) ⟨hf, hg⟩ (.var 0))
        (pair (apply f hf (.var 0)) (apply g hg (.var 0))))
  | comp (f g : Code) (hf : IsPrimitive f) (hg : IsPrimitive g) :
      DefiningEquation (equation (n := 1) (apply (.comp f g) ⟨hf, hg⟩ (.var 0))
        (apply f hf (apply g hg (.var 0))))
  | prec_zero (f g : Code) (hf : IsPrimitive f) (hg : IsPrimitive g) :
      DefiningEquation (equation (n := 1)
        (apply (.prec f g) ⟨hf, hg⟩ (pair (.var 0) zero)) (apply f hf (.var 0)))
  | prec_succ (f g : Code) (hf : IsPrimitive f) (hg : IsPrimitive g) :
      DefiningEquation (equation (n := 2)
        (apply (.prec f g) ⟨hf, hg⟩ (pair (.var 0) (succ (.var 1))))
        (apply g hg (pair (.var 0) (pair (.var 1)
          (apply (.prec f g) ⟨hf, hg⟩ (pair (.var 0) (.var 1)))))))

/-- Induction for formulas in the extended language, with any finite list of parameters. -/
def extendedInduction {k : ℕ} (φ : language.BoundedFormula (Fin k) 1) :
    language.Sentence :=
  (((instantiate zero φ).relabel (Sum.inr : Fin k → Empty ⊕ Fin k)).imp
    ((((φ.imp (substBoundFormula (succ (.var (Sum.inr 0))) φ)).all).relabel
      (Sum.inr : Fin k → Empty ⊕ Fin k)).imp
      (φ.all.relabel (Sum.inr : Fin k → Empty ⊕ Fin k)))).alls

/-- PA with primitive recursive defining equations and induction in the extended language. -/
def theory : language.Theory :=
  inclusion.onTheory PATheory ∪ {φ | DefiningEquation φ} ∪
    ⋃ k : ℕ, Set.range (extendedInduction (k := k))

/-- Syntactic provability of a sentence, using infinitely many eigenvariables. -/
def proves {L : FirstOrder.Language} (T : L.Theory) (φ : L.Sentence) : Prop :=
  Provable (Formula.relabel (Empty.elim : Empty → ℕ) '' T)
    (Formula.relabel (Empty.elim : Empty → ℕ) φ)

/-- Packing a finite tuple by iterated primitive recursive pairing, ending in zero. -/
def pack : (k : ℕ) → (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, xs => Nat.pair (xs 0) (pack k (fun i => xs i.succ))

/-- The term for the same tuple packing. -/
def packTerm {α : Type*} : (k : ℕ) → (Fin k → language.Term α) → language.Term α
  | 0, _ => zero
  | k + 1, xs => pair (xs 0) (packTerm k (fun i => xs i.succ))

/-- The sentence `∀x₁ … xₖ, ∃y, c(⟨x⃗,y⟩) = 0`; `y` is the innermost bound variable. -/
def termination (k : ℕ) (c : Code) (hc : IsPrimitive c) : language.Sentence :=
  ((BoundedFormula.equal
    (apply c hc (pair (packTerm k (fun i => .var (Sum.inr i.castSucc)))
      (.var (Sum.inr (Fin.last k))))) zero).ex).alls

/-- **Provably total functions of Peano arithmetic.** Construct the predicate on partial
functions of every finite arity, together with conservativity of the extension of `PATheory`
by names and defining equations for primitive recursive programs. A partial recursive function
is provably total precisely when some primitive recursive algorithm `t`, represented by `c`,
computes it in Kleene normal form and PA in this extension proves `∀x⃗ ∃y, t(x⃗,y) = 0`.
The output is the second inverse of pairing applied to the least successful witness;
`Nat.rfind` preserves divergence. Finite tuples are packed by iterated `Nat.pair`.
Programs, rather than extensional primitive recursive functions, receive distinct names.
Every provably total function is total recursive:
`∀ k f, P k f → Partrec f ∧ ∀ xs, (f xs).Dom`. Some total recursive function is not
provably total in PA:
`∃ (k : ℕ) (f : (Fin k → ℕ) → Part ℕ), Partrec f ∧ (∀ xs, (f xs).Dom) ∧ ¬ P k f`.

Source: M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*,
University of Copenhagen, May 1998, §11.3, discussion before Definition 11.3.3,
Definition 11.3.3 and the remarks after it. -/
def_wanted provablyTotalFunctions :
    {P : (k : ℕ) → ((Fin k → ℕ) → Part ℕ) → Prop //
      (∀ φ : ArithmeticLanguage.Sentence,
        proves theory (inclusion.onSentence φ) ↔ proves PATheory φ) ∧
      (∀ (k : ℕ) (f : (Fin k → ℕ) → Part ℕ),
        P k f ↔ Partrec f ∧
          ∃ (c : Code) (hc : IsPrimitive c) (t : ℕ → ℕ), Nat.Primrec t ∧
            (∀ n : ℕ, c.eval n = Part.some (t n)) ∧
            (∀ xs : Fin k → ℕ,
              f xs = (Nat.rfind (fun y => Part.some (t (Nat.pair (pack k xs) y) = 0))).map
                (fun y => (Nat.unpair y).2)) ∧
            proves theory (termination k c hc)) ∧
      (∀ k f, P k f → Partrec f ∧ ∀ xs, (f xs).Dom) ∧
      ∃ (k : ℕ) (f : (Fin k → ℕ) → Part ℕ),
        Partrec f ∧ (∀ xs, (f xs).Dom) ∧ ¬ P k f}

end Cslib.Logic.FOL.Arithmetic.ProvablyTotal
