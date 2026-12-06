/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.NaturalDeduction.Completeness

@[expose] public section

universe u

namespace MathlibExt.Logic.SimpleMindedOutputWanted

open Cslib.Logic.LegacyPL

/-- Classical consequence of an arbitrary set, with falsum interpreted as false. -/
def consequence {Atom : Type u} [Bot Atom] (X : Set (Proposition Atom)) :
    Set (Proposition Atom) :=
  {x | ∀ v : Atom → Bool, v ⊥ = false →
    (∀ a ∈ X, a.evalBool v = true) → x.evalBool v = true}

/-- Heads of the norms whose bodies belong to `X`. -/
def normHeads {Atom : Type u} (G : Set (Proposition Atom × Proposition Atom))
    (X : Set (Proposition Atom)) : Set (Proposition Atom) :=
  {x | ∃ a ∈ X, (a, x) ∈ G}

/-- Simple-minded output: close the input, detach norm heads, then close the output. -/
def out1 {Atom : Type u} [Bot Atom] (G : Set (Proposition Atom × Proposition Atom))
    (A : Set (Proposition Atom)) : Set (Proposition Atom) :=
  consequence (normHeads G (consequence A))

/-- The least norm relation containing `G` and the tautological pair, closed under SI, AND, WO. -/
inductive PairDerivation {Atom : Type u} [Bot Atom]
    (G : Set (Proposition Atom × Proposition Atom)) :
    Proposition Atom → Proposition Atom → Prop where
  | norm {a x : Proposition Atom} (h : (a, x) ∈ G) : PairDerivation G a x
  | tautology : PairDerivation G Proposition.top Proposition.top
  | SI {a b x : Proposition Atom} (h : PairDerivation G a x)
      (hba : a ∈ consequence {b}) : PairDerivation G b x
  | AND {a x y : Proposition Atom} (hx : PairDerivation G a x)
      (hy : PairDerivation G a y) : PairDerivation G a (Proposition.and x y)
  | WO {a x y : Proposition Atom} (h : PairDerivation G a x)
      (hxy : y ∈ consequence {x}) : PairDerivation G a y

/-- A finite conjunction, with the empty conjunction equal to the existing tautology. -/
def inputConjunction {Atom : Type u} [Bot Atom] (inputs : List (Proposition Atom)) :
    Proposition Atom :=
  inputs.foldr Proposition.and Proposition.top

/-- Outputs derivable from a finite conjunction of members of the input set. -/
def deriv1 {Atom : Type u} [Bot Atom] (G : Set (Proposition Atom × Proposition Atom))
    (A : Set (Proposition Atom)) : Set (Proposition Atom) :=
  {x | ∃ inputs : List (Proposition Atom),
    (∀ a ∈ inputs, a ∈ A) ∧ PairDerivation G (inputConjunction inputs) x}

/-- Simple-minded output is exactly derivability by SI, AND and WO, for arbitrary generating
and input sets, including infinite or inconsistent sets and the empty input conjunction.

Source: D. Makinson and L. van der Torre, "Input/output logics", Journal of Philosophical Logic
29(4) (2000), 383–408, §§3.1–3.2, Observation 1, DOI: 10.1023/A:1004748624537. -/
public theorem_wanted out1_eq_deriv1 {Atom : Type u} [Bot Atom]
    (G : Set (Proposition Atom × Proposition Atom)) (A : Set (Proposition Atom)) :
    out1 G A = deriv1 G A

end MathlibExt.Logic.SimpleMindedOutputWanted
