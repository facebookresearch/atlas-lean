/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Multiset.AddSub
public import WantedExt.Complexity.NPComplete.LambekCalculusDerivabilityWanted

@[expose] public section

namespace MathlibExt.Logic.MorrillCalculiWanted

open MetaMathlibExt.Complexity.NPComplete.LambekCalculusDerivability (LType)

/-- The two versions of Morrill's calculus. -/
inductive Version where
  | v2015
  | v2018

/-- Formulas; `additives = false` excludes both additive constructors. -/
inductive Formula (additives : Bool) where
  | prim (k : ℕ)
  | one
  | mul (A B : Formula additives)
  | over (B A : Formula additives)
  | under (A B : Formula additives)
  | meet (enabled : additives = true) (A B : Formula additives)
  | join (enabled : additives = true) (A B : Formula additives)
  | diamond (A : Formula additives)
  | boxInv (A : Formula additives)
  | bang (A : Formula additives)

/-- Stoups are finite multisets, preserving multiplicities. -/
abbrev Stoup (additives : Bool) := Multiset (Formula additives)

/-- Tree terms are formulas or bracketed stoup-and-sequence expressions. -/
inductive TreeTerm (additives : Bool) where
  | formula (A : Formula additives)
  | bracket (stoup : Stoup additives) (terms : List (TreeTerm additives))

/-- A meta-formula has a stoup and a finite ordered, possibly empty sequence. -/
abbrev MetaFormula (additives : Bool) := Stoup additives × List (TreeTerm additives)

def bracket {a : Bool} (Ξ : MetaFormula a) : TreeTerm a := .bracket Ξ.1 Ξ.2

def single {a : Bool} (A : Formula a) : MetaFormula a := (0, [.formula A])

/-- A hole can occur at the root or inside arbitrarily nested bracketed islands. -/
inductive Context (additives : Bool) where
  | hole
  | island (stoup : Stoup additives) (before after : List (TreeTerm additives))
      (inner : Context additives)

def Context.plug {a : Bool} (C : Context a) (Ξ : MetaFormula a) : MetaFormula a :=
  match C with
  | .hole => Ξ
  | .island ζ Γ₁ Γ₂ inner => (ζ, Γ₁ ++ bracket (inner.plug Ξ) :: Γ₂)

/-- A sequent has a meta-formula antecedent and one formula succedent. -/
abbrev Sequent (additives : Bool) := MetaFormula additives × Formula additives

/-- One inference step, with its complete list of premises. There is no cut constructor. -/
inductive Rule : Version → (a : Bool) → List (Sequent a) → Sequent a → Prop where
  | ax {v : Version} {a : Bool} (A : Formula a) :
      Rule v a [] (single A, A)
  | rightOne {v : Version} {a : Bool} :
      Rule v a [] ((0, []), .one)
  | leftOne {v : Version} {a : Bool} (C : Context a) (ζ : Stoup a)
      (Γ Δ : List (TreeTerm a)) (B : Formula a) :
      Rule v a [(C.plug (ζ, Γ ++ Δ), B)]
        (C.plug (ζ, Γ ++ .formula .one :: Δ), B)
  | rightMul {v : Version} {a : Bool} (ζ₁ ζ₂ : Stoup a)
      (Γ Δ : List (TreeTerm a)) (A B : Formula a) :
      Rule v a [((ζ₁, Γ), A), ((ζ₂, Δ), B)] ((ζ₁ + ζ₂, Γ ++ Δ), .mul A B)
  | leftMul {v : Version} {a : Bool} (C : Context a) (ζ : Stoup a)
      (Γ Δ : List (TreeTerm a)) (A B D : Formula a) :
      Rule v a [(C.plug (ζ, Γ ++ .formula A :: .formula B :: Δ), D)]
        (C.plug (ζ, Γ ++ .formula (.mul A B) :: Δ), D)
  | rightOver {v : Version} {a : Bool} (ζ : Stoup a)
      (Γ : List (TreeTerm a)) (A B : Formula a) :
      Rule v a [((ζ, Γ ++ [.formula A]), B)] ((ζ, Γ), .over B A)
  | leftOver {v : Version} {a : Bool} (C : Context a) (ζ₁ ζ₂ : Stoup a)
      (Φ Γ Δ : List (TreeTerm a)) (A B D : Formula a) :
      Rule v a [((ζ₁, Φ), A), (C.plug (ζ₂, Γ ++ .formula B :: Δ), D)]
        (C.plug (ζ₁ + ζ₂, Γ ++ .formula (.over B A) :: Φ ++ Δ), D)
  | rightUnder {v : Version} {a : Bool} (ζ : Stoup a)
      (Γ : List (TreeTerm a)) (A B : Formula a) :
      Rule v a [((ζ, .formula A :: Γ), B)] ((ζ, Γ), .under A B)
  | leftUnder {v : Version} {a : Bool} (C : Context a) (ζ₁ ζ₂ : Stoup a)
      (Φ Γ Δ : List (TreeTerm a)) (A B D : Formula a) :
      Rule v a [((ζ₁, Φ), A), (C.plug (ζ₂, Γ ++ .formula B :: Δ), D)]
        (C.plug (ζ₁ + ζ₂, Γ ++ Φ ++ .formula (.under A B) :: Δ), D)
  | rightMeet {v : Version} {a : Bool} (enabled : a = true)
      (Ξ : MetaFormula a) (A B : Formula a) :
      Rule v a [(Ξ, A), (Ξ, B)] (Ξ, .meet enabled A B)
  | leftMeet₁ {v : Version} {a : Bool} (enabled : a = true)
      (C : Context a) (ζ : Stoup a) (Γ Δ : List (TreeTerm a)) (A B D : Formula a) :
      Rule v a [(C.plug (ζ, Γ ++ .formula A :: Δ), D)]
        (C.plug (ζ, Γ ++ .formula (.meet enabled A B) :: Δ), D)
  | leftMeet₂ {v : Version} {a : Bool} (enabled : a = true)
      (C : Context a) (ζ : Stoup a) (Γ Δ : List (TreeTerm a)) (A B D : Formula a) :
      Rule v a [(C.plug (ζ, Γ ++ .formula B :: Δ), D)]
        (C.plug (ζ, Γ ++ .formula (.meet enabled A B) :: Δ), D)
  | rightJoin₁ {v : Version} {a : Bool} (enabled : a = true)
      (Ξ : MetaFormula a) (A B : Formula a) :
      Rule v a [(Ξ, A)] (Ξ, .join enabled A B)
  | rightJoin₂ {v : Version} {a : Bool} (enabled : a = true)
      (Ξ : MetaFormula a) (A B : Formula a) :
      Rule v a [(Ξ, B)] (Ξ, .join enabled A B)
  | leftJoin {v : Version} {a : Bool} (enabled : a = true)
      (C : Context a) (ζ : Stoup a) (Γ Δ : List (TreeTerm a)) (A B D : Formula a) :
      Rule v a [(C.plug (ζ, Γ ++ .formula A :: Δ), D),
        (C.plug (ζ, Γ ++ .formula B :: Δ), D)]
        (C.plug (ζ, Γ ++ .formula (.join enabled A B) :: Δ), D)
  | leftBoxInv {v : Version} {a : Bool} (C : Context a) (ζ : Stoup a)
      (Γ Δ : List (TreeTerm a)) (A B : Formula a) :
      Rule v a [(C.plug (ζ, Γ ++ .formula A :: Δ), B)]
        (C.plug (ζ, Γ ++ bracket (single (.boxInv A)) :: Δ), B)
  | rightBoxInv {v : Version} {a : Bool} (Ξ : MetaFormula a) (A : Formula a) :
      Rule v a [((0, [bracket Ξ]), A)] (Ξ, .boxInv A)
  | leftDiamond {v : Version} {a : Bool} (C : Context a) (ζ : Stoup a)
      (Γ Δ : List (TreeTerm a)) (A B : Formula a) :
      Rule v a [(C.plug (ζ, Γ ++ bracket (single A) :: Δ), B)]
        (C.plug (ζ, Γ ++ .formula (.diamond A) :: Δ), B)
  | rightDiamond {v : Version} {a : Bool} (Ξ : MetaFormula a) (A : Formula a) :
      Rule v a [(Ξ, A)] ((0, [bracket Ξ]), .diamond A)
  | leftBang {v : Version} {a : Bool} (C : Context a) (ζ : Stoup a)
      (Γ Δ : List (TreeTerm a)) (A B : Formula a) :
      Rule v a [(C.plug (Multiset.cons A ζ, Γ ++ Δ), B)]
        (C.plug (ζ, Γ ++ .formula (.bang A) :: Δ), B)
  | permutation {v : Version} {a : Bool} (C : Context a) (ζ : Stoup a)
      (Γ Δ : List (TreeTerm a)) (A B : Formula a) :
      Rule v a [(C.plug (ζ, Γ ++ .formula A :: Δ), B)]
        (C.plug (Multiset.cons A ζ, Γ ++ Δ), B)
  | promotion2015 {a : Bool} (ζ : Stoup a) (B : Formula a) :
      Rule .v2015 a [((ζ, []), B)] ((ζ, []), .bang B)
  | contraction2015 {a : Bool} (C : Context a) (ζ₁ ζ₂ : Stoup a)
      (Γ₁ Γ₂ Γ₃ : List (TreeTerm a)) (B : Formula a) (nonempty : ζ₂ ≠ 0) :
      Rule .v2015 a [(C.plug (ζ₁ + ζ₂, Γ₁ ++ bracket (ζ₂, Γ₂) :: Γ₃), B)]
        (C.plug (ζ₁ + ζ₂, Γ₁ ++ Γ₂ ++ Γ₃), B)
  | promotion2018 {a : Bool} (A B : Formula a) :
      Rule .v2018 a [(single (.bang A), B)] (single (.bang A), .bang B)
  | contraction2018 {a : Bool} (C : Context a) (ζ : Stoup a)
      (Γ₁ Γ₂ Γ₃ : List (TreeTerm a)) (A B : Formula a) :
      Rule .v2018 a
        [(C.plug (Multiset.cons A ζ, Γ₁ ++ bracket (Multiset.cons A 0, Γ₂) :: Γ₃), B)]
        (C.plug (Multiset.cons A ζ, Γ₁ ++ bracket (0, [bracket (0, Γ₂)]) :: Γ₃), B)

/-- Closure under every listed rule, including the zero-premise rules. -/
def Closed (v : Version) (a : Bool) (R : Sequent a → Prop) : Prop :=
  ∀ premises conclusion, Rule v a premises conclusion →
    (∀ premise ∈ premises, R premise) → R conclusion

/-- The canonical embedding of the prerequisite's Lambek types. -/
def ofLType (a : Bool) : LType → Formula a
  | .prim k => .prim k
  | .mul A B => .mul (ofLType a A) (ofLType a B)
  | .over B A => .over (ofLType a B) (ofLType a A)
  | .under A B => .under (ofLType a A) (ofLType a B)

def ofLambek (a : Bool) (Γ : List LType) (A : LType) : Sequent a :=
  ((0, Γ.map fun B => .formula (ofLType a B)), ofLType a A)

/-- A derivability predicate is the least rule-closed predicate. The compatibility field
uses the prerequisite's original Lambek relation on its embedded sequents. -/
structure Calculi where
  derivable : (v : Version) → (a : Bool) → Sequent a → Prop
  closed : ∀ v a, Closed v a (derivable v a)
  least : ∀ v a (R : Sequent a → Prop), Closed v a R →
    ∀ s, derivable v a s → R s
  extendsLambek : ∀ v a (Γ : List LType) (A : LType),
    MetaMathlibExt.Complexity.NPComplete.LambekCalculusDerivability.Derivable Γ A →
      derivable v a (ofLambek a Γ A)

/-- The derivability problem is membership in the set of derivable sequents. -/
def derivabilityProblem (D : Calculi) (v : Version) (a : Bool) : Set (Sequent a) :=
  {s | D.derivable v a s}

/-- Morrill's cut-free calculi `!ᵇ₂₀₁₅ MALC* b(st)` and `!ᵇ₂₀₁₈ MALC* b(st)`, and their
`L*` fragments: formulas, commutative stoups, bracketed ordered antecedents, and exactly the
rules in `Rule`, with derivability specified by closure and leastness. The 2015 contraction
requires a nonempty duplicated stoup; the 2018 contraction retains a double bracket.
`a = true` gives the additive calculi, while `a = false` removes additive syntax and rules.
`extendsLambek` records the embedding of the prerequisite's original Lambek calculus;
cut is absent from the new inference rules and division-right allows empty sequences.

Source: M. Kanovich, S. Kuznetsov and A. Scedrov, "The multiplicative-additive Lambek calculus
with subexponential and bracket modalities", Journal of Logic, Language and Information
30 (2021), 31–88, DOI: 10.1007/s10849-020-09320-9, §3 of arXiv:2008.00075v2,
https://arxiv.org/abs/2008.00075v2. -/
public def_wanted morrillCalculi : Calculi

end MathlibExt.Logic.MorrillCalculiWanted
