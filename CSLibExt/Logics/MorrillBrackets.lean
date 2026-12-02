/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Multiset.AddSub

/-!
# Morrill’s two bracketed sequent calculi

A zone has a commutative stoup and an ordered sequence. Each bracket encloses a new zone, with
its own stoup. Left rules act in a zone at arbitrary bracket depth, not across an intervening
bracket. The 2015 and 2018 systems share the logical rules and the two rules that move formulas
between the stoup and the sequence. They differ in right promotion and island contraction.

Source: M. Kanovich, S. Kuznetsov and A. Scedrov, *The multiplicative-additive Lambek calculus
with subexponential and bracket modalities*, arXiv:2008.00075v2, §3, pp. 9–11.
-/

@[expose] public section

namespace Cslib.MorrillBrackets

/-- Formulas of the multiplicative-additive fragment, including the two bracket modalities. -/
inductive Formula (Atom : Type*) where
  | atom (a : Atom)
  | unit
  | prod (A B : Formula Atom)
  | over (C B : Formula Atom)
  | under (A C : Formula Atom)
  | join (A B : Formula Atom)
  | meet (A B : Formula Atom)
  | diamond (A : Formula Atom)
  | boxInv (A : Formula Atom)
  | bang (A : Formula Atom)
  deriving DecidableEq

/-- A term of the ordered sequence is a formula or a bracketed zone. The stoup is a multiset,
so its order does not matter but the multiplicity of each formula is retained. -/
inductive Tree (Atom : Type*) where
  | form (A : Formula Atom)
  | bracket (stoup : Multiset (Formula Atom)) (seq : List (Tree Atom))

/-- A whole antecedent: a stoup and an ordered sequence of tree terms, either possibly empty. -/
structure Zone (Atom : Type*) where
  stoup : Multiset (Formula Atom)
  seq : List (Tree Atom)

variable {Atom : Type*}

/-- Surround a whole zone by brackets and retain its stoup inside the brackets. -/
def Zone.wrap (z : Zone Atom) : Tree Atom := .bracket z.stoup z.seq

/-- A one-hole context locates a *whole zone*. Each surrounding frame keeps the outer stoup and
both neighboring sequences. It cannot discard or duplicate the zone being filled. -/
inductive Context (Atom : Type*) where
  | hole
  | surround (outer : Context Atom) (stoup : Multiset (Formula Atom))
      (left right : List (Tree Atom))

/-- Replace the hole by `z`, working back out through all surrounding brackets. -/
def Context.fill : Context Atom → Zone Atom → Zone Atom
  | .hole, z => z
  | .surround outer stoup left right, z => outer.fill ⟨stoup, left ++ z.wrap :: right⟩

/-- The two editions have different promotion and contraction rules. -/
inductive Edition where
  | older
  | newer
  deriving DecidableEq

/-- Cut-free derivability of `z ⇒ A` in the 2015 (`older`) or 2018 (`newer`) calculus.
The commutative stoup combines by multiset addition in the binary multiplicative rules. -/
inductive Derivable : Edition → Zone Atom → Formula Atom → Prop where
  | ax {e} (A) : Derivable e ⟨0, [.form A]⟩ A
  | overL {e K s t Γ l r A B C} : Derivable e ⟨s, Γ⟩ A →
      Derivable e (Context.fill K ⟨t, l ++ .form B :: r⟩) C →
      Derivable e (K.fill ⟨s + t, l ++ .form (.over B A) :: Γ ++ r⟩) C
  | overR {e s Γ A B} : Derivable e ⟨s, Γ ++ [.form A]⟩ B → Derivable e ⟨s, Γ⟩ (.over B A)
  | underL {e K s t Γ l r A B C} : Derivable e ⟨s, Γ⟩ A →
      Derivable e (Context.fill K ⟨t, l ++ .form B :: r⟩) C →
      Derivable e (K.fill ⟨s + t, l ++ Γ ++ .form (.under A B) :: r⟩) C
  | underR {e s Γ A B} : Derivable e ⟨s, .form A :: Γ⟩ B → Derivable e ⟨s, Γ⟩ (.under A B)
  | prodL {e K s l r A B C} : Derivable e (Context.fill K ⟨s, l ++ .form A :: .form B :: r⟩) C →
      Derivable e (K.fill ⟨s, l ++ .form (.prod A B) :: r⟩) C
  | prodR {e s t Γ Δ A B} : Derivable e ⟨s, Γ⟩ A → Derivable e ⟨t, Δ⟩ B →
      Derivable e ⟨s + t, Γ ++ Δ⟩ (.prod A B)
  | unitL {e K s l r C} : Derivable e (Context.fill K ⟨s, l ++ r⟩) C →
      Derivable e (K.fill ⟨s, l ++ .form .unit :: r⟩) C
  | unitR {e} : Derivable e ⟨0, []⟩ .unit
  | joinL {e K s l r A B C} : Derivable e (Context.fill K ⟨s, l ++ .form A :: r⟩) C →
      Derivable e (K.fill ⟨s, l ++ .form B :: r⟩) C →
      Derivable e (K.fill ⟨s, l ++ .form (.join A B) :: r⟩) C
  | joinR₁ {e z A B} : Derivable e z A → Derivable e z (.join A B)
  | joinR₂ {e z A B} : Derivable e z B → Derivable e z (.join A B)
  | meetL₁ {e K s l r A B C} : Derivable e (Context.fill K ⟨s, l ++ .form A :: r⟩) C →
      Derivable e (K.fill ⟨s, l ++ .form (.meet A B) :: r⟩) C
  | meetL₂ {e K s l r A B C} : Derivable e (Context.fill K ⟨s, l ++ .form B :: r⟩) C →
      Derivable e (K.fill ⟨s, l ++ .form (.meet A B) :: r⟩) C
  | meetR {e z A B} : Derivable e z A → Derivable e z B → Derivable e z (.meet A B)
  | boxL {e K s l r A B} : Derivable e (Context.fill K ⟨s, l ++ .form A :: r⟩) B →
      Derivable e (K.fill ⟨s, l ++ .bracket 0 [.form (.boxInv A)] :: r⟩) B
  | boxR {e z A} : Derivable e ⟨0, [Zone.wrap z]⟩ A → Derivable e z (.boxInv A)
  | diamondL {e K s l r A B} : Derivable e (Context.fill K ⟨s, l ++ .bracket 0 [.form A] :: r⟩) B →
      Derivable e (K.fill ⟨s, l ++ .form (.diamond A) :: r⟩) B
  | diamondR {e z A} : Derivable e z A → Derivable e ⟨0, [Zone.wrap z]⟩ (.diamond A)
  | bangL {e K s l r A B} : Derivable e (Context.fill K ⟨A ::ₘ s, l ++ r⟩) B →
      Derivable e (K.fill ⟨s, l ++ .form (.bang A) :: r⟩) B
  | perm {e K s l r A B} : Derivable e (Context.fill K ⟨s, l ++ .form A :: r⟩) B →
      Derivable e (K.fill ⟨A ::ₘ s, l ++ r⟩) B
  | promoteOlder {s B} : Derivable .older ⟨s, []⟩ B → Derivable .older ⟨s, []⟩ (.bang B)
  | promoteNewer {A B} : Derivable .newer ⟨0, [.form (.bang A)]⟩ B →
      Derivable .newer ⟨0, [.form (.bang A)]⟩ (.bang B)
  | contractOlder {K s t l Γ r B} : t ≠ 0 →
      Derivable .older (Context.fill K ⟨s + t, l ++ .bracket t Γ :: r⟩) B →
      Derivable .older (K.fill ⟨s + t, l ++ Γ ++ r⟩) B
  | contractNewer {K s A l Γ r B} :
      Derivable .newer (Context.fill K ⟨A ::ₘ s, l ++ .bracket {A} Γ :: r⟩) B →
      Derivable .newer (K.fill ⟨A ::ₘ s, l ++ .bracket 0 [.bracket 0 Γ] :: r⟩) B

end Cslib.MorrillBrackets
