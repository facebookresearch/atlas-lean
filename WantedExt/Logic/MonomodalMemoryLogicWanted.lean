/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Defs

/-!
# Monomodal memory logic

The language `ML(r,k)` with its memory semantics and satisfiability: models extend
single-relation Kripke models with a memory set, the remember operator adjoins the current
world to the memory, and the known test reads it.
-/

@[expose] public section

namespace Cslib.Logic.MonomodalMemoryLogicWanted

universe u v

inductive Formula (Atom : Type v) where
  | atom : Atom → Formula Atom
  | known : Formula Atom
  | neg : Formula Atom → Formula Atom
  | and : Formula Atom → Formula Atom → Formula Atom
  | dia : Formula Atom → Formula Atom
  | remember : Formula Atom → Formula Atom
  deriving DecidableEq, Repr

namespace Formula

def bot {Atom : Type v} : Formula Atom := .and .known (.neg .known)

def top {Atom : Type v} : Formula Atom := .neg bot

def or {Atom : Type v} (φ ψ : Formula Atom) : Formula Atom :=
  .neg (.and (.neg φ) (.neg ψ))

def imp {Atom : Type v} (φ ψ : Formula Atom) : Formula Atom :=
  .neg (.and φ (.neg ψ))

def box {Atom : Type v} (φ : Formula Atom) : Formula Atom := .neg (.dia (.neg φ))

def ofBasic {Atom : Type v} : Cslib.Modal.Formula Atom → Formula Atom
  | .atom p => .atom p
  | .bot => bot
  | .imp φ ψ => imp (ofBasic φ) (ofBasic ψ)
  | .box φ => box (ofBasic φ)

end Formula

structure MemoryModel (World : Type u) (Atom : Type v) where
  kripke : Cslib.Modal.KripkeModel World Atom
  memory : Set World

structure MonomodalMemoryLogic (Atom : Type v) [Countable Atom] [Infinite Atom] where
  satisfies : {World : Type u} → MemoryModel World Atom → World → Formula Atom → Prop
  satisfiable : Formula Atom → Prop
  satisfies_atom : ∀ {World : Type u} (M : MemoryModel World Atom) (w : World) (p : Atom),
    satisfies M w (.atom p) ↔ M.kripke.valuation w p
  satisfies_known : ∀ {World : Type u} (M : MemoryModel World Atom) (w : World),
    satisfies M w .known ↔ w ∈ M.memory
  satisfies_neg : ∀ {World : Type u} (M : MemoryModel World Atom) (w : World)
    (φ : Formula Atom),
    satisfies M w (.neg φ) ↔ ¬ satisfies M w φ
  satisfies_and : ∀ {World : Type u} (M : MemoryModel World Atom) (w : World)
    (φ ψ : Formula Atom),
    satisfies M w (.and φ ψ) ↔ satisfies M w φ ∧ satisfies M w ψ
  satisfies_dia : ∀ {World : Type u} (M : MemoryModel World Atom) (w : World)
    (φ : Formula Atom),
    satisfies M w (.dia φ) ↔ ∃ v, M.kripke.rel w v ∧ satisfies M v φ
  satisfies_remember : ∀ {World : Type u} (M : MemoryModel World Atom) (w : World)
    (φ : Formula Atom),
    satisfies M w (.remember φ) ↔
      satisfies { M with memory := M.memory ∪ {w} } w φ
  satisfiable_spec : ∀ (φ : Formula Atom),
    satisfiable φ ↔
      ∃ (World : Type u) (M : Cslib.Modal.KripkeModel World Atom) (w : World),
        satisfies ⟨M, ∅⟩ w φ
  basic_agrees : ∀ {World : Type u} (M : Cslib.Modal.KripkeModel World Atom) (w : World)
    (φ : Cslib.Modal.Formula Atom),
    satisfies ⟨M, ∅⟩ w (Formula.ofBasic φ) ↔ M.Satisfies w φ

/-- **Monomodal memory logic.** The language `ML(r,k)` over countably infinite propositional
letters, with grammar `φ ::= p | k | ¬φ | φ ∧ ψ | ◇φ | rφ`; the other Boolean connectives
and `□` are abbreviations. A model is a single-relation Kripke model `(W, R, V)` together
with a memory `S ⊆ W`. Letters, negation, conjunction and `◇` keep the ordinary modal
clauses with the memory unchanged; `rφ` holds at `w` exactly when `φ` holds at `w` with `w`
added to the memory (evaluation stays at `w`), and `k` holds at `w` exactly when `w` is in
the memory. A formula is satisfiable exactly when it holds at some world of some model with
initially empty memory; on the embedded basic-modal fragment, satisfaction agrees with
Kripke satisfaction.

Source: C. Areces, R. Fervari, G. Hoffmann and M. Martel, "Undecidability of
Relation-Changing Modal Logics", _Dynamic Logic: New Trends and Applications_ (DALI 2017),
LNCS 10669, 2018, pp. 1–16, https://doi.org/10.1007/978-3-319-73579-5_1; §3, Definitions 4–5
and the definition of satisfiability, pp. 4–5. -/
public def_wanted monomodalMemoryLogic (Atom : Type v) [Countable Atom] [Infinite Atom] :
    MonomodalMemoryLogic Atom

end Cslib.Logic.MonomodalMemoryLogicWanted
