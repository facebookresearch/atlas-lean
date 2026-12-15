/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.MuCalculus

/-!
# Basic modal logic inside the modal μ-calculus

A polarity-sensitive translation eliminates implication and pushes negation to the atoms.
It uses neither fixed-point binders nor variables. The positive translation agrees with the
original Kripke satisfaction relation for any variable environment, and flipping polarity
produces the existing syntactic dual.
-/

@[expose] public section

namespace Cslib.Modal.MuCalculus

universe u v
variable {Atom : Type u} {World : Type v}

/-- Translate a basic modal formula at positive (`true`) or negative (`false`) polarity. -/
def embedBasic (positive : Bool) : Formula Atom → MuFormula Atom
  | .atom a => if positive then .atom a else .natom a
  | .bot => if positive then .bot else .top
  | .imp φ ψ =>
    if positive then .or (embedBasic false φ) (embedBasic true ψ)
    else .and (embedBasic true φ) (embedBasic false ψ)
  | .box φ => if positive then .box (embedBasic true φ) else .dia (embedBasic false φ)

/-- Taking the μ-calculus dual of an embedded formula is the same as switching polarity. -/
theorem neg_embedBasic (positive : Bool) (φ : Formula Atom) :
    (embedBasic positive φ).neg = embedBasic (!positive) φ := by
  induction φ generalizing positive with
  | atom _ => cases positive <;> rfl
  | bot => cases positive <;> rfl
  | imp _ _ ihφ ihψ => cases positive <;> simp [embedBasic, MuFormula.neg, ihφ, ihψ]
  | box _ ih => cases positive <;> simp [embedBasic, MuFormula.neg, ih]

/-- The positive translation preserves truth; the negative translation expresses its
complement. Both results hold in the same model and under any variable environment. -/
theorem sat_embedBasic (M : KripkeModel World Atom) (φ : Formula Atom)
    (env : ℕ → World → Prop) (w : World) :
    (sat M env (embedBasic true φ) w ↔ M.Satisfies w φ) ∧
      (sat M env (embedBasic false φ) w ↔ ¬ M.Satisfies w φ) := by
  induction φ generalizing w with
  | atom _ => exact ⟨Iff.rfl, Iff.rfl⟩
  | bot => exact ⟨Iff.rfl, ⟨fun _ h => h, fun _ => trivial⟩⟩
  | imp φ ψ ihφ ihψ =>
    obtain ⟨yesφ, noφ⟩ := ihφ w
    obtain ⟨yesψ, noψ⟩ := ihψ w
    change ((sat M env (embedBasic false φ) w ∨ sat M env (embedBasic true ψ) w) ↔
        (M.Satisfies w φ → M.Satisfies w ψ)) ∧
      ((sat M env (embedBasic true φ) w ∧ sat M env (embedBasic false ψ) w) ↔
        ¬ (M.Satisfies w φ → M.Satisfies w ψ))
    rw [noφ, yesψ, yesφ, noψ]
    constructor
    · constructor
      · rintro (notφ | hψ) hφ
        · exact (notφ hφ).elim
        · exact hψ
      · intro himp
        by_cases hφ : M.Satisfies w φ
        · exact Or.inr (himp hφ)
        · exact Or.inl hφ
    · exact not_imp.symm
  | box φ ih =>
    change ((∀ v', M.rel w v' → sat M env (embedBasic true φ) v') ↔
        ∀ v', M.rel w v' → M.Satisfies v' φ) ∧
      ((∃ v', M.rel w v' ∧ sat M env (embedBasic false φ) v') ↔
        ¬ ∀ v', M.rel w v' → M.Satisfies v' φ)
    constructor
    · exact ⟨fun h v' edge => (ih v').1.mp (h v' edge),
        fun h v' edge => (ih v').1.mpr (h v' edge)⟩
    · constructor
      · rintro ⟨v', edge, fails⟩ all
        exact (ih v').2.mp fails (all v' edge)
      · intro notAll
        by_contra noWitness
        apply notAll
        intro v' edge
        by_contra fails
        exact noWitness ⟨v', edge, (ih v').2.mpr fails⟩

end Cslib.Modal.MuCalculus
