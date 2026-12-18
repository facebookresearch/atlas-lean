/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logic.AssociativeNormalModalLogicAk2IsLeast
public import Mathlib.Computability.Partrec

/-!
# Effective translations between formulas and equations

The two validity equivalences in Knudstorp's Proposition 2.3 follow from
`mem_iff_varietyValid`. The algorithms on natural numbers are derived here: both build
new syntax around the given term codes without inspecting the terms.
-/

@[expose] public section

namespace AssociativeModalLogic.Wanted

open Cslib.Logic.Modal (Proposition)

/-- **Equations.** An equation is a pair of terms in the Boolean-algebra-with-operator language.
Truth and meet are derived from falsehood, complement, and join. -/
abbrev Equation := Formula ℕ × Formula ℕ

/-- **Equational theory of the variety of a logic.** The equational theory of `V_L`, with both terms
evaluated under the same valuation. -/
def EquationalTheory (L : Set (Formula ℕ)) (e : Equation) : Prop :=
  ∀ (A : Type) [BooleanAlgebra A] (B : BooleanSemigroup A), InVariety L B →
    ∀ v : ℕ → A, algebraEval B v e.1 = algebraEval B v e.2

/-- **Formula to equation.** Translate a formula to the equation asserting that its value is top. -/
def formulaToEquation (φ : Formula ℕ) : Equation := (φ, .not .false)

/-- **Equation to formula.** Translate an equation to the bi-implication of its two terms. -/
def equationToFormula (e : Equation) : Formula ℕ := Proposition.iff e.1 e.2

/-- **Formula codes.** A structural natural-number encoding of formulas, with distinct constructor
tags. -/
def formulaCode : Formula ℕ → ℕ
  | .atom n => Nat.pair 0 n
  | .false => Nat.pair 1 0
  | .not φ => Nat.pair 2 (formulaCode φ)
  | .or φ ψ => Nat.pair 3 (Nat.pair (formulaCode φ) (formulaCode ψ))
  | .triangle _ args => Nat.pair 4 (Nat.pair (formulaCode (args false))
      (formulaCode (args true)))

/-- **Equation codes.** Encode an equation by pairing the codes of its two terms. -/
def equationCode (e : Equation) : ℕ := Nat.pair (formulaCode e.1) (formulaCode e.2)

/-- **Effective equivalence of a logic and its equational theory.** Computable translations
on codes between formulas and equations preserve validity in both directions. -/
def EffectiveEquivalence (L : Set (Formula ℕ)) : Prop :=
  ∃ f g : ℕ → ℕ, Computable f ∧ Computable g ∧
    (∀ φ, f (formulaCode φ) = equationCode (formulaToEquation φ)) ∧
    (∀ e, g (equationCode e) = formulaCode (equationToFormula e)) ∧
    (∀ φ, φ ∈ L ↔ EquationalTheory L (formulaToEquation φ)) ∧
    (∀ e, EquationalTheory L e ↔ equationToFormula e ∈ L)

/-- **Effective translation between a logic and its equational theory.** For an associative
normal modal logic `L`, the translations `φ ↦ (φ ≈ ⊤)` and `(s ≈ t) ↦ (s ↔ t)` are computable
on codes and preserve validity in both directions: `φ ∈ L` exactly when `φ ≈ ⊤` holds in `V_L`,
and `s ≈ t` holds in `V_L` exactly when `s ↔ t ∈ L`.

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256; Proposition 2.3, numbered as in
https://arxiv.org/abs/2506.16366v2. -/
theorem effectiveEquivalence_of_isAssociativeNormal (L : Set (Formula ℕ))
    (hL : IsAssociativeNormal L) : EffectiveEquivalence L := by
  -- Mirror the expansion of `Proposition.iff` into negations and disjunctions.
  let neg := Nat.pair 2
  let disj := fun x y => Nat.pair 3 (Nat.pair x y)
  let imp := fun x y => disj (neg x) y
  let iffCode := fun x y => neg (disj (neg (imp x y)) (neg (imp y x)))
  have hneg : Primrec neg := Primrec₂.natPair.comp (.const 2) .id
  have hdisj : Primrec₂ disj := Primrec₂.natPair.comp (.const 3) Primrec₂.natPair
  have himp : Primrec₂ imp := hdisj.comp (hneg.comp .fst) .snd
  have hiff : Primrec₂ iffCode :=
    hneg.comp (hdisj.comp (hneg.comp himp) (hneg.comp (himp.comp .snd .fst)))
  refine ⟨fun n => Nat.pair n (formulaCode (.not .false)), Nat.unpaired iffCode,
    (Primrec₂.natPair.comp .id (.const _)).to_comp, (Primrec₂.unpaired.mpr hiff).to_comp,
    fun _ => rfl, ?_, ?_, ?_⟩
  · intro e
    rw [equationCode, Nat.unpaired, Nat.unpair_pair]
    rfl
  · intro φ
    rw [mem_iff_varietyValid L hL]
    simp only [VarietyValid, AlgebraValid, EquationalTheory, formulaToEquation, algebraEval,
      compl_bot]
  · intro e
    rw [mem_iff_varietyValid L hL]
    -- Each implication has value top exactly when its arguments are ordered.
    have h {A : Type} [BooleanAlgebra A] (B : BooleanSemigroup A) (v : ℕ → A) :
        algebraEval B v (equationToFormula e) = ⊤ ↔ algebraEval B v e.1 = algebraEval B v e.2 := by
      let x := algebraEval B v e.1
      let y := algebraEval B v e.2
      change ((xᶜ ⊔ y)ᶜ ⊔ (yᶜ ⊔ x)ᶜ)ᶜ = ⊤ ↔ x = y
      rw [compl_sup_distrib, compl_compl, compl_compl, inf_eq_top_iff, sup_comm xᶜ, sup_comm yᶜ,
        ← himp_eq, ← himp_eq, himp_eq_top_iff, himp_eq_top_iff, le_antisymm_iff]
    simp only [EquationalTheory, VarietyValid, AlgebraValid, h]

end AssociativeModalLogic.Wanted
