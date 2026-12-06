/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.AssociativeModalLogic
public import Mathlib.Computability.Partrec
public import Mathlib.Order.Bounds.Defs

import Mathlib.Tactic.Tauto
import Mathlib.Data.Quot

/-!
# Associative normal modal logic

Syntactic normality, algebraic semantics, and effective translations between formulas
and equations for the existing binary-diamond language and Boolean semigroups.
The Lindenbaum algebra proves completeness, and constructor codes give total computable
translations.

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256; Proposition 2.3, numbered as in
https://arxiv.org/abs/2506.16366v2.
-/

@[expose] public section

namespace AssociativeModalLogic.Wanted

open Cslib.Logic.Modal (Proposition)

/-- **Propositional evaluation.** Evaluate a formula propositionally, treating atoms and whole modal
subformulas as independent atoms. -/
def propositionalEval (v : Formula ℕ → Prop) : Formula ℕ → Prop
  | .atom n => v (.atom n)
  | .false => False
  | .not φ => ¬propositionalEval v φ
  | .or φ ψ => propositionalEval v φ ∨ propositionalEval v ψ
  | .triangle op args => v (.triangle op args)

/-- **Uniform substitution.** Substitute formulas for propositional variables. -/
def substitute (σ : ℕ → Formula ℕ) : Formula ℕ → Formula ℕ
  | .atom n => σ n
  | .false => .false
  | .not φ => .not (substitute σ φ)
  | .or φ ψ => .or (substitute σ φ) (substitute σ ψ)
  | .triangle op args => .triangle op (fun i => substitute σ (args i))

/-- **Normal binary-diamond logics.** A normal binary-diamond logic contains propositional
tautologies and the finite-join and bottom laws, and is closed under modus ponens, substitution, and
monotonicity in each input. -/
def IsNormal (L : Set (Formula ℕ)) : Prop :=
  (∀ φ, (∀ v, propositionalEval v φ) → φ ∈ L) ∧
  (∀ φ ψ χ, Proposition.iff (binaryDiamond (.or φ ψ) χ)
    (.or (binaryDiamond φ χ) (binaryDiamond ψ χ)) ∈ L) ∧
  (∀ φ ψ χ, Proposition.iff (binaryDiamond φ (.or ψ χ))
    (.or (binaryDiamond φ ψ) (binaryDiamond φ χ)) ∈ L) ∧
  (∀ φ, Proposition.iff (binaryDiamond .false φ) .false ∈ L) ∧
  (∀ φ, Proposition.iff (binaryDiamond φ .false) .false ∈ L) ∧
  (∀ φ ψ, φ ∈ L → Proposition.imp φ ψ ∈ L → ψ ∈ L) ∧
  (∀ (σ : ℕ → Formula ℕ) φ, φ ∈ L → substitute σ φ ∈ L) ∧
  (∀ φ ψ χ, Proposition.imp φ ψ ∈ L →
    Proposition.imp (binaryDiamond φ χ) (binaryDiamond ψ χ) ∈ L) ∧
  (∀ φ ψ χ, Proposition.imp φ ψ ∈ L →
    Proposition.imp (binaryDiamond χ φ) (binaryDiamond χ ψ) ∈ L)

/-- **Associativity axiom.** The associativity axiom `(p ∘ q) ∘ r ↔ p ∘ (q ∘ r)` on three distinct
propositional variables. -/
def associativityAxiom : Formula ℕ :=
  Proposition.iff (binaryDiamond (binaryDiamond (.atom 0) (.atom 1)) (.atom 2))
    (binaryDiamond (.atom 0) (binaryDiamond (.atom 1) (.atom 2)))

/-- **Associative normal modal logic.** A set of formulas in the binary-diamond language is an
associative normal modal logic when it is a normal modal logic (`IsNormal`) that contains the
associativity axiom `(p ∘ q) ∘ r ↔ p ∘ (q ∘ r)`.

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256; Definition 2.1, numbered as in
https://arxiv.org/abs/2506.16366v2. -/
def IsAssociativeNormal (L : Set (Formula ℕ)) : Prop :=
  IsNormal L ∧ associativityAxiom ∈ L

/-- **Term evaluation in a Boolean semigroup.** Interpret a formula as a term in an associative
Boolean algebra with a normal operator. -/
def algebraEval {A : Type} [BooleanAlgebra A] (B : BooleanSemigroup A) (v : ℕ → A) :
    Formula ℕ → A
  | .atom n => v n
  | .false => ⊥
  | .not φ => (algebraEval B v φ)ᶜ
  | .or φ ψ => algebraEval B v φ ⊔ algebraEval B v ψ
  | .triangle _ args => B.product (algebraEval B v (args false))
      (algebraEval B v (args true))

/-- **Validity in a Boolean semigroup.** An algebra validates a formula when its term interpretation
is top under every valuation. -/
def AlgebraValid {A : Type} [BooleanAlgebra A] (B : BooleanSemigroup A)
    (φ : Formula ℕ) : Prop :=
  ∀ v : ℕ → A, algebraEval B v φ = ⊤

/-- **The variety of a logic.** The variety `V_L`: associative Boolean algebras with operators
validating every formula of `L`. Its carriers, like the carriers in `K2` and `AK2`, range over
universe zero. -/
def InVariety (L : Set (Formula ℕ)) {A : Type} [BooleanAlgebra A]
    (B : BooleanSemigroup A) : Prop :=
  ∀ φ ∈ L, AlgebraValid B φ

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

private theorem consequence (L : Set (Formula ℕ)) (hL : IsNormal L)
    (p q : Formula ℕ) (hp : p ∈ L)
    (h : ∀ v, propositionalEval v p → propositionalEval v q) : q ∈ L := by
  apply hL.2.2.2.2.2.1 p q hp
  apply hL.1
  intro v
  change ¬propositionalEval v p ∨ propositionalEval v q
  have := h v
  tauto

private theorem consequence₂ (L : Set (Formula ℕ)) (hL : IsNormal L)
    (p q r : Formula ℕ) (hp : p ∈ L) (hq : q ∈ L)
    (h : ∀ v, propositionalEval v p → propositionalEval v q → propositionalEval v r) :
    r ∈ L := by
  apply hL.2.2.2.2.2.1 q r hq
  apply consequence L hL p (Proposition.imp q r) hp
  intro v hpv
  change ¬propositionalEval v q ∨ propositionalEval v r
  have := h v hpv
  tauto

private theorem consequence₃ (L : Set (Formula ℕ)) (hL : IsNormal L)
    (p q r s : Formula ℕ) (hp : p ∈ L) (hq : q ∈ L) (hr : r ∈ L)
    (h : ∀ v, propositionalEval v p → propositionalEval v q →
      propositionalEval v r → propositionalEval v s) : s ∈ L := by
  apply hL.2.2.2.2.2.1 r s hr
  apply consequence₂ L hL p q (Proposition.imp r s) hp hq
  intro v hpv hqv
  change ¬propositionalEval v r ∨ propositionalEval v s
  have := h v hpv hqv
  tauto

private theorem eval_imp (v : Formula ℕ → Prop) (p q : Formula ℕ) :
    propositionalEval v (Proposition.imp p q) ↔
      (propositionalEval v p → propositionalEval v q) := by
  change (¬propositionalEval v p ∨ propositionalEval v q) ↔ _
  tauto

private theorem eval_iff (v : Formula ℕ → Prop) (p q : Formula ℕ) :
    propositionalEval v (Proposition.iff p q) ↔
      (propositionalEval v p ↔ propositionalEval v q) := by
  change (¬(¬(¬propositionalEval v p ∨ propositionalEval v q) ∨
    ¬(¬propositionalEval v q ∨ propositionalEval v p))) ↔ _
  tauto

private theorem eval_and (v : Formula ℕ → Prop) (p q : Formula ℕ) :
    propositionalEval v (Proposition.and p q) ↔
      (propositionalEval v p ∧ propositionalEval v q) := by
  change (¬(¬propositionalEval v p ∨ ¬propositionalEval v q)) ↔ _
  tauto

private def logicalSetoid (L : Set (Formula ℕ)) (hL : IsNormal L) : Setoid (Formula ℕ) where
  r p q := Proposition.iff p q ∈ L
  iseqv := ⟨fun _ => hL.1 _ (by
    intro v
    simp only [eval_iff]), fun h => consequence L hL _ _ h (by
    intro v
    simp only [eval_iff]; tauto), fun h₁ h₂ => consequence₂ L hL _ _ _ h₁ h₂ (by
    intro v
    simp only [eval_iff]; tauto)⟩

private abbrev Lindenbaum (L : Set (Formula ℕ)) (hL : IsNormal L) :=
  Quotient (logicalSetoid L hL)

private def classOf (L : Set (Formula ℕ)) (hL : IsNormal L) (p : Formula ℕ) :
    Lindenbaum L hL := Quotient.mk _ p

private theorem class_eq (L : Set (Formula ℕ)) (hL : IsNormal L) (p q : Formula ℕ) :
    classOf L hL p = classOf L hL q ↔ Proposition.iff p q ∈ L := Quotient.eq

private instance quotientCompl (L : Set (Formula ℕ)) (hL : IsNormal L) :
    Compl (Lindenbaum L hL) := ⟨Quotient.map .not (fun {_ _} hp =>
  consequence L hL _ _ hp (by
    intro v
    simp only [eval_iff, propositionalEval]; tauto))⟩

private instance quotientSup (L : Set (Formula ℕ)) (hL : IsNormal L) :
    Max (Lindenbaum L hL) := ⟨Quotient.map₂ .or (fun {_ _} hp {_ _} hq =>
  consequence₂ L hL _ _ _ hp hq (by
    intro v
    simp only [eval_iff, propositionalEval]; tauto))⟩

private instance quotientInf (L : Set (Formula ℕ)) (hL : IsNormal L) :
    Min (Lindenbaum L hL) := ⟨Quotient.map₂ Proposition.and (fun {_ _} hp {_ _} hq =>
  consequence₂ L hL _ _ _ hp hq (by
    intro v
    simp only [eval_iff, eval_and]; tauto))⟩

private instance quotientBot (L : Set (Formula ℕ)) (hL : IsNormal L) :
    Bot (Lindenbaum L hL) := ⟨classOf L hL .false⟩

private instance quotientTop (L : Set (Formula ℕ)) (hL : IsNormal L) :
    Top (Lindenbaum L hL) := ⟨classOf L hL (.not .false)⟩

private instance quotientLE (L : Set (Formula ℕ)) (hL : IsNormal L) :
    LE (Lindenbaum L hL) := ⟨fun a b => Quotient.liftOn₂ a b
      (fun p q => Proposition.imp p q ∈ L) (by
        intro p q p' q' hp hq
        apply propext
        constructor
        · intro h
          apply consequence₃ L hL _ _ _ _ hp hq h
          intro v
          simp only [eval_iff, eval_imp]; tauto
        · intro h
          apply consequence₃ L hL _ _ _ _ hp hq h
          intro v
          simp only [eval_iff, eval_imp]; tauto)⟩

private instance quotientBooleanAlgebra (L : Set (Formula ℕ)) (hL : IsNormal L) :
    BooleanAlgebra (Lindenbaum L hL) where
  le := (· ≤ ·)
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  compl := Compl.compl
  top := ⊤
  bot := ⊥
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl
  le_refl a := Quotient.inductionOn a (fun _ => hL.1 _ (by
    intro v
    simp only [eval_imp]; tauto))
  le_trans a b c := Quotient.inductionOn₃ a b c (fun _ _ _ hp hq =>
    consequence₂ L hL _ _ _ hp hq (by
      intro v
      simp only [eval_imp]; tauto))
  le_antisymm a b := Quotient.inductionOn₂ a b (fun _ _ hp hq => Quotient.sound
    (consequence₂ L hL _ _ _ hp hq (by
      intro v
      simp only [eval_iff, eval_imp]; tauto)))
  le_sup_left a b := Quotient.inductionOn₂ a b (fun _ _ => hL.1 _ (by
    intro v
    simp only [eval_imp, propositionalEval]; tauto))
  le_sup_right a b := Quotient.inductionOn₂ a b (fun _ _ => hL.1 _ (by
    intro v
    simp only [eval_imp, propositionalEval]; tauto))
  inf_le_left a b := Quotient.inductionOn₂ a b (fun _ _ => hL.1 _ (by
    intro v
    simp only [eval_imp, eval_and]; tauto))
  inf_le_right a b := Quotient.inductionOn₂ a b (fun _ _ => hL.1 _ (by
    intro v
    simp only [eval_imp, eval_and]; tauto))
  le_sup_inf a b c := Quotient.inductionOn₃ a b c (fun _ _ _ => hL.1 _ (by
    intro v
    simp only [eval_imp, eval_and, propositionalEval]; tauto))
  inf_compl_le_bot a := Quotient.inductionOn a (fun _ => hL.1 _ (by
    intro v
    simp only [eval_imp, eval_and, propositionalEval]; tauto))
  top_le_sup_compl a := Quotient.inductionOn a (fun _ => hL.1 _ (by
    intro v
    simp only [eval_imp, propositionalEval]; tauto))
  le_top a := Quotient.inductionOn a (fun _ => hL.1 _ (by
    intro v
    simp only [eval_imp, propositionalEval]; tauto))
  bot_le a := Quotient.inductionOn a (fun _ => hL.1 _ (by
    intro v
    simp only [eval_imp, propositionalEval]; tauto))
  sup_le a b c := Quotient.inductionOn₃ a b c (fun _ _ _ hp hq =>
    consequence₂ L hL _ _ _ hp hq (by
      intro v
      simp only [eval_imp, propositionalEval]; tauto))
  le_inf a b c := Quotient.inductionOn₃ a b c (fun _ _ _ hp hq =>
    consequence₂ L hL _ _ _ hp hq (by
      intro v
      simp only [eval_imp, eval_and]; tauto))

private theorem imp_of_equiv (L : Set (Formula ℕ)) (hL : IsNormal L)
    (p q : Formula ℕ) (h : Proposition.iff p q ∈ L) : Proposition.imp p q ∈ L :=
  consequence L hL _ _ h (by
    intro v
    simp only [eval_iff, eval_imp]
    tauto)

private theorem equiv_of_imps (L : Set (Formula ℕ)) (hL : IsNormal L)
    (p q : Formula ℕ) (h : Proposition.imp p q ∈ L) (h' : Proposition.imp q p ∈ L) :
    Proposition.iff p q ∈ L :=
  consequence₂ L hL _ _ _ h h' (by
    intro v
    simp only [eval_imp, eval_iff]
    tauto)

private theorem diamond_congr (L : Set (Formula ℕ)) (hL : IsNormal L)
    (p p' q q' : Formula ℕ) (hp : Proposition.iff p p' ∈ L)
    (hq : Proposition.iff q q' ∈ L) :
    Proposition.iff (binaryDiamond p q) (binaryDiamond p' q') ∈ L := by
  apply (logicalSetoid L hL).trans (b := binaryDiamond p' q)
  · apply equiv_of_imps L hL
    · exact hL.2.2.2.2.2.2.2.1 p p' q (imp_of_equiv L hL p p' hp)
    · exact hL.2.2.2.2.2.2.2.1 p' p q
        (imp_of_equiv L hL p' p ((logicalSetoid L hL).symm hp))
  · apply equiv_of_imps L hL
    · exact hL.2.2.2.2.2.2.2.2 q q' p' (imp_of_equiv L hL q q' hq)
    · exact hL.2.2.2.2.2.2.2.2 q' q p'
        (imp_of_equiv L hL q' q ((logicalSetoid L hL).symm hq))

private theorem substitute_iff (σ : ℕ → Formula ℕ) (p q : Formula ℕ) :
    substitute σ (Proposition.iff p q) =
      Proposition.iff (substitute σ p) (substitute σ q) := rfl

private theorem substitute_diamond (σ : ℕ → Formula ℕ) (p q : Formula ℕ) :
    substitute σ (binaryDiamond p q) =
      binaryDiamond (substitute σ p) (substitute σ q) := by
  unfold binaryDiamond
  change Proposition.triangle () (fun i => substitute σ (inputs p q i)) = _
  congr 1
  funext i
  cases i <;> rfl

private def quotientSemigroup (L : Set (Formula ℕ)) (hL : IsAssociativeNormal L) :
    BooleanSemigroup (Lindenbaum L hL.1) where
  product := Quotient.map₂ binaryDiamond
    (fun {_ _} hp {_ _} hq => diamond_congr L hL.1 _ _ _ _ hp hq)
  sup_left a b c := Quotient.inductionOn₃ a b c (fun p q r =>
    Quotient.sound (hL.1.2.1 p q r))
  sup_right a b c := Quotient.inductionOn₃ a b c (fun p q r =>
    Quotient.sound (hL.1.2.2.1 p q r))
  bot_left a := Quotient.inductionOn a (fun p => Quotient.sound (hL.1.2.2.2.1 p))
  bot_right a := Quotient.inductionOn a (fun p => Quotient.sound (hL.1.2.2.2.2.1 p))
  assoc a b c := Quotient.inductionOn₃ a b c (fun p q r => by
    apply Quotient.sound
    have h := hL.1.2.2.2.2.2.2.1
      (fun n => if n = 0 then p else if n = 1 then q else r) associativityAxiom hL.2
    change Proposition.iff (binaryDiamond (binaryDiamond p q) r)
      (binaryDiamond p (binaryDiamond q r)) ∈ L
    simpa [associativityAxiom, substitute_iff, substitute_diamond, substitute] using h)

private theorem class_top (L : Set (Formula ℕ)) (hL : IsNormal L) (p : Formula ℕ) :
    classOf L hL p = ⊤ ↔ p ∈ L := by
  change (classOf L hL p = classOf L hL (.not .false)) ↔ p ∈ L
  rw [class_eq]
  constructor
  · intro h
    apply consequence L hL _ _ h
    intro v
    simp only [eval_iff, propositionalEval]
    tauto
  · intro h
    apply consequence L hL _ _ h
    intro v
    simp only [eval_iff, propositionalEval]
    tauto

private theorem eval_class (L : Set (Formula ℕ)) (hL : IsAssociativeNormal L)
    (σ : ℕ → Formula ℕ) (p : Formula ℕ) :
    algebraEval (quotientSemigroup L hL) (fun n => classOf L hL.1 (σ n)) p =
      classOf L hL.1 (substitute σ p) := by
  induction p with
  | atom n => rfl
  | false => rfl
  | not p ih =>
    change (algebraEval _ _ p)ᶜ = _
    rw [ih]
    rfl
  | or p q ihp ihq =>
    change algebraEval _ _ p ⊔ algebraEval _ _ q = _
    rw [ihp, ihq]
    rfl
  | triangle op args ih =>
    cases op
    change (quotientSemigroup L hL).product (algebraEval _ _ (args false))
      (algebraEval _ _ (args true)) = _
    rw [ih false, ih true]
    apply congrArg (classOf L hL.1)
    unfold binaryDiamond
    congr 1
    funext i
    cases i <;> rfl

private theorem quotient_inVariety (L : Set (Formula ℕ)) (hL : IsAssociativeNormal L) :
    InVariety L (quotientSemigroup L hL) := by
  intro p hp v
  let σ : ℕ → Formula ℕ := fun n => Quotient.out (v n)
  have hv : (fun n => classOf L hL.1 (σ n)) = v := by
    funext n
    exact Quotient.out_eq (v n)
  rw [← hv, eval_class]
  exact (class_top L hL.1 _).mpr (hL.1.2.2.2.2.2.2.1 σ p hp)

private theorem substitute_id (p : Formula ℕ) :
    substitute (fun n => Proposition.atom n) p = p := by
  induction p with
  | atom n => rfl
  | false => rfl
  | not p ih => exact congrArg Proposition.not ih
  | or p q ihp ihq => exact congrArg₂ Proposition.or ihp ihq
  | triangle op args ih =>
    change Proposition.triangle op (fun i => substitute _ (args i)) = _
    congr 1
    funext i
    exact ih i

private theorem formula_equivalence (L : Set (Formula ℕ)) (hL : IsAssociativeNormal L)
    (p : Formula ℕ) : p ∈ L ↔ EquationalTheory L (formulaToEquation p) := by
  constructor
  · intro hp A _ B hB v
    exact (hB p hp v).trans (by simp [formulaToEquation, algebraEval])
  · intro h
    have he := h (Lindenbaum L hL.1) (quotientSemigroup L hL)
      (quotient_inVariety L hL) (fun n => classOf L hL.1 (.atom n))
    change algebraEval _ _ p = ⊤ at he
    rw [eval_class, substitute_id] at he
    exact (class_top L hL.1 p).mp he

private theorem algebra_iff_top (A : Type) [BooleanAlgebra A] (B : BooleanSemigroup A)
    (v : ℕ → A) (p q : Formula ℕ) :
    algebraEval B v (Proposition.iff p q) = ⊤ ↔ algebraEval B v p = algebraEval B v q := by
  change (((algebraEval B v p)ᶜ ⊔ algebraEval B v q)ᶜ ⊔
    ((algebraEval B v q)ᶜ ⊔ algebraEval B v p)ᶜ)ᶜ = ⊤ ↔ _
  rw [compl_eq_top, sup_eq_bot_iff, compl_eq_bot, compl_eq_bot,
    sup_comm (algebraEval B v p)ᶜ, sup_comm (algebraEval B v q)ᶜ,
    ← himp_eq, ← himp_eq, himp_eq_top_iff, himp_eq_top_iff]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨le_of_eq h, le_of_eq h.symm⟩⟩

private theorem equation_equivalence (L : Set (Formula ℕ)) (hL : IsAssociativeNormal L)
    (e : Equation) : EquationalTheory L e ↔ equationToFormula e ∈ L := by
  rw [formula_equivalence L hL]
  constructor
  · intro h A _ B hB v
    change algebraEval B v (Proposition.iff e.1 e.2) =
      algebraEval B v (.not .false)
    simpa only [algebraEval, compl_bot] using (algebra_iff_top A B v e.1 e.2).mpr (h A B hB v)
  · intro h A _ B hB v
    apply (algebra_iff_top A B v e.1 e.2).mp
    have he := h A B hB v
    simpa only [formulaToEquation, equationToFormula, algebraEval, compl_bot] using he

private def notCode (a : ℕ) : ℕ := Nat.pair 2 a

private def orCode (a b : ℕ) : ℕ := Nat.pair 3 (Nat.pair a b)

private def impCode (a b : ℕ) : ℕ := orCode (notCode a) b

private def iffCode (a b : ℕ) : ℕ :=
  notCode (orCode (notCode (impCode a b)) (notCode (impCode b a)))

private theorem computable_notCode (f : ℕ → ℕ) (hf : Computable f) :
    Computable (fun n => notCode (f n)) :=
  Primrec₂.natPair.to_comp.comp (Computable.const 2) hf

private theorem computable_orCode (f g : ℕ → ℕ) (hf : Computable f) (hg : Computable g) :
    Computable (fun n => orCode (f n) (g n)) :=
  Primrec₂.natPair.to_comp.comp (Computable.const 3) (Primrec₂.natPair.to_comp.comp hf hg)

private theorem computable_impCode (f g : ℕ → ℕ) (hf : Computable f) (hg : Computable g) :
    Computable (fun n => impCode (f n) (g n)) :=
  computable_orCode _ _ (computable_notCode _ hf) hg

private theorem computable_iffCode (f g : ℕ → ℕ) (hf : Computable f) (hg : Computable g) :
    Computable (fun n => iffCode (f n) (g n)) :=
  computable_notCode _ (computable_orCode _ _
    (computable_notCode _ (computable_impCode _ _ hf hg))
    (computable_notCode _ (computable_impCode _ _ hg hf)))

/-- **Effective translation between a logic and its equational theory.** For an associative
normal modal logic `L`, the translations `φ ↦ (φ ≈ ⊤)` and `(s ≈ t) ↦ (s ↔ t)` are computable
on codes and preserve validity in both directions: `φ ∈ L` exactly when `φ ≈ ⊤` holds in `V_L`,
and `s ≈ t` holds in `V_L` exactly when `s ↔ t ∈ L`.

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256; Proposition 2.3, numbered as in
https://arxiv.org/abs/2506.16366v2. -/
public theorem effectiveEquivalence_of_isAssociativeNormal (L : Set (Formula ℕ))
    (hL : IsAssociativeNormal L) : EffectiveEquivalence L := by
  refine ⟨fun n => Nat.pair n (formulaCode (.not .false)),
    fun n => iffCode n.unpair.1 n.unpair.2,
    Primrec₂.natPair.to_comp.comp Computable.id (Computable.const _),
    computable_iffCode _ _ (Computable.fst.comp Computable.unpair)
      (Computable.snd.comp Computable.unpair), ?_, ?_,
    formula_equivalence L hL, equation_equivalence L hL⟩
  · intro p
    rfl
  · intro e
    simp only [equationCode, Nat.unpair_pair]
    rfl

end AssociativeModalLogic.Wanted
