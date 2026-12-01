/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Syntax

/-!
# Propositional calculi with modus ponens and substitution

A calculus has finitely many axioms, and derives formulas from them by modus ponens and uniform
substitution. We use Mathlib's ranked term syntax and simultaneous substitution: the function
symbols are connectives, a designated binary symbol is implication, and variables are indexed by
`ℕ`. Relation symbols play no role in this syntax. The definitions allow any ranked signature,
including the finite signatures of the recognizing problems.

See Bokov, [*Undecidable problems for propositional calculi with implication*][bokov16],
Section 2, for the preorder and four recognizing problems. For the intuitionistic and classical
implicational axioms, see Bokov's [paper on recognizing axiomatizations][bokov15], Section 2.

[bokov16]: https://arxiv.org/abs/1502.00978v1
[bokov15]: https://arxiv.org/abs/1407.7010v1
-/

@[expose] public section

open FirstOrder

namespace Cslib.Logic

/-- A finite axiom collection over a ranked connective signature with a chosen implication.
Order and repetitions in the list of axioms do not affect derivability. -/
structure PropositionalCalculus {L : Language} (imp : L.Functions 2) where
  /-- The formulas available as axioms. -/
  axioms : List (L.Term ℕ)

namespace PropositionalCalculus

variable {L : Language} {imp : L.Functions 2}

/-- Derivability from the axioms by modus ponens and simultaneous substitution. -/
inductive Derives (P : PropositionalCalculus imp) : L.Term ℕ → Prop where
  | axiom {A : L.Term ℕ} : A ∈ P.axioms → Derives P A
  | mp {A B : L.Term ℕ} : Derives P A → Derives P (imp.apply₂ A B) → Derives P B
  | subst {A : L.Term ℕ} (σ : ℕ → L.Term ℕ) : Derives P A → Derives P (A.subst σ)

/-- The set of all theorems of a calculus. -/
def theoremSet (P : PropositionalCalculus imp) : Set (L.Term ℕ) := {A | P.Derives A}

/-- One calculus is below another when each of its theorems is a theorem of the other. -/
instance : Preorder (PropositionalCalculus imp) where
  le P Q := P.theoremSet ⊆ Q.theoremSet
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans

/-- To compare two calculi, it suffices to derive every axiom of the smaller calculus. -/
theorem le_iff_derives_axioms {P Q : PropositionalCalculus imp} :
    P ≤ Q ↔ ∀ A ∈ P.axioms, Q.Derives A := by
  constructor
  · intro h A hA
    exact h (Derives.axiom hA)
  · intro h A hA
    change Q.Derives A
    induction hA with
    | «axiom» hm => exact h _ hm
    | mp _ _ ha hab => exact Derives.mp ha hab
    | subst σ _ ha => exact Derives.subst σ ha

/-- `Drv`: every theorem of the input calculus is derivable in the reference calculus. -/
def RecognizesDerivations (reference input : PropositionalCalculus imp) : Prop := input ≤ reference

/-- `Ext`: the input calculus extends the reference calculus. -/
def RecognizesExtensions (reference input : PropositionalCalculus imp) : Prop := reference ≤ input

/-- `Axm`: the input calculus axiomatizes exactly the reference theorems. -/
def RecognizesAxiomatizations (reference input : PropositionalCalculus imp) : Prop :=
  input.theoremSet = reference.theoremSet

/-- `Cmpl`: given that the reference derives every input theorem, the input derives every
reference theorem. The subtype makes the promise part of the input. -/
def RecognizesCompleteness (reference : PropositionalCalculus imp)
    (input : {P : PropositionalCalculus imp // P ≤ reference}) : Prop := reference ≤ input.val

/-- The pure implicational signature has exactly one binary symbol and no other symbols. -/
def implicationalLanguage : Language.{0, 0} :=
  ⟨fun n ↦ if n = 2 then Unit else Empty, fun _ ↦ Empty⟩

/-- The sole binary connective of the pure implicational signature. -/
def implication : implicationalLanguage.Functions 2 := ()

/-- The axioms `x → (y → x)` and `(x → (y → z)) → ((x → y) → (x → z))`. -/
def intuitionisticImplicational : PropositionalCalculus implication :=
  let x : implicationalLanguage.Term ℕ := .var 0
  let y : implicationalLanguage.Term ℕ := .var 1
  let z : implicationalLanguage.Term ℕ := .var 2
  let arr := implication.apply₂
  ⟨[arr x (arr y x), arr (arr x (arr y z)) (arr (arr x y) (arr x z))]⟩

/-- The classical implicational axioms add Peirce's law `((x → y) → x) → x`. -/
def classicalImplicational : PropositionalCalculus implication :=
  let x : implicationalLanguage.Term ℕ := .var 0
  let y : implicationalLanguage.Term ℕ := .var 1
  let arr := implication.apply₂
  ⟨arr (arr (arr x y) x) x :: intuitionisticImplicational.axioms⟩

/-- The classical implicational calculus extends the intuitionistic one. -/
theorem intuitionisticImplicational_le_classicalImplicational :
    intuitionisticImplicational ≤ classicalImplicational := by
  apply le_iff_derives_axioms.mpr
  intro A hA
  exact Derives.axiom (List.mem_cons_of_mem _ hA)

end PropositionalCalculus

end Cslib.Logic
