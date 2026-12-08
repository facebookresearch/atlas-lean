/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Bounds.Basic

/-!
# Normal polymodal logic

Modal formulas over a finite signature of unary modalities, and the normal
modal logics in that signature with their least logic, extensions, finite
axiomatizability, and the inconsistent logic.
-/

@[expose] public section

namespace NormalPolymodalLogic.Wanted

universe u

/-- **Modal formulas.** For a signature `I` of unary modalities, the modal formulas are
generated from the propositional variables `p₀, p₁, …` (indexed by `ℕ`) by negation,
disjunction, and the boxes `□ᵢ` for `i ∈ I`. -/
inductive Formula (I : Type u) : Type u where
  | var : ℕ → Formula I
  | neg : Formula I → Formula I
  | or : Formula I → Formula I → Formula I
  | box : I → Formula I → Formula I

namespace Formula

variable {I : Type u}

/-- **Implication.** `φ → ψ` is `¬φ ∨ ψ`. -/
def imp (φ ψ : Formula I) : Formula I := .or (.neg φ) ψ

/-- **Conjunction.** `φ ∧ ψ` is `¬(¬φ ∨ ¬ψ)`. -/
def and (φ ψ : Formula I) : Formula I := .neg (.or (.neg φ) (.neg ψ))

/-- **Truth.** `⊤` is `p₀ ∨ ¬p₀`. -/
def top : Formula I := .or (.var 0) (.neg (.var 0))

/-- **Falsity.** `⊥` is `¬⊤`. -/
def bot : Formula I := .neg top

/-- **Possibility.** `◇ᵢ φ` abbreviates `¬□ᵢ ¬φ`. -/
def dia (i : I) (φ : Formula I) : Formula I := .neg (.box i (.neg φ))

/-- **Propositional evaluation.** Evaluate a formula propositionally, treating variables and
whole box-subformulas as independent atoms. -/
def propositionalEval (v : Formula I → Prop) : Formula I → Prop
  | .var n => v (.var n)
  | .neg φ => ¬propositionalEval v φ
  | .or φ ψ => propositionalEval v φ ∨ propositionalEval v ψ
  | .box i φ => v (.box i φ)

/-- **Uniform substitution.** Substitute formulas for propositional variables. -/
def substitute (σ : ℕ → Formula I) : Formula I → Formula I
  | .var n => σ n
  | .neg φ => .neg (substitute σ φ)
  | .or φ ψ => .or (substitute σ φ) (substitute σ ψ)
  | .box i φ => .box i (substitute σ φ)

/-- **Distribution axiom.** For `i ∈ I`, the axiom `□ᵢ(p₀ → p₁) → (□ᵢ p₀ → □ᵢ p₁)`. -/
def kAxiom (i : I) : Formula I :=
  imp (.box i (imp (.var 0) (.var 1)))
    (imp (.box i (.var 0)) (.box i (.var 1)))

end Formula

/-- **Normal polymodal logics and their associated notions.** Bundles the normality predicate
with its defining conditions, the least logic `𝐊_I`, extensions `𝐊_I ⊕ Σ`, finite
axiomatizability, and the inconsistent logic. -/
structure NormalPolymodalLogicSpec (I : Type u) [Finite I] where
  /-- Whether a set of formulas is a normal modal logic. -/
  isNormal : Set (Formula I) → Prop
  /-- A set of formulas is a normal modal logic exactly when it contains all classical
  propositional tautologies and every distribution axiom, and is closed under modus ponens,
  uniform substitution, and necessitation for each modality. -/
  isNormal_iff : ∀ L : Set (Formula I),
    isNormal L ↔
      (∀ φ, (∀ v, Formula.propositionalEval v φ) → φ ∈ L) ∧
      (∀ i, Formula.kAxiom (I := I) i ∈ L) ∧
      (∀ φ ψ, φ ∈ L → Formula.imp φ ψ ∈ L → ψ ∈ L) ∧
      (∀ (σ : ℕ → Formula I) φ, φ ∈ L → Formula.substitute σ φ ∈ L) ∧
      (∀ i φ, φ ∈ L → Formula.box i φ ∈ L)
  /-- The least normal modal logic `𝐊_I`. -/
  leastLogic : Set (Formula I)
  /-- `𝐊_I` is the least normal modal logic. -/
  leastLogic_spec : IsLeast { L | isNormal L } leastLogic
  /-- The least normal modal logic containing `Σ`, written `𝐊_I ⊕ Σ`. -/
  extension : Set (Formula I) → Set (Formula I)
  /-- `𝐊_I ⊕ Σ` is the least normal modal logic containing `Σ`. -/
  extension_spec : ∀ Extra : Set (Formula I),
    IsLeast { L | isNormal L ∧ Extra ⊆ L } (extension Extra)
  /-- Whether a logic is finitely axiomatizable. -/
  isFinitelyAxiomatizable : Set (Formula I) → Prop
  /-- A logic is finitely axiomatizable exactly when it is `𝐊_I ⊕ Σ` for some finite `Σ`. -/
  isFinitelyAxiomatizable_iff : ∀ L : Set (Formula I),
    isFinitelyAxiomatizable L ↔ ∃ Extra : Finset (Formula I), extension ↑Extra = L
  /-- The inconsistent logic. -/
  inconsistentLogic : Set (Formula I)
  /-- The inconsistent logic is the set of all formulas. -/
  inconsistentLogic_spec : inconsistentLogic = Set.univ

/-- **Normal polymodal logic.** In a finite signature `I` of unary modalities, a normal modal
logic is a set of formulas containing all classical propositional tautologies and each
distribution axiom `□ᵢ(p₀ → p₁) → (□ᵢ p₀ → □ᵢ p₁)`, closed under modus ponens, uniform
substitution, and necessitation for each `i`. `𝐊_I` is the least such logic; `𝐊_I ⊕ Σ` is the
least such logic containing `Σ`. A logic is finitely axiomatizable when it is `𝐊_I ⊕ Σ` for
finite `Σ`. The inconsistent logic is the set of all formulas.

Sources: S. K. Thomason, "Undecidability of the Completeness Problem of Modal Logic", in
_Universal Algebra and Applications_, Banach Center Publications 9, 341–345 (1982),
https://doi.org/10.4064/%2D9-1-341-345, p. 341 (signature, axioms, and rules), and p. 344 (use of
the inconsistent logic); W. H. Holliday and T. Litak, "Complete Additivity and Modal
Incompleteness", _The Review of Symbolic Logic_ 12(3), 487–535 (2019),
https://doi.org/10.1017/S1755020317000259, authors' copy dated June 15, 2019,
https://arxiv.org/abs/1809.07542v2, §2, pp. 6–7 (propositional variables, normality in each
modality and closing a set of axioms). -/
public def_wanted normalPolymodalLogic (I : Type u) [Finite I] : NormalPolymodalLogicSpec I

end NormalPolymodalLogic.Wanted
