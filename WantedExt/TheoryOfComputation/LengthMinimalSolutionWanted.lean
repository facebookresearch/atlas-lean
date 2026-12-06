/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.AutomatedReasoning.StringConstraints.WordEquations
public import Mathlib.Data.Set.Finite.List

@[expose] public section

namespace Cslib.AutomatedReasoning.StringConstraints

/-- Delete every occurrence of a variable in `Y` from both sides of the equation,
preserving letters and the order and multiplicity of retained symbols. -/
noncomputable def WordEq.eraseVars {α V : Type*} (Y : Set V)
    (e : WordEq α V) : WordEq α V := by
  classical
  let keep : α ⊕ V → Bool := Sum.elim (fun _ => true) (fun X => decide (X ∉ Y))
  exact ⟨e.lhs.filter keep, e.rhs.filter keep⟩

/-- A nonerasing solution has nonempty images for variables occurring on either
side of the equation and empty images for unused variables. -/
def WordEq.IsNonerasingSolution {α V : Type*} (σ : V → List α)
    (e : WordEq α V) : Prop :=
  e.Satisfies σ ∧
    (∀ X, Sum.inr X ∈ e.lhs ++ e.rhs → σ X ≠ []) ∧
    (∀ X, Sum.inr X ∉ e.lhs ++ e.rhs → σ X = [])

/-- A length-minimal solution minimizes the common evaluated-word length among
nonerasing solutions. This length, conventionally denoted `N`, is
`(evalWord σ e.lhs).length`. -/
def WordEq.IsLengthMinimalSolution {α V : Type*} (σ : V → List α)
    (e : WordEq α V) : Prop :=
  e.IsNonerasingSolution σ ∧
    ∀ τ : V → List α, e.IsNonerasingSolution τ →
      (evalWord σ e.lhs).length ≤ (evalWord τ e.lhs).length

/-- Over finite, disjoint letter and variable alphabets (represented by `α ⊕ V`),
an equation has a possibly erasing solution exactly when deleting some set of
variables yields an equation with a nonerasing solution. An equation admitting a
nonerasing solution has a nonempty finite set of length-minimal solutions.
Unused variables have empty images, and minimality compares solution-word lengths,
rather than the sum of variable-image lengths.

Sources: Artur Jeż, "Recompression: a simple and powerful technique for word
equations", Section 2, https://arxiv.org/abs/1203.3705v3; and "Word Equations in
Nondeterministic Linear Space", Section 2 ("Notions"),
https://doi.org/10.4230/LIPIcs.ICALP.2017.95. -/
public theorem_wanted lengthMinimalSolutions_nonempty_finite
    {α V : Type*} [Finite α] [Finite V] (e : WordEq α V) :
    ((∃ σ : V → List α, e.Satisfies σ) ↔
      ∃ Y : Set V, ∃ τ : V → List α, (e.eraseVars Y).IsNonerasingSolution τ) ∧
    ((∃ σ : V → List α, e.IsNonerasingSolution σ) →
      {σ : V → List α | e.IsLengthMinimalSolution σ}.Nonempty ∧
        {σ : V → List α | e.IsLengthMinimalSolution σ}.Finite)

end Cslib.AutomatedReasoning.StringConstraints
