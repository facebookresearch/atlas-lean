/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.OneTerminalWithNegation

open Cslib.AutomatedReasoning.StringConstraints
open Cslib.AutomatedReasoning.WordEquationsWithLength
open Cslib.AutomatedReasoning.WordEquationsWithLength.OneTerminalWithNegationWanted

namespace OneTerminalWithNegationTest

/-- The equation `x₀ = b a` over the letters `a = 0` and `b = 1`, in one variable. -/
def eqBA : WordEq (Fin 2) (Fin 1) := ⟨[.inr 0], [.inl 1, .inl 0]⟩

/-- The length equality `|x₀| - 2 = 0`. -/
def lenTwo : LinearExpr 1 := ⟨-2, [(0, 1)]⟩

/-- The length equality `|x₀| - 3 = 0`. -/
def lenThree : LinearExpr 1 := ⟨-3, [(0, 1)]⟩

/-- The type of reductions over the two-letter alphabet. -/
abbrev Reduction : Type :=
  (n : ℕ) → WordEq (Fin 2) (Fin n) → List (LinearExpr n) → OneTerminalOutput 1 n

/-- `x₀ = b a` with `|x₀| = 2` is solved by `x₀ := b a`. -/
theorem eqBA_lenTwo_satisfiable :
    (⟨eqBA, some (.system [lenTwo]), []⟩ : ConstrainedWordEquation 1 1).Satisfiable := by
  rw [satisfiable_length]
  refine ⟨fun _ => [1, 0], rfl, ?_⟩
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc
  simp [LinearExpr.Holds, LinearExpr.eval, lenTwo]

/-- `x₀ = b a` with `|x₀| = 3` has no solution. -/
theorem eqBA_lenThree_unsatisfiable :
    ¬ (⟨eqBA, some (.system [lenThree]), []⟩ : ConstrainedWordEquation 1 1).Satisfiable := by
  rw [satisfiable_length]
  rintro ⟨σ, heq, hlen⟩
  have hσ : σ 0 = [1, 0] := by simpa [WordEq.Satisfies, evalWord, eqBA] using heq
  have h3 : lenThree.Holds fun i => (σ i).length := hlen lenThree (by simp)
  have hi : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim i 0
  simp [LinearExpr.Holds, LinearExpr.eval, lenThree, hi, hσ] at h3

/-- The reduction is computed by a finite multi-stack machine on the binary encodings. -/
example : ∃ reduce : Reduction,
    Nonempty (Turing.TM2Computable (encodeInput 1) (encodeOutput 1)
      (fun p : LengthInput 1 => ⟨p.1, reduce p.1 p.2.1 p.2.2⟩)) :=
  (negation_reduces_length_constraints_to_one_terminal 1 le_rfl 0).imp fun _ h => h.1

/-- After reducing `x₀ = b a` with `|x₀| = 2`, the letter `b` occurs in no equation or
disequation. -/
example : ∃ reduce : Reduction,
    ∀ q ∈ (reduce 1 eqBA [lenTwo]).2.1 ++ (reduce 1 eqBA [lenTwo]).2.2.1,
      Sum.inl 1 ∉ q.lhs ++ q.rhs := by
  obtain ⟨reduce, -, h⟩ := negation_reduces_length_constraints_to_one_terminal 1 le_rfl 0
  refine ⟨reduce, fun q hq hb => ?_⟩
  exact absurd ((h 1 eqBA [lenTwo]).1 q hq 1 hb) (by decide)

/-- The reduced length system still contains `|x₀| - 2 = 0`, transported to the larger
variable context. -/
example : ∃ reduce : Reduction,
    extendLengthExpr 1 (reduce 1 eqBA [lenTwo]).1 lenTwo ∈ (reduce 1 eqBA [lenTwo]).2.2.2 := by
  obtain ⟨reduce, -, h⟩ := negation_reduces_length_constraints_to_one_terminal 1 le_rfl 0
  exact ⟨reduce, (h 1 eqBA [lenTwo]).2.1 lenTwo (List.mem_singleton_self _)⟩

/-- The reduction of a satisfiable instance is satisfiable. -/
example : ∃ reduce : Reduction,
    ∃ σ : Fin (1 + (reduce 1 eqBA [lenTwo]).1) → List (Fin 2),
      (∀ q ∈ (reduce 1 eqBA [lenTwo]).2.1, q.Satisfies σ) ∧
      (∀ q ∈ (reduce 1 eqBA [lenTwo]).2.2.1, ¬ q.Satisfies σ) ∧
      (LengthConstraint.system (reduce 1 eqBA [lenTwo]).2.2.2).Realize
        (fun i => (σ i).length) := by
  obtain ⟨reduce, -, h⟩ := negation_reduces_length_constraints_to_one_terminal 1 le_rfl 0
  exact ⟨reduce, (h 1 eqBA [lenTwo]).2.2.mpr eqBA_lenTwo_satisfiable⟩

/-- The reduction of an unsatisfiable instance is unsatisfiable. -/
example : ∃ reduce : Reduction,
    ¬ ∃ σ : Fin (1 + (reduce 1 eqBA [lenThree]).1) → List (Fin 2),
      (∀ q ∈ (reduce 1 eqBA [lenThree]).2.1, q.Satisfies σ) ∧
      (∀ q ∈ (reduce 1 eqBA [lenThree]).2.2.1, ¬ q.Satisfies σ) ∧
      (LengthConstraint.system (reduce 1 eqBA [lenThree]).2.2.2).Realize
        (fun i => (σ i).length) := by
  obtain ⟨reduce, -, h⟩ := negation_reduces_length_constraints_to_one_terminal 1 le_rfl 0
  exact ⟨reduce, fun hs => eqBA_lenThree_unsatisfiable ((h 1 eqBA [lenThree]).2.2.mp hs)⟩

/-- Over three letters with the constant `c = 2`, the reduced equations of `x₀ = b a` use
no letter other than `c`. -/
example : ∃ reduce : (n : ℕ) → WordEq (Fin 3) (Fin n) → List (LinearExpr n) →
      OneTerminalOutput 2 n,
    ∀ q ∈ (reduce 1 ⟨[.inr 0], [.inl 1, .inl 0]⟩ []).2.1, ∀ b : Fin 3,
      Sum.inl b ∈ q.lhs ++ q.rhs → b = 2 := by
  obtain ⟨reduce, -, h⟩ := negation_reduces_length_constraints_to_one_terminal 2 (by decide) 2
  exact ⟨reduce, fun q hq => (h 1 _ []).1 q (List.mem_append_left _ hq)⟩

end OneTerminalWithNegationTest
