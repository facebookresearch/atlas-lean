/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.LengthMinimalWordSolutions

/-! # Tests of length-minimal word-equation solutions -/

namespace Cslib.AutomatedReasoning.StringConstraints.WordEq

private def repeated : WordEq Bool Nat := ⟨[.inr 0, .inr 0], [.inr 0, .inr 0]⟩

private def single (b : Bool) (i : Nat) : List Bool := if i = 0 then [b] else []

private theorem single_nonerasing (b : Bool) : repeated.NonerasingSolution (single b) := by
  refine ⟨rfl, ?_⟩
  intro i
  by_cases h : i = 0 <;> simp [single, repeated, Occurs, h]

-- Two occurrences of the same variable both contribute to the common solution length.
private theorem single_minimal (b : Bool) : repeated.IsLengthMinimal (single b) := by
  refine ⟨single_nonerasing b, fun τ hτ => ?_⟩
  have hn := (hτ.2 0).2 (by simp [Occurs, repeated])
  have hlen : 0 < (τ 0).length := List.length_pos_iff.mpr hn
  simp only [repeated, evalWord, List.flatMap_cons, List.flatMap_nil, Sum.elim_inr,
    List.append_nil, List.length_append, single, ↓reduceIte, List.length_singleton]
  omega

-- Length-minimality does not imply uniqueness, even though the minimum length is unique.
example : repeated.IsLengthMinimal (single false) ∧ repeated.IsLengthMinimal (single true) ∧
    single false ≠ single true := by
  refine ⟨single_minimal false, single_minimal true, ?_⟩
  intro he
  have h := congrFun he 0
  simp [single] at h

-- The variable type can be infinite. The convention on unused images makes finiteness possible.
example : Set.Finite {σ | repeated.IsLengthMinimal σ} := repeated.finite_isLengthMinimal

example : ¬ repeated.NonerasingSolution (fun _ => [true]) := by
  intro h
  have hocc := (h.2 1).1 (by simp)
  simp [Occurs, repeated] at hocc

private def rightOnly : WordEq Bool Nat := ⟨[.inl false], [.inr 0]⟩

example : rightOnly.NonerasingSolution (single false) := by
  refine ⟨rfl, ?_⟩
  intro i
  by_cases h : i = 0 <;> simp [single, rightOnly, Occurs, h]

-- Deletion preserves side, order, multiplicity, constants, and the other variables.
example :
    let e : WordEq Bool Nat :=
      ⟨[.inr 0, .inl true, .inr 1, .inr 0, .inr 1], [.inl false, .inr 0, .inr 2]⟩
    (e.eraseVars {0}).lhs = [.inl true, .inr 1, .inr 1] ∧
      (e.eraseVars {0}).rhs = [.inl false, .inr 2] := by decide +kernel

private def mustErase : WordEq Bool Nat := ⟨[.inr 0], []⟩

example : ¬ ∃ σ, mustErase.NonerasingSolution σ := by
  rintro ⟨σ, h⟩
  have hn := (h.2 0).2 (by simp [Occurs, mustErase])
  exact hn (by simpa [mustErase, Satisfies, evalWord] using h.1)

private theorem erased_nonerasing : (mustErase.eraseVars {0}).NonerasingSolution (fun _ => []) := by
  refine ⟨rfl, ?_⟩
  intro i
  rw [occurs_eraseVars]
  simp [Occurs, mustErase]

example : ∃ σ, mustErase.Satisfies σ :=
  mustErase.exists_satisfies_iff_eraseVars.mpr
    ⟨{0}, by simp [Occurs, mustErase], fun _ => [], erased_nonerasing⟩

end Cslib.AutomatedReasoning.StringConstraints.WordEq
