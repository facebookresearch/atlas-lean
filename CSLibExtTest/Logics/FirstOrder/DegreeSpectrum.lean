/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.DegreeSpectrum

open FirstOrder FirstOrder.Language Cslib.ComputableModelTheory
open scoped FirstOrder

-- The pure equality language has no nonlogical symbols to number.
private instance emptyCoding : Primcodable (Σ _ : ℕ, Empty) :=
  Primcodable.ofEquiv Empty
    { toFun := fun s ↦ s.2.elim
      invFun := Empty.elim
      left_inv := fun s ↦ s.2.elim
      right_inv := fun s ↦ s.elim }

private def emptySymbols : SymbolNumbering (fun _ ↦ Empty) where
  coding := emptyCoding
  arity_computable := (Computable.const 0).of_eq fun s ↦ s.2.elim

private def equalityVocabulary : Vocabulary Language.empty := ⟨emptySymbols, emptySymbols⟩

-- Every presentation has a true and a false atomic query: variables name their own indices.
example (N : Language.empty.Structure ℕ) :
    (∃ i, atomicDiagram equalityVocabulary N i) ∧ (∃ j, ¬ atomicDiagram equalityVocabulary N j) := by
  obtain ⟨i, hi⟩ := equalityVocabulary.queryAt_surjective (.inl (.var 0, .var 0))
  obtain ⟨j, hj⟩ := equalityVocabulary.queryAt_surjective (.inl (.var 0, .var 1))
  exact ⟨⟨i, by simp [atomicDiagram, hi, AtomicQuery.formula]⟩,
    ⟨j, by simp [atomicDiagram, hj, AtomicQuery.formula]⟩⟩

-- Relation queries really consult the presentation. The same index works in every structure.
example {L : Language} (V : Vocabulary L) (r : L.Relations 1) :
    ∃ i, ∀ N : L.Structure ℕ, atomicDiagram V N i ↔ N.RelMap r (fun _ ↦ 3) := by
  obtain ⟨i, hi⟩ := V.queryAt_surjective (.inr ⟨⟨1, r⟩, fun _ ↦ .var 3⟩)
  refine ⟨i, fun N ↦ ?_⟩
  simp [atomicDiagram, hi, AtomicQuery.formula]

-- A nullary function is a constant symbol, not a variable or a nullary relation.
example {L : Language} (V : Vocabulary L) (c : L.Functions 0) :
    ∃ i, ∀ N : L.Structure ℕ, atomicDiagram V N i ↔ N.funMap c Fin.elim0 = 4 := by
  obtain ⟨i, hi⟩ := V.queryAt_surjective (.inl (.func c Fin.elim0, .var 4))
  refine ⟨i, fun N ↦ ?_⟩
  simp [atomicDiagram, hi, AtomicQuery.formula, Subsingleton.elim (fun j : Fin 0 ↦ _) Fin.elim0]

-- A concrete presentation's own diagram computes a copy, but the empty carrier has no copy on ℕ.
example (N : Language.empty.Structure ℕ) :
    atomicDiagram equalityVocabulary N ∈ degreeSpectrum equalityVocabulary ℕ :=
  ⟨N, ⟨FirstOrder.Language.Equiv.refl _ _⟩, Cslib.Decidability.turingReduciblePred_refl _⟩

example (M : Language.empty.Structure Empty) : degreeSpectrum equalityVocabulary Empty = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro X ⟨N, ⟨e⟩, _⟩
  exact (e.symm 0).elim
