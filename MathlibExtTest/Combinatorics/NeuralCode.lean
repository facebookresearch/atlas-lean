/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.NeuralCode
import Mathlib.Data.Fintype.Powerset

open Set MathlibExt.Combinatorics MathlibExt.Combinatorics.NeuralCode

-- A code on finitely many neurons can be given as a finite listing of its words.
example (C : NeuralCode 2) : ∃ words : Finset (Finset (Fin 2)), (words : Set _) = C :=
  (Set.toFinite C).exists_finset_coe

private abbrev Line := EuclideanSpace ℝ (Fin 1)

private def wholeLine : Set Line := univ

private def negativeHalfLine : Set wholeLine := {x | x.val 0 < 0}

-- With an open active region and an uncovered point, both words of the one-neuron code occur.
example : IsOpen negativeHalfLine ∧ Realizes (univ : NeuralCode 1) wholeLine
    (fun _ => negativeHalfLine) := by
  constructor
  · exact isOpen_lt ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val)
      continuous_const
  · apply realizes_iff.mpr
    intro σ
    refine ⟨fun _ => ?_, fun _ => mem_univ _⟩
    by_cases h : (0 : Fin 1) ∈ σ
    · let z : Line := WithLp.toLp 2 fun _ => -1
      refine ⟨⟨z, mem_univ _⟩, fun i => ?_⟩
      rw [Fin.eq_zero i, iff_true_intro h, iff_true]
      change (-1 : ℝ) < 0
      norm_num
    · refine ⟨⟨0, mem_univ _⟩, fun i => ?_⟩
      rw [Fin.eq_zero i, iff_false_intro h, iff_false]
      change ¬ (0 : ℝ) < 0
      exact lt_irrefl _

-- The complement is relative to the stimulus space: covering just its sole point suffices.
-- In particular the resulting code omits the empty word and is not downward closed.
example : Realizes ({({0} : Finset (Fin 1))} : NeuralCode 1) ({0} : Set Line)
    (fun _ => univ) := by
  apply realizes_iff.mpr
  intro σ
  constructor
  · intro h
    have hσ : σ = {0} := Set.mem_singleton_iff.mp h
    subst σ
    exact ⟨⟨0, by simp⟩, fun i => by rw [Fin.eq_zero i]; simp⟩
  · rintro ⟨x, hx⟩
    apply Set.mem_singleton_iff.mpr
    ext i
    rw [Fin.eq_zero i]
    exact iff_of_true ((hx 0).mp (mem_univ x)) (Finset.mem_singleton_self 0)

-- The code with no words and the code whose only word is empty are distinct.
example : Realizes (∅ : NeuralCode 1) (∅ : Set Line) (fun _ => univ) := by
  apply realizes_iff.mpr
  simp

example : Realizes ({∅} : NeuralCode 0) wholeLine (fun _ => ∅) := by
  apply realizes_iff.mpr
  intro σ
  have hσ : σ = ∅ := by
    ext i
    exact Fin.elim0 i
  rw [hσ]
  exact ⟨fun _ => ⟨⟨0, mem_univ _⟩, fun i => Fin.elim0 i⟩, fun _ => by simp⟩

-- A word can be present but not maximal, and maximality also requires membership.
example :
    let C : NeuralCode 1 := {∅, {0}}
    Maximal (· ∈ C) {0} ∧ ¬ Maximal (· ∈ C) ∅ ∧
      ¬ Maximal (· ∈ ({∅} : NeuralCode 1)) {0} := by
  dsimp only
  refine ⟨⟨by simp, ?_⟩, ?_, ?_⟩
  · intro τ hτ h
    rcases Set.mem_insert_iff.mp hτ with he | he
    · simp [he]
    · simpa only [Set.mem_singleton_iff.mp he] using Finset.Subset.refl ({0} : Finset (Fin 1))
  · intro h
    have hn := h.2 (show ({0} : Finset (Fin 1)) ∈ ({∅, {0}} : NeuralCode 1) by simp)
      (Finset.empty_subset {0})
    exact Finset.notMem_empty 0 (hn (Finset.mem_singleton_self 0))
  · intro h
    exact Finset.singleton_ne_empty _ (Set.mem_singleton_iff.mp h.1)

-- Client of the open-realization theorem: the two neurons need not occur separately.
example : ∃ (X : Set Line) (U : Fin 2 → Set X),
    IsOpen X ∧ (∀ i, IsOpen (U i)) ∧ Realizes ({({0, 1} : Finset (Fin 2))} : NeuralCode 2) X U :=
  exists_open_realization _ (by decide)
