/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.EqualInputEmbedding
import Mathlib.Tactic.Linarith

/-!
# Tests for equal-input embeddability

The two-state examples use a symmetric positive transition matrix and a transition matrix with
one zero off-diagonal entry. The three-state example tests the existence and multiplicity of a
negative eigenvalue in an embeddable equal-input matrix.
-/

namespace DomainsTest.Biology.Phylogenetics.EqualInputEmbedding

open Finset Matrix NormedSpace Polynomial ProbabilityTheory
open WantedExt.Biology.EqualInputEmbeddingWanted

private noncomputable def c : Fin 2 → ℝ := ![1 / 4, 1 / 4]

private noncomputable def G (b : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Matrix.of fun _ j => b j) - (∑ i, b i) • 1

private lemma c_nonneg (i : Fin 2) : 0 ≤ c i := by
  fin_cases i <;> norm_num [c]

private lemma c_sum : ∑ i, c i = 1 / 2 := by
  norm_num [c, Fin.sum_univ_two]

private lemma c_diag (i : Fin 2) : ∑ j, c j ≤ 1 + c i := by
  rw [c_sum]
  linarith [c_nonneg i]

private lemma rate (b : Fin 2 → ℝ) (hb : ∀ i, 0 ≤ b i) : IsRateMatrix (G b) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · simpa [G, Matrix.one_apply_ne hij] using hb j
  · simp [G, sum_sub_distrib, Matrix.one_apply]

example :
    spectrum ℂ ((exp (G c)).map Complex.ofReal) =
      Complex.exp '' spectrum ℂ ((G c).map Complex.ofReal) ∧
    0 < (exp (G c)).det ∧ (exp (G c)).det ≤ 1 :=
  let h := (equalInput_embeddability 2).1 (G c) (rate c c_nonneg)
  ⟨h.1, h.2.1, h.2.2.1⟩

example (μ : ℂ) (hμ : μ ∈ spectrum ℂ ((exp (G c)).map Complex.ofReal)) (hne : μ ≠ 1) :
    ‖μ‖ < 1 :=
  ((equalInput_embeddability 2).1 (G c) (rate c c_nonneg)).2.2.2.2.1 μ hμ hne

example : exp (G 0) = 1 := by
  have hz : G 0 = 0 := by
    ext i j
    simp [G]
  have h := (equalInput_embeddability 2).1 (G 0) (rate 0 (fun _ => le_rfl))
  exact h.2.2.2.1 (by simp [hz])

example :
    (Matrix.of fun (_ : Fin 2) j => c j) * (Matrix.of fun (_ : Fin 2) j => c j) =
      (1 / 2 : ℝ) • (Matrix.of fun (_ : Fin 2) j => c j) := by
  simpa only [c_sum] using ((equalInput_embeddability 2).2.1 c c_nonneg).1

example : equalInputMatrix c ∈ Matrix.rowStochastic ℝ (Fin 2) :=
  ((equalInput_embeddability 2).2.1 c c_nonneg).2.1 c_diag

example : equalInputMatrix c 0 1 = 1 / 4 :=
  ((equalInput_embeddability 2).2.1 c c_nonneg).2.2.1 0 1 (by decide)

example : (equalInputMatrix c).charpoly = (X - C 1) * (X - C (1 / 2)) := by
  have h := ((equalInput_embeddability 2).2.1 c c_nonneg).2.2.2 (by decide)
  rw [c_sum, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  simpa using h

example : ∃ b : Fin 2 → ℝ, (∀ i, 0 ≤ b i) ∧ exp (G b) = equalInputMatrix c :=
  ((equalInput_embeddability 2).2.2 (by decide)).1 c c_nonneg c_diag |>.1.mpr
    (by rw [c_sum]; norm_num)

example (b b' : Fin 2 → ℝ) (hb : ∀ i, 0 ≤ b i) (hb' : ∀ i, 0 ≤ b' i)
    (h : exp (G b) = equalInputMatrix c) (h' : exp (G b') = equalInputMatrix c) :
    G b = G b' :=
  ((equalInput_embeddability 2).2.2 (by decide)).1 c c_nonneg c_diag |>.2.1 b b' hb hb' h h'

example (b : Fin 2 → ℝ) (hb : ∀ i, 0 ≤ b i) (h : exp (G b) = equalInputMatrix 0) :
    G b = 0 :=
  ((equalInput_embeddability 2).2.2 (by decide)).1 0 (fun _ => le_rfl) (by simp) |>.2.2.1
    (by simp) b hb h

example :
    HasSum (fun k : ℕ =>
      ((-1 : ℝ) ^ k / ((k : ℝ) + 1)) • (equalInputMatrix c - 1) ^ (k + 1))
      (-(Real.log (1 / 2) / (1 / 2)) • G c) ∧
    ∀ b : Fin 2 → ℝ, (∀ i, 0 ≤ b i) → exp (G b) = equalInputMatrix c →
      G b = -(Real.log (1 / 2) / (1 / 2)) • G c := by
  have h := ((equalInput_embeddability 2).2.2 (by decide)).1 c c_nonneg c_diag |>.2.2.2
    (by rw [c_sum]; norm_num) (by rw [c_sum]; norm_num)
  rw [c_sum, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  simpa only [G, c_sum] using h

private lemma embeddable_c : IsEmbeddable (equalInputMatrix c) :=
  (((equalInput_embeddability 2).2.2 (by decide)).2.1 (by decide) c c_nonneg c_diag).mpr
    (by rw [c_sum]; norm_num)

example : ¬∃ b : Fin 2 → ℝ, (∀ i, 0 ≤ b i) ∧ exp (G b) =
    equalInputMatrix (fun _ : Fin 2 => 3 / 4) := by
  have h := ((equalInput_embeddability 2).2.2 (by decide)).1
    (fun _ : Fin 2 => 3 / 4) (by norm_num) (by norm_num [Fin.sum_univ_two])
  change ¬∃ b : Fin 2 → ℝ, (∀ i, 0 ≤ b i) ∧
    exp ((Matrix.of fun (_ : Fin 2) j => b j) - (∑ i, b i) • 1) =
      equalInputMatrix (fun _ : Fin 2 => 3 / 4)
  rw [h.1]
  norm_num [Fin.sum_univ_two]

example : ¬IsEmbeddable (equalInputMatrix (fun _ : Fin 2 => 3 / 4)) := by
  have h := ((equalInput_embeddability 2).2.2 (by decide)).2.1 (by decide)
    (fun _ : Fin 2 => 3 / 4) (by norm_num) (by norm_num [Fin.sum_univ_two])
  rw [h]
  norm_num [Fin.sum_univ_two]

example : ¬IsEmbeddable (equalInputMatrix (fun _ : Fin 2 => 1 / 2)) := by
  have h := ((equalInput_embeddability 2).2.2 (by decide)).2.1 (by decide)
    (fun _ : Fin 2 => 1 / 2) (by norm_num) (by norm_num [Fin.sum_univ_two])
  rw [h]
  norm_num [Fin.sum_univ_two]

example : ∃ c : Fin 3 → ℝ, IsEmbeddable (equalInputMatrix c) ∧
    1 < ∑ i, c i ∧ 1 - ∑ i, c i < 0 ∧
    (equalInputMatrix c).charpoly.rootMultiplicity (1 - ∑ i, c i) = 2 ∧
    Even ((equalInputMatrix c).charpoly.rootMultiplicity (1 - ∑ i, c i)) := by
  have h := ((equalInput_embeddability 3).2.2 (by decide)).2.2.1 (by decide)
  obtain ⟨b, hb, hd, hs, he⟩ := h.1
  exact ⟨b, he, h.2 b hb hd he hs⟩

example : ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, IsRateMatrix Q ∧ ∃ μ : ℝ, μ < 0 ∧
    (exp Q).charpoly.rootMultiplicity μ = 2 ∧ Even ((exp Q).charpoly.rootMultiplicity μ) := by
  have h := ((equalInput_embeddability 3).2.2 (by decide)).2.2.1 (by decide)
  obtain ⟨b, hb, hd, hs, he⟩ := h.1
  obtain ⟨-, hneg, hmult, -⟩ := h.2 b hb hd he hs
  obtain ⟨Q, hQ, hQexp⟩ := he
  refine ⟨Q, hQ, 1 - ∑ i, b i, hneg, ?_,
    ((equalInput_embeddability 3).1 Q hQ).2.2.2.2.2 _ hneg⟩
  rw [hQexp, hmult]

private def E : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  {M | IsEmbeddable M ∧
    ∃ b : Fin 2 → ℝ, (∀ i, 0 ≤ b i) ∧ ∑ i, b i < 1 ∧ M = equalInputMatrix b}

private def P : Set (Matrix (Fin 2) (Fin 2) ℝ) := {M | M ∈ E ∧ ∀ i j, 0 < M i j}

private lemma c_positive : equalInputMatrix c ∈ P := by
  refine ⟨⟨embeddable_c, c, c_nonneg, by rw [c_sum]; norm_num, rfl⟩, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> norm_num [equalInputMatrix, c_sum, c]

private noncomputable def b : Fin 2 → ℝ := ![0, 1 / 4]

private lemma b_embeddable : equalInputMatrix b ∈ E := by
  have hb (i : Fin 2) : 0 ≤ b i := by fin_cases i <;> norm_num [b]
  have hs : ∑ i, b i < 1 := by norm_num [b, Fin.sum_univ_two]
  have hd (i : Fin 2) : ∑ j, b j ≤ 1 + b i := by linarith [hb i]
  have h := ((equalInput_embeddability 2).2.2 (by decide)).2.1 (by decide) b hb hd
  exact ⟨h.mpr hs, b, hb, hs, rfl⟩

example : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ E :=
  ((equalInput_embeddability 2).2.2 (by decide)).2.2.2.1.1

example : equalInputMatrix b * equalInputMatrix c ∈ E :=
  ((equalInput_embeddability 2).2.2 (by decide)).2.2.2.1.2.1
    _ b_embeddable _ c_positive.1

example : equalInputMatrix c * equalInputMatrix c ∈ P :=
  ((equalInput_embeddability 2).2.2 (by decide)).2.2.2.1.2.2.1
    _ c_positive _ c_positive

example : equalInputMatrix c * equalInputMatrix b ∈ P ∧
    equalInputMatrix b * equalInputMatrix c ∈ P :=
  ((equalInput_embeddability 2).2.2 (by decide)).2.2.2.1.2.2.2
    _ c_positive _ b_embeddable

private lemma c_generator_square : G c * G c = -(1 / 2 : ℝ) • G c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [G, c_sum, c, Matrix.mul_apply, Fin.sum_univ_two]

example : (G c).charpoly.rootMultiplicity 0 = 1 := by
  apply (((equalInput_embeddability 2).2.2 (by decide)).2.2.2.2 (G c) (1 / 2)
    (rate c c_nonneg) (by norm_num) c_generator_square).mpr
  exact ⟨c, c_nonneg, c_sum, by rw [G, c_sum]⟩

example : ∃ b : Fin 2 → ℝ, (∀ i, 0 ≤ b i) ∧ ∑ i, b i = 1 / 2 ∧ G b = G c := by
  have h := ((equalInput_embeddability 2).2.2 (by decide)).2.2.2.2 (G c) (1 / 2)
    (rate c c_nonneg) (by norm_num) c_generator_square
  have hm := h.mpr ⟨c, c_nonneg, c_sum, by rw [G, c_sum]⟩
  obtain ⟨b, hb, hs, he⟩ := h.mp hm
  exact ⟨b, hb, hs, by rw [G, hs, ← he]⟩

end DomainsTest.Biology.Phylogenetics.EqualInputEmbedding
