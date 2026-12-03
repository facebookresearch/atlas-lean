/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Bioinformatics.Motifs.PWMJaccard

/-! # Boundary and concrete checks for aligned threshold events -/

open Cslib.Bioinformatics.Motifs.PWM Cslib.Bioinformatics.Motifs.PWM.Alignment
open MeasureTheory Set

private noncomputable abbrev single (a : Fin 4) : Model where
  width := 1
  matrix := fun _ b => if b = a then 1 else 0
  threshold := 1
  inhabited := ⟨fun _ => a, by simp [score]⟩

private theorem single_words (a : Fin 4) : (single a).words = {u : Fin 1 → Fin 4 | u 0 = a} := by
  ext u
  change (1 : ℝ) ≤ (∑ i : Fin 1, if u i = a then 1 else 0) ↔ u 0 = a
  rw [Fin.sum_univ_one]
  by_cases h : u 0 = a <;> simp [h]

private theorem single_set (a : Fin 4) : (single a).words = {fun _ => a} := by
  rw [single_words]
  ext u
  change u 0 = a ↔ u = _
  constructor
  · intro hu
    funext i
    rw [Subsingleton.elim i 0]
    exact hu
  · rintro rfl
    rfl

private theorem single_mass (p : PMF (Fin 4)) (a : Fin 4) :
    wordMass p (single a).words = (p a).toReal := by
  rw [single_set]
  simp [wordMass, bgLik, single]

private noncomputable def uniform : Background where
  law := PMF.ofFintype (fun _ => (4 : ENNReal)⁻¹) (by
    norm_num [ENNReal.mul_inv_cancel (by norm_num : (4 : ENNReal) ≠ 0) (by finiteness)])
  positive _ := by change (4 : ENNReal)⁻¹ ≠ 0; simp
  strand _ := rfl

-- A non-overlapping alignment of two singleton letters has distance 6/7, not 1.
example : dist ((single 0).event uniform) (alignment uniform (.r 1) ((single 1).event uniform)) =
    6 / 7 := by
  rw [disjoint_distance]
  · rw [single_mass, single_mass]
    norm_num [uniform, PMF.ofFintype_apply, ENNReal.toReal_inv]
  · apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hz'
    change (0 : ℤ) + i.val = z at hi
    change (1 : ℤ) + j.val = z at hj
    have : i.val < 1 := i.isLt
    have : j.val < 1 := j.isLt
    omega

-- Quotient equality is not equality of matrices or even equality of widths.
example (B : Background) : single 0 ≠ (single 0).pad 2 1 ∧
    distance B ((single 0).pad 2 1) (single 0) = 0 := by
  constructor
  · intro h
    have := congrArg Model.width h
    norm_num [single, Model.pad] at this
  · rw [distance, IsometryEquiv.orbitDist_eq_zero_iff _ (finite_distances _ _ _)]
    exact ⟨_, (single 0).event_pad B 2 1⟩

example (B : Background) (M : Model) : distance B M.reverseComplement M = 0 := by
  rw [distance, IsometryEquiv.orbitDist_eq_zero_iff _ (finite_distances _ _ _)]
  exact ⟨_, M.event_reverseComplement B⟩

example (B : Background) (M N : Model) : distance B M N = distance B N M :=
  (bindingModels_metric B).1.2.1 M N

example (B : Background) (M : Model) :
    dist (SeparationQuotient.mk (M.reverseComplement : Models B) : BindingModels B)
      (SeparationQuotient.mk M) = 0 := by
  refine ((bindingModels_metric B).2.1 M.reverseComplement M).trans ?_
  rw [distance, IsometryEquiv.orbitDist_eq_zero_iff _ (finite_distances _ _ _)]
  exact ⟨_, M.event_reverseComplement B⟩

-- Empty-width words have score zero. A positive threshold would accept no word, and is
-- excluded rather than assigning a value to the ratio 0/0.
example (W : Fin 0 → Fin 4 → ℝ) : ¬ ∃ u, 1 ≤ score W u := by simp [score]
example (p : PMF (Fin 4)) (W : Fin 0 → Fin 4 → ℝ) :
    wordMass p {x | (0 : ℝ) ≤ score W x} = 1 := by
  simp [wordMass, score, bgLik]

-- A symmetric distribution need not have full support. The A score fiber and tail have
-- mass 1/2 even on the reverse strand, although C and G are impossible.
private noncomputable def sparse : PMF (Fin 4) := PMF.ofFintype
  (fun a => ENNReal.ofReal (if a = 0 ∨ a = 3 then 1 / 2 else 0)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => by split_ifs <;> norm_num)]
    norm_num [Fin.sum_univ_four])

private theorem sparse_strand (a : Fin 4) : sparse a.rev = sparse a := by
  fin_cases a <;> norm_num [sparse, PMF.ofFintype_apply, Fin.rev]

example : sparse 1 = 0 ∧ sparse 2 = 0 := by norm_num [sparse, PMF.ofFintype_apply]

example : let W := (single 0).matrix
    wordMass sparse {u | score (reverseComplement W) u = 1} = 1 / 2 ∧
    wordMass sparse {u | 1 ≤ score (reverseComplement W) u} = 1 / 2 := by
  intro W
  have htail : wordMass sparse {u | 1 ≤ score W u} = 1 / 2 := by
    change wordMass sparse (single 0).words = _
    rw [single_mass]
    norm_num [sparse, PMF.ofFintype_apply]
  have he : {u | score W u = 1} = {u | 1 ≤ score W u} := by
    ext u
    change (∑ i : Fin 1, if u i = 0 then (1 : ℝ) else 0) = 1 ↔
      1 ≤ (∑ i : Fin 1, if u i = 0 then (1 : ℝ) else 0)
    rw [Fin.sum_univ_one]
    by_cases h : u 0 = 0 <;> simp [h]
  have hf := wordMass_reverseComplement sparse sparse_strand W ({1} : Set ℝ)
  have ht := wordMass_reverseComplement sparse sparse_strand W (Set.Ici 1)
  exact ⟨hf.trans ((congrArg (wordMass sparse) he).trans htail), ht.trans htail⟩

-- A and C have masses 7/10 and 1/10. Common padding preserves their joint and union
-- masses even though the background law is not invariant under complementation.
private noncomputable def biased : PMF (Fin 4) := PMF.ofFintype
  (fun a => ENNReal.ofReal (if a = 0 then 7 / 10 else 1 / 10)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => by split_ifs <;> norm_num)]
    norm_num [Fin.sum_univ_four])

example : biased (0 : Fin 4).rev ≠ biased 0 := by
  norm_num [biased, PMF.ofFintype_apply, Fin.rev]

example : let U := pad 1 2 (single 0).matrix
    let V := pad 1 2 (single 1).matrix
    let S := {u | 1 ≤ score U u}
    let T := {u | 1 ≤ score V u}
    wordMass biased (S ∩ T) = 0 ∧ wordMass biased (S ∪ T) = 4 / 5 ∧
      wordMass biased (S ∩ T) / wordMass biased (S ∪ T) = 0 := by
  intro U V S T
  have hu : wordMass biased ((single 0).words ∪ (single 1).words) = 4 / 5 := by
    rw [single_set, single_set]
    have hn : (fun _ : Fin 1 => (0 : Fin 4)) ≠ fun _ => 1 := by
      intro h
      have := congrFun h 0
      contradiction
    simp [wordMass, bgLik, biased, PMF.ofFintype_apply, single]
    rw [Finset.sum_insert (by simpa using Ne.symm hn), Finset.sum_singleton]
    norm_num
  have hi : wordMass biased ((single 0).words ∩ (single 1).words) = 0 := by
    have hd : Disjoint (single 0).words (single 1).words := by
      rw [single_words, single_words]
      apply Set.disjoint_left.mpr
      intro x h₀ h₁
      exact (by decide : (0 : Fin 4) ≠ 1) ((h₀ : x 0 = 0).symm.trans h₁)
    simp [Set.disjoint_iff_inter_eq_empty.mp hd, wordMass]
  obtain ⟨h₁, h₂⟩ := wordMass_pad_inter_union biased 1 2 (single 0).matrix (single 1).matrix 1 1
  have hr := (jaccardRatio_pad biased 1 2 (single 0).matrix (single 1).matrix 1 1
    (hu ▸ by norm_num)).2
  refine ⟨h₁.trans hi, h₂.trans hu, hr.trans ?_⟩
  change wordMass biased ((single 0).words ∩ (single 1).words) / _ = 0
  rw [hi, zero_div]
