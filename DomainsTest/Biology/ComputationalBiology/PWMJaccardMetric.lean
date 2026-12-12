/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.PWMJaccardMetric

/-! # Boundary checks for threshold probabilities and aligned PWM distances -/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.ComputationalBiology.PWMJaccardMetric

open Domains.Biology.ComputationalBiology.PWMJaccardMetric
open Cslib.Bioinformatics.Motifs.PWM Cslib.Bioinformatics.Motifs.PWM.Alignment

-- The zero-width word has mass one and score zero, even after adding five zero columns.
example (p : PMF (Fin 4)) (W : Fin 0 → Fin 4 → ℝ) : thresholdPValue p (pad 2 3 W) 0 = 1 := by
  calc
    thresholdPValue p (pad 2 3 W) 0 = thresholdPValue p W 0 := wordMass_pad p 2 3 W (Set.Ici 0)
    _ = 1 := by simp [thresholdPValue, wordMass, score, bgLik]

private abbrev baseModel (a : Fin 4) : Model where
  width := 1
  matrix := fun _ d => if d = a then 1 else 0
  threshold := 1
  inhabited := ⟨fun _ => a, by simp [score]⟩

private lemma base_mem (a : Fin 4) (x : ℤ → Fin 4) : x ∈ cylinder (baseModel a) ↔ x 0 = a := by
  change 1 ≤ score (baseModel a).matrix (x ∘ origin 1) ↔ _
  by_cases h : x 0 = a <;> simp [score, baseModel, origin, h]

private lemma base_tail (p : PMF (Fin 4)) (a : Fin 4) :
    thresholdPValue p (baseModel a).matrix 1 = (p a).toReal := by
  have he : {u : Fin 1 → Fin 4 | 1 ≤ score (baseModel a).matrix u} = {fun _ => a} := by
    ext u
    have hu : u = (fun _ => a) ↔ u 0 = a :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => (Subsingleton.elim i 0) ▸ h⟩
    change (1 : ℝ) ≤ (∑ i : Fin 1, if u i = a then 1 else 0) ↔ u = fun _ => a
    rw [Fin.sum_univ_one, hu]
    by_cases h : u 0 = a <;> simp [h]
  rw [thresholdPValue, he]
  simp [wordMass, bgLik]

-- Equality with the cutoff passes. Under an all-A law the reverse strand never passes.
example : thresholdPValue (PMF.pure 0) (baseModel 0).matrix 1 = 1 ∧
    thresholdPValue (PMF.pure 0) (reverseComplement (baseModel 0).matrix) 1 = 0 := by
  have hr : reverseComplement (baseModel 0).matrix = (baseModel 3).matrix := by
    funext i d
    change (if d.rev = 0 then (1 : ℝ) else 0) = (if d = 3 then 1 else 0)
    simp only [show d.rev = 0 ↔ d = 3 from Fin.rev_involutive.eq_iff]
  rw [hr, base_tail (PMF.pure 0) 0, base_tail (PMF.pure 0) 3]
  norm_num [PMF.pure_apply]

-- At an all-A background the A cylinder and the whole space differ but have distance zero.
example : cylinder (baseModel 0) ≠ ⊤ ∧
    alignedDistance (PMF.pure 0) (cylinder (baseModel 0)) ⊤ = 0 := by
  constructor
  · intro h
    have hx : (fun _ : ℤ => (1 : Fin 4)) ∈ cylinder (baseModel 0) := by rw [h]; trivial
    exact (by decide : (1 : Fin 4) ≠ 0) ((base_mem 0 _).mp hx)
  · have hp : (sequenceLaw (PMF.pure 0)).real (cylinder (baseModel 0)) = 1 := by
      rw [cylinder_mass, base_tail (PMF.pure 0) 0]
      simp
    change 1 - (sequenceLaw (PMF.pure 0)).real (_ ∩ Set.univ) /
      (sequenceLaw (PMF.pure 0)).real (_ ∪ Set.univ) = 0
    simp [hp]

private noncomputable def uniform : Background where
  law := letterLaw (fun _ => 1 / 4) (by norm_num)
  positive _ := by change ((1 / 4 : NNReal) : ENNReal) ≠ 0; norm_num
  strand _ := rfl

-- A and C (or its complement G) never coincide in an overlapping one-letter window. Every
-- disjoint placement has similarity 1/7, which is the actual all-shifts maximum, not zero.
example : bestIndex uniform.law (baseModel 0) (baseModel 1) = 1 / 7 := by
  let M := baseModel 0
  let N := baseModel 1
  let J := fun g => alignedIndex uniform.law (cylinder M) (place g (cylinder N))
  have disj (g : DihedralGroup 0) (hg : position g 0 ≠ 0) : J g = 1 / 7 := by
    have hd : Disjoint (sites M 1) (sites N g) := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hz'
      have hi' : i.val = 0 := Nat.lt_one_iff.mp i.isLt
      have hj' : j.val = 0 := Nat.lt_one_iff.mp j.isLt
      change (0 : ℤ) + i.val = z at hi
      exact hg (by simpa [hi', hj'] using hj.trans hi.symm)
    rw [show J g = _ from index_eq_one_sub_dist uniform M N g, disjoint_distance uniform M N g hd,
      sub_sub_cancel]
    let v := fun a : Fin 4 => thresholdPValue uniform.law (baseModel a).matrix 1
    change v 0 * v 1 / (v 0 + v 1 - v 0 * v 1) = _
    have hv (a : Fin 4) : v a = (uniform.law a).toReal := base_tail _ a
    rw [hv 0, hv 1]
    norm_num [uniform, letterLaw, PMF.ofFintype_apply]
  have upper (g : DihedralGroup 0) : J g ≤ 1 / 7 := by
    by_cases hg : position g 0 = 0
    · have empty : ((cylinder M : Set (ℤ → Fin 4)) ∩ (place g (cylinder N) : Set _)) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx, hy⟩
        have hA := (base_mem 0 x).mp hx
        have hC := (base_mem 1 (frame g x)).mp hy
        cases g with
        | r k =>
          change ℤ at k
          change k + 0 = 0 at hg
          change x ((k : ℤ) + 0) = 1 at hC
          rw [hg, hA] at hC
          contradiction
        | sr k =>
          change ℤ at k
          change -k - 0 = 0 at hg
          change (x (-(k : ℤ) - 0)).rev = 1 at hC
          rw [hg, hA] at hC
          exact (by decide : (0 : Fin 4).rev ≠ 1) hC
      simp [J, alignedIndex, empty]
    · exact (disj g hg).le
  apply (ciSup_le upper).antisymm
  exact le_ciSup_of_le ⟨_, Set.forall_mem_range.mpr upper⟩ (.r 1) (disj _ (by decide)).ge

end DomainsTest.Biology.ComputationalBiology.PWMJaccardMetric
