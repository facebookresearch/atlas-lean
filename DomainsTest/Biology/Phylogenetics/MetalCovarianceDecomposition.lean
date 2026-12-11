/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.MetalCovarianceDecomposition

/-!
# METAL distance tests

An alignment with one mismatch in four sites distinguishes normalization by both genes
and sites from normalization by either count alone. The second test checks the zero-length
convention. The diagonal calculation checks the Bernoulli variance at complete overlap.
-/

@[expose] public section

open Phylogenetics.Metal Real MeasureTheory
open MathlibExt.Biology.Phylogenetics.JukesCantor

-- With zero path lengths, a single constant column gives the correct joint law even for
-- overlapping or repeated pairs. Exercise the decomposition at positive locus and site counts.
private noncomputable def constantSite : SiteModel Bool Unit Unit (Measure.dirac ()) 1 where
  base := fun _ _ ↦ 0
  measurable_base := fun _ ↦ measurable_const
  path := fun _ _ ↦ 0
  overlap := fun _ _ _ ↦ 0
  overlap_le := by simp
  single := by simp [agreement, jcProb_zero]
  joint := by simp [agreement, jcProb_zero, Fin.sum_univ_four]

example {m K : ℕ} (hm : 0 < m) (hK : 0 < K) (p q : Bool × Bool) :
    ProbabilityTheory.covariance
      (fun z ↦ distance p (fun (i : Fin m) (j : Fin K) ↦ constantSite.base ((z i).1, (z i).2 j)))
      (fun z ↦ distance q (fun i j ↦ constantSite.base ((z i).1, (z i).2 j)))
      (Measure.pi (fun _ ↦ (Measure.dirac ()).prod (Measure.pi (fun _ ↦ Measure.dirac ())))) =
        0 := by
  rw [covariance_distance (Measure.dirac ()) constantSite hm hK p q]
  simp [constantSite, ProbabilityTheory.covariance]

example : distance (false, true) (fun (i j : Fin 2) b ↦
    if b && (i == 0) && (j == 1) then 1 else 0) = 1 / 4 := by
  norm_num [distance, agreement, Fin.sum_univ_two]

example {L : Type*} (p : L × L) (χ : Fin 3 → Fin 0 → L → Fin 4) : distance p χ = 0 := by
  simp [distance]

example (x : ℝ) : exp (-x) * (exp (2 * 0) + 2 * exp 0 - 3) = 0 := by norm_num

example (x : ℝ) : 3 / 16 * (exp (-(x + x)) * (exp (2 * x) + 2 * exp x - 3)) =
    (3 / 4 * (1 - exp (-x))) * (1 - 3 / 4 * (1 - exp (-x))) := by
  rw [neg_add, two_mul, Real.exp_add, Real.exp_add, Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  ring
