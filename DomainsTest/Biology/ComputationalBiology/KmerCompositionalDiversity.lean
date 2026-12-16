/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.KmerCompositionalDiversity

/-! # Tests for relative k-mer compositional diversity -/

open InformationTheory WantedExt.Biology.KmerCompositionalDiversityWanted

-- The four overlapping pairs of 00110 are 00, 01, 11 and 10: diversity is exactly one.
example : relativeDiversity 2 5 2 (by decide) (by decide) ![0, 0, 1, 1, 0] = 1 := by
  let s : Fin 5 → Fin 2 := ![0, 0, 1, 1, 0]
  have hinj : Function.Injective (kmerWindow (by decide : 2 ≤ 5) s) := by decide
  have h := kmer_compositional_diversity 2 5 2 (by decide) (by decide) (by decide)
  have hm : maxKmerEntropy 2 5 2 (by decide) (by decide) = Real.logb 2 4 :=
    (h.2.2.2.2.1 (by decide)).1
  have hu : shannonEntropy (PMF.uniformFintype (Fin 4)) = Real.logb 2 4 :=
    (h.2.2.2.2.2 4 _).2.2 rfl
  change kmerEntropy _ s / _ = 1
  rw [kmerEntropy, kmerPMF, shannonEntropy_map_of_injective _ _ hinj, hu, hm,
    div_self (Real.logb_pos one_lt_two (by norm_num)).ne']

-- Repeating a single letter yields zero diversity even though the maximum is positive.
example : relativeDiversity 2 5 2 (by decide) (by decide) (fun _ => 1) = 0 :=
  ((kmer_compositional_diversity 2 5 2 (by decide) (by decide) (by decide)).2.1 _).2.2.mpr
    fun _ _ => rfl

-- With five positions but only two possible letters, the alphabet gives the tighter bound.
example : maxKmerEntropy 2 5 1 (by decide) (by decide) ≤ Real.logb 2 2 :=
  (kmer_compositional_diversity 2 5 1 (by decide) (by decide) (by decide)).2.2.2.1

-- Outside the positive-maximum regime there is just one full-length window.
example (s : Fin 5 → Fin 2) : relativeDiversity 2 5 5 (by decide) (by decide) s = 0 := by
  have hc : kmerWindow (k := 5) (by decide) s = Function.const _ (kmerWindow (by decide) s 0) :=
    funext fun i => congrArg _ (Subsingleton.elim (α := Fin 1) i 0)
  rw [relativeDiversity, kmerEntropy, kmerPMF, hc, shannonEntropy_map_const, zero_div]

-- At length zero there are six starting positions but only one empty word.
example (s : Fin 5 → Fin 2) : relativeDiversity 2 5 0 (by decide) (by decide) s = 0 := by
  have hc : kmerWindow (k := 0) (by decide) s = Function.const _ (kmerWindow (by decide) s 0) :=
    funext fun _ => funext fun j => Fin.elim0 j
  rw [relativeDiversity, kmerEntropy, kmerPMF, hc, shannonEntropy_map_const, zero_div]
