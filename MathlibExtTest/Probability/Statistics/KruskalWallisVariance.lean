/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.KruskalWallisVariance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open WantedExt.Probability.Statistics.KruskalWallisWanted
open MathlibExt.Probability.Statistics.KruskalWallis

-- N=2: two singleton groups have constant H=1 and zero variance.
example :
    permAverage (fun σ : Equiv.Perm (Fin 2) =>
      (kruskalWallis (fun i : Fin 2 => i) σ - 1) ^ 2) = 0 := by
  let g : Fin 2 → Fin 2 := fun i => i
  have hs : ∀ i, sampleSize g i = 1 := by
    intro i
    fin_cases i <;> simp only [sampleSize, Finset.card_filter, Fin.sum_univ_two] <;> norm_num [g]
  have hn : ∀ i, 0 < sampleSize g i := by intro i; rw [hs]; decide
  have h := (kruskalWallis_mean_variance g (by decide) hn).2
  convert h using 1 <;> norm_num [g, hs, Fin.sum_univ_two]

-- N=3: one singleton and one pair have variance1/2. This probes the
-- dimension where a fourth-moment pattern on four distinct positions is impossible.
example :
    permAverage (fun σ : Equiv.Perm (Fin 3) =>
      (kruskalWallis (![0, 1, 1] : Fin 3 → Fin 2) σ - 1) ^ 2) = 1 / 2 := by
  let g : Fin 3 → Fin 2 := ![0, 1, 1]
  have hs0 : sampleSize g 0 = 1 := by
    simp only [sampleSize, Finset.card_filter, Fin.sum_univ_three]
    norm_num [g]
  have hs1 : sampleSize g 1 = 2 := by
    simp only [sampleSize, Finset.card_filter, Fin.sum_univ_three]
    norm_num [g]
  have hn : ∀ i, 0 < sampleSize g i := by
    intro i
    fin_cases i <;> norm_num [hs0, hs1]
  have h := (kruskalWallis_mean_variance g (by decide) hn).2
  convert h using 1 <;> norm_num [g, hs0, hs1, Fin.sum_univ_two]

#print axioms kruskalWallis_mean_variance
#print axioms kruskalWallis_variance
