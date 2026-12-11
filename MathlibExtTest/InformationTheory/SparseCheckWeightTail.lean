/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.InformationTheory.SparseCheckWeightTail
import Mathlib.Tactic

/-! # Finite parity probabilities and a concrete positive entropy gap -/

namespace MathlibExtTest.InformationTheory.SparseCheckWeightTail

open MathlibExt.InformationTheory.SparseCheckWeightTail MeasureTheory Real Finset Filter

private noncomputable def p : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩

-- A weight-three word survives each biased row with probability (1+(1/2)^3)/2=9/16,
-- so the simultaneous survival probability for two independent rows is 81/256.
example : (law 2 3 p).real {H | passes H univ} = 81 / 256 := by
  rw [fixed]; norm_num [p]

-- For the half-weight band at length two, a word is a singleton support. The expected count
-- is 2(1-p)=3/2, not the probability of the union, since both singletons can survive.
example : ∑ S ∈ ({({0} : Finset (Fin 2)), {1}} : Finset (Finset (Fin 2))),
    (law 1 2 p).real {H | passes H S} = 3 / 2 := by
  norm_num [fixed, p, show ({0} : Finset (Fin 2)) ≠ {1} by decide]

-- With c=3, cutoff fractions 1/8 and 1/4, and at least n checks, the bound applies with
-- a strictly positive exponent. In particular it controls the entire interval in one draw.
example : ∃ a > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∃ p : unitInterval, (p : ℝ) = 3 * log n / n ∧
    (law n n p).real {H | 0 < windowCount (1 / 8) (1 / 4) H} ≤ exp (-a * n) := by
  have hgap : binEntropy (1 / 4) / log 2 < 1 :=
    (div_lt_one (log_pos one_lt_two)).mpr (binEntropy_lt_log_two.mpr (by norm_num))
  obtain ⟨ha,ht⟩ := eventually_sparse_band (c := 3) (γ := 1 / 8) (δ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hgap
  refine ⟨_, ha, ?_⟩
  filter_upwards [ht] with n hn
  obtain ⟨p,hp,_,hm⟩ := hn
  exact ⟨p, hp, (hm n (by simp)).1⟩

end MathlibExtTest.InformationTheory.SparseCheckWeightTail
