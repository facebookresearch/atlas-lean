/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.DerivedAlleleAccumulation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for the derived-allele accumulation ratio

The examples compute `R_{X/Y}` on two sites, with value `1`, with value `3` and with a zero
denominator; check the reading of `L_{X¬Y}` as a proportion of pairs of chromosomes on one site;
check the identity on frequencies; and apply the neutral clause to two sites whose populations
start from equal expected frequencies and have different size histories.
-/

open Finset Domains.Biology.PopulationGenetics.TwoPopulationWrightFisher
  Domains.Biology.PopulationGenetics.DerivedAlleleAccumulation

namespace DomainsTest.Biology.PopulationGenetics.DerivedAlleleAccumulation

/-- Symmetric samples: two chromosomes per population at two sites, with derived counts `1, 0` in
`X` and `0, 1` in `Y`, give `L_{X¬Y} = L_{Y¬X} = 1/2` and `R_{X/Y} = 1`. -/
example : accumulationRatio univ ![1, 0] ![2, 2] ![0, 1] ![2, 2] = 1 := by
  norm_num [accumulationRatio, Fin.sum_univ_two]

/-- An excess of derived alleles in `X`: derived counts `1, 1` in `X` and `1, 0` in `Y` give
`L_{X¬Y} = 3/4`, `L_{Y¬X} = 1/4` and `R_{X/Y} = 3`. -/
example : accumulationRatio univ ![1, 1] ![2, 2] ![1, 0] ![2, 2] = 3 := by
  norm_num [accumulationRatio, Fin.sum_univ_two]

/-- A zero denominator: if `Y` carries no derived allele absent from `X`, `L_{Y¬X} = 0` and the
ratio is `0` by the convention `x / 0 = 0`. -/
example : accumulationRatio univ ![1, 2] ![2, 2] ![0, 1] ![2, 2] = 0 := by
  norm_num [accumulationRatio, Fin.sum_univ_two]

/-- The reading of `L_{X¬Y}` on one site: with chromosome `0` of two from `X` and chromosomes `0`
and `1` of three from `Y` carrying the derived allele, one of the six pairs has the derived allele
in `X` only and two have it in `Y` only, so `R_{X/Y} = (1/6) / (2/6)`. -/
example : accumulationRatio (univ : Finset (Fin 1)) (fun _ ↦ #({0} : Finset (Fin 2))) (fun _ ↦ 2)
      (fun _ ↦ #({0, 1} : Finset (Fin 3))) (fun _ ↦ 3) = (1 / 6) / (2 / 6) := by
  rw [accumulationRatio_spec.1 univ (fun _ ↦ 2) (fun _ ↦ 3) (fun _ ↦ {0}) (fun _ ↦ {0, 1})
    (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)]
  simp only [univ_unique, sum_singleton]
  rw [show #{q : Fin 2 × Fin 3 | q.1 ∈ ({0} : Finset (Fin 2)) ∧ q.2 ∉ ({0, 1} : Finset (Fin 3))} = 1
    by decide, show #{q : Fin 3 × Fin 2 | q.1 ∈ ({0, 1} : Finset (Fin 3)) ∧
      q.2 ∉ ({0} : Finset (Fin 2))} = 2 by decide]
  norm_num

/-- The identity on frequencies, at two sites with frequencies `1/2, 1/4` in `X` and `1/3, 1` in
`Y`: both sides equal `3/4 - 4/3`. -/
example : ∑ i : Fin 2, (![1 / 2, 1 / 4] i * (1 - ![1 / 3, 1] i) -
      ![1 / 3, 1] i * (1 - ![1 / 2, 1 / 4] i) : ℝ) = 3 / 4 - 4 / 3 := by
  rw [accumulationRatio_spec.2.1]
  norm_num [Fin.sum_univ_two]

/-- Population `X` has `t + 2` gene copies in generation `t`. -/
private abbrev sizeX : ℕ → ℕ := fun t ↦ t + 2

/-- Population `Y` keeps `2` gene copies. -/
private abbrev sizeY : ℕ → ℕ := fun _ ↦ 2

/-- At the split, one of the two gene copies of each population carries the derived allele. -/
private def half : Fin (sizeX 0 + 1) × Fin (sizeY 0 + 1) → ℝ := fun q ↦
  if q = (1, 1) then 1 else 0

/-- Non-vacuity of the neutral clause: at two sites with mutation probabilities `1/100` and
`1/1000`, migration fraction `1/10` into `X` and none into `Y`, and one derived copy out of two in
each population at the split, the expected counts of derived alleles in `X` but not `Y` and in
`Y` but not `X` agree after five generations. -/
example : ∑ i ∈ (univ : Finset (Fin 2)), ∑ q,
      law sizeX sizeY (fun _ ↦ 1 / 10) (fun _ ↦ 0) (![1 / 100, 1 / 1000] i) 0 half 5 q *
        ((q.1 / sizeX 5) * (1 - q.2 / sizeY 5)) =
    ∑ i ∈ (univ : Finset (Fin 2)), ∑ q,
      law sizeX sizeY (fun _ ↦ 1 / 10) (fun _ ↦ 0) (![1 / 100, 1 / 1000] i) 0 half 5 q *
        ((q.2 / sizeY 5) * (1 - q.1 / sizeX 5)) :=
  (accumulationRatio_spec.2.2 univ sizeX sizeY (fun _ ↦ 1 / 10) (fun _ ↦ 0)
    ![1 / 100, 1 / 1000] (fun _ ↦ 0) (fun _ ↦ half) (fun _ _ ↦ by simp [half])
    (fun _ _ ↦ by simp [half, ite_mul]) (fun _ ↦ by simp) (fun _ ↦ by simp) 5).2.1

end DomainsTest.Biology.PopulationGenetics.DerivedAlleleAccumulation
