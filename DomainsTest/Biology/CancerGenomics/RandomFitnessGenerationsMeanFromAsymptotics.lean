/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.RandomFitnessGenerationsMeanFromAsymptotics

/-!
# Positive first- and second-generation mean asymptotics

These examples specialize `meanFrom_asymptotics` to positive populations and mutation rates.
The second-generation example uses a nonconstant bounded density with a positive value at
the maximal fitness increment.

## References

* R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, *Evolutionary dynamics of tumor
  progression with random fitness values*, Theoretical Population Biology 78 (2010), 54–66,
  <https://doi.org/10.1016/j.tpb.2010.05.001>; arXiv:1003.1927 (numbering of the preprint):
  Section 1.1 (Theorems 2–4 and Eq. (1.1)), Section 3 (proofs of Theorems 2 and 3) and Section 4
  (proof of Theorem 4).
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open Domains.Biology.CancerGenomics.RandomFitnessGenerations
open Domains.Biology.CancerGenomics.RandomFitnessGenerationsMeanFromAsymptotics

namespace DomainsTest.Biology.CancerGenomics.RandomFitnessGenerationsMeanFromAsymptotics

private theorem generation_one :
    Tendsto (fun t : ℝ => 3 * meanFrom 1 (fun _ => 1) (fun _ => 2) 1 1 t /
      (6 / t * exp (2 * t))) atTop (𝓝 1) := by
  have h := meanFrom_asymptotics (V₀ := 3) (l₀ := 1) (b := 1) (G := 1)
    (g := fun _ => 1) (u := fun _ => 2) (k := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j hj; norm_num) measurable_const
    (by intro x hx; constructor <;> norm_num) continuous_const.continuousWithinAt
    (by norm_num)
  convert h using 1
  funext t
  norm_num

private theorem generation_two :
    Tendsto (fun t : ℝ => 3 * meanFrom 2 (fun x => x + 1) (fun j => (j : ℝ) + 1) 2 1 t /
      (81 / (4 * t ^ 2) * exp (5 * t))) atTop (𝓝 1) := by
  have h := meanFrom_asymptotics (V₀ := 3) (l₀ := 1) (b := 2) (G := 3)
    (g := fun x => x + 1) (u := fun j => (j : ℝ) + 1) (k := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j hj; positivity) (by fun_prop)
    (by intro x hx; constructor <;> linarith [hx.1, hx.2])
    (by fun_prop) (by norm_num)
  convert h using 1
  funext t
  have hprod : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  norm_num [hprod, Nat.factorial]
  congr 1
  congr 1
  ring

end DomainsTest.Biology.CancerGenomics.RandomFitnessGenerationsMeanFromAsymptotics
