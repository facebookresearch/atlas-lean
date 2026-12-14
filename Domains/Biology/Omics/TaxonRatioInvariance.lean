/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Between-sample changes in taxon ratios are invariant to fixed efficiencies

Under the multiplicative measurement model, in which the observed composition of a sample is the
closure of the coordinatewise product of the abundances with taxon-specific efficiencies, the
change of a taxon ratio between two samples measured with the same efficiencies equals the change
of the true ratio (`ratio_foldChange_eq`).

Source: M. R. McLaren, A. D. Willis and B. J. Callahan, "Consistent and correctable bias in
metagenomic sequencing experiments", eLife 8 (2019), e46923, Results, equations (3), (6) and (7),
https://doi.org/10.7554/eLife.46923.
-/

@[expose] public section

namespace MathlibExt.Biology.Omics.MultiplicativeMeasurement

open Finset

/-- **Between-sample changes in taxon ratios are invariant to fixed efficiencies.** Let two
samples `s` and `t` on the same nonempty finite set of taxa have positive abundances `aₛ` and
`aₜ`, and let both be measured with the same positive efficiencies `b`, so that their observed
proportions are `oₛ i = aₛ i b i / ∑ k, aₛ k b k` and `oₜ i = aₜ i b i / ∑ k, aₜ k b k`. Then
for taxa `i` and `j`,
`(oₛ i / oₛ j) / (oₜ i / oₜ j) = (aₛ i / aₛ j) / (aₜ i / aₜ j)`.
The equality can fail when the efficiencies differ between the samples: with two taxa, unit
abundances in both samples and efficiencies `(1, 1)` for `s` and `(2, 1)` for `t`, the observed
ratio of the first taxon to the second changes by the factor `1/2` while the true ratio does not
change.

Source: M. R. McLaren, A. D. Willis and B. J. Callahan, "Consistent and correctable bias in
metagenomic sequencing experiments", eLife 8 (2019), e46923, Results, equations (3), (6) and (7),
https://doi.org/10.7554/eLife.46923. -/
public theorem ratio_foldChange_eq :
    (∀ {ι : Type} [Fintype ι] (aₛ aₜ b : ι → ℝ), (∀ i, 0 < aₛ i) → (∀ i, 0 < aₜ i) →
      (∀ i, 0 < b i) → ∀ i j : ι,
      (aₛ i * b i / ∑ k, aₛ k * b k) / (aₛ j * b j / ∑ k, aₛ k * b k) /
          ((aₜ i * b i / ∑ k, aₜ k * b k) / (aₜ j * b j / ∑ k, aₜ k * b k)) =
        aₛ i / aₛ j / (aₜ i / aₜ j)) ∧
    ((1 : ℝ) * (![1, 1] : Fin 2 → ℝ) 0 / ∑ k, (1 : ℝ) * (![1, 1] : Fin 2 → ℝ) k) /
        ((1 : ℝ) * (![1, 1] : Fin 2 → ℝ) 1 / ∑ k, (1 : ℝ) * (![1, 1] : Fin 2 → ℝ) k) /
        (((1 : ℝ) * (![2, 1] : Fin 2 → ℝ) 0 / ∑ k, (1 : ℝ) * (![2, 1] : Fin 2 → ℝ) k) /
          ((1 : ℝ) * (![2, 1] : Fin 2 → ℝ) 1 / ∑ k, (1 : ℝ) * (![2, 1] : Fin 2 → ℝ) k)) =
      1 / 2 := by
  refine ⟨fun {ι} _ aₛ aₜ b haₛ haₜ hb i j => ?_, ?_⟩
  · have hs : 0 < ∑ k, aₛ k * b k :=
      Finset.sum_pos (fun k _ => mul_pos (haₛ k) (hb k)) ⟨i, Finset.mem_univ i⟩
    have ht : 0 < ∑ k, aₜ k * b k :=
      Finset.sum_pos (fun k _ => mul_pos (haₜ k) (hb k)) ⟨i, Finset.mem_univ i⟩
    have := haₛ i; have := haₛ j; have := haₜ i; have := haₜ j; have := hb i; have := hb j
    field_simp
  · simp [Fin.sum_univ_two]
    norm_num

end MathlibExt.Biology.Omics.MultiplicativeMeasurement
