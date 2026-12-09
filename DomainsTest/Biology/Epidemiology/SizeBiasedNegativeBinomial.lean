/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SizeBiasedNegativeBinomial

/-!
# Tests for the size-biased negative-binomial identity and the 80% transmission share

Part 1 at `R = 2`, `k = 1`, `x = 1`, with both masses computed; part 2 at the count `0`, which the
size-biased law does not charge; part 3 at `X = 1`, where both sides vanish; part 4 at the source's
values `R = 5/2`, `k = 1/10`; part 5 as a formula for `proportionResponsible80`. Boundary case: at
`R = 0` the defining equation has no solution, so `X` is read as `0` and the formula gives `1`.
-/

@[expose] public section

open MathlibExt.Biology.Epidemiology.Superspreading

namespace DomainsTest.Biology.Epidemiology.SizeBiasedNegativeBinomial

open Domains.Biology.Epidemiology.SizeBiasedNegativeBinomial

-- Geometric offspring (`k = 1`) with mean `2`: one offspring has probability `(1/3) (2/3)`.
example : nbPmf 2 1 1 = 2 / 9 := by
  norm_num [nbPmf, Ring.choose_one_right]

-- Dispersion `2` and mean `4`, the same `q = 1/3`: no offspring has probability `(1/3)²`.
example : nbPmf 4 2 0 = 1 / 9 := by
  norm_num [nbPmf]

-- Part 1 at `x = 1`: `(1/2) (2/9) = 1/9`.
example : (1 : ℝ) / 2 * nbPmf 2 1 1 = nbPmf 4 2 0 := by
  obtain ⟨h1, -, -, -, -⟩ :=
    sizeBiased_nbPmf_and_transmissionShare (R := 2) (k := 1) (by norm_num) one_pos
  have h := h1 1 le_rfl
  norm_num at h
  exact h

-- Part 2: the size-biased law puts no mass at `0`, as the law of `1 + Y'`.
example : (nbOffspring 2 1).withDensity (fun n => ENNReal.ofReal (n / 2)) {0} = 0 := by
  obtain ⟨-, h2, -, -, -⟩ :=
    sizeBiased_nbPmf_and_transmissionShare (R := 2) (k := 1) (by norm_num) one_pos
  rw [h2, MeasureTheory.Measure.map_apply measurable_from_nat (measurableSet_singleton 0),
    show ((fun x : ℕ => x + 1) ⁻¹' ({0} : Set ℕ)) = ∅ by ext m; simp]
  simp

-- Part 3 at `X = 1`: both integrals vanish.
example : 1 / 2 * ∫ x in (0 : ℝ)..1, (⌊x⌋₊ : ℝ) * nbPmf 2 1 ⌊x⌋₊ = 0 := by
  obtain ⟨-, -, h3, -, -⟩ :=
    sizeBiased_nbPmf_and_transmissionShare (R := 2) (k := 1) (by norm_num) one_pos
  rw [h3 1 le_rfl]
  simp

-- Part 4 at the source's values `R = 5/2` and `k = 1/10`.
example : ∃! X : ℝ, 1 < X ∧ (1 - 0.8 : ℝ) =
    1 / (5 / 2) * ∫ x in (0 : ℝ)..X, (⌊x⌋₊ : ℝ) * nbPmf (5 / 2) (1 / 10) ⌊x⌋₊ := by
  obtain ⟨-, -, -, h4, -⟩ :=
    sizeBiased_nbPmf_and_transmissionShare (R := 5 / 2) (k := 1 / 10) (by norm_num) (by norm_num)
  exact h4

-- Part 5: the solution `X` gives `1 - p₈₀`.
example (X : ℝ) (hX : 1 < X)
    (h : (1 - 0.8 : ℝ) = 1 / 2 * ∫ x in (0 : ℝ)..X, (⌊x⌋₊ : ℝ) * nbPmf 2 1 ⌊x⌋₊) :
    1 - proportionResponsible80 2 1 = ∫ x in (0 : ℝ)..X, nbPmf 2 1 ⌊x⌋₊ := by
  obtain ⟨-, -, -, -, h5⟩ :=
    sizeBiased_nbPmf_and_transmissionShare (R := 2) (k := 1) (by norm_num) one_pos
  exact h5 X hX h

-- Boundary case `R = 0`: no solution, so `X` is read as `0` and `p₈₀ = 1`.
example : proportionResponsible80 0 1 = 1 := by
  have : {X : ℝ | 1 < X ∧ (1 - 0.8 : ℝ) =
      1 / 0 * ∫ x in (0 : ℝ)..X, (⌊x⌋₊ : ℝ) * nbPmf 0 1 ⌊x⌋₊} = ∅ := by
    ext X
    norm_num
  rw [proportionResponsible80, this, Real.sInf_empty]
  simp

end DomainsTest.Biology.Epidemiology.SizeBiasedNegativeBinomial
