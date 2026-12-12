/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Fintype.BigOperators

/-!
# Complete assortative mating without dominance and with equal fertility

At a locus with two alleles `A` (`true`) and `a` (`false`), generation `G₁` of a population
consists of `r` individuals of genotype `AA`, `s` of genotype `Aa` and `t` of genotype `aa`,
with `r, s, t ≥ 0`. Mating is assortative by genotype: `AA` mates only with `AA`, `Aa` only
with `Aa` and `aa` only with `aa`. By Mendel's law of segregation (`transmit`), `AA × AA`
matings produce only `AA` offspring, `aa × aa` only `aa`, and `Aa × Aa` produces `AA`, `Aa`
and `aa` in the proportions `1 : 2 : 1`. Each genotype group contributes offspring in
proportion to its number of members, as under equal fertility.

`initialWeights` records the `G₁` weights, splitting the heterozygote weight `s` equally
between the two ordered genotypes; `assortativeStep` maps parental weights to offspring
weights via the independent-transmission offspring law `iidGenotype (transmit parent)` of
each genotype group; `generation` iterates the step; `genotypeWeights` reads off the
unordered `AA`, `Aa`, `aa` weights.

## Main result

`genotype_proportions` is the closed form of Wentworth and Remick (1916): the `G₂` weights
are `(4 * r + s) / 4`, `2 * s / 4`, `(s + 4 * t) / 4`, and for every `n ≥ 2` the `Gₙ` weights
are `(2 ^ n * r + (2 ^ (n - 1) - 1) * s) / 2 ^ n`, `2 * s / 2 ^ n`,
`((2 ^ (n - 1) - 1) * s + 2 ^ n * t) / 2 ^ n`. Homozygotes breed true while the heterozygote
weight halves each generation. The proof computes the real-valued transmission law
(`transmit_toReal`), evaluates one assortative step at each ordered genotype (`step_AA`,
`step_Aa1`, `step_Aa2`, `step_aa`, `step_weights`), and closes by induction on the number of
steps (`weights_iter`).

Source: E. N. Wentworth and B. L. Remick, "Some breeding properties of the generalized Mendelian
population", Genetics 1 (1916), 608–616, "Assortative mating in the absence of dominance",
pp. 611–612, especially general term (4), https://doi.org/10.1093/genetics/1.6.608.
-/

@[expose] public section

namespace WantedExt.Biology.CompleteAssortativeMatingWanted

open MathlibExt.Biology.PopulationGenetics.HardyWeinberg (transmit iidGenotype transmit_apply
  iidGenotype_apply)

open scoped ENNReal

/-- Initial weights of `AA`, `Aa`, and `aa`, with `true` denoting `A`. The weight of the
unordered heterozygote is split equally between its two ordered representations. -/
noncomputable def initialWeights (r s t : ℝ) (g : Bool × Bool) : ℝ :=
  if g.1 = g.2 then cond g.1 r t else s / 2

/-- Complete assortative mating: each genotype group contributes its parental weight times
its offspring law, obtained from independent Mendelian transmissions by two parents of that
same genotype. The two heterozygote orientations have the same transmission law. Equal
fertility is represented by a common reproduction factor of one. -/
noncomputable def assortativeStep (w : (Bool × Bool) → ℝ) (g : Bool × Bool) : ℝ :=
  ∑ parent : Bool × Bool, w parent * (iidGenotype (transmit parent) g).toReal

/-- Generation `G₁` is initial; `Gₙ` follows `n - 1` reproduction steps. -/
noncomputable def generation (r s t : ℝ) (n : ℕ) : (Bool × Bool) → ℝ :=
  assortativeStep^[n - 1] (initialWeights r s t)

/-- The weights of the unordered genotypes `AA`, `Aa`, and `aa`, in that order. -/
def genotypeWeights (w : (Bool × Bool) → ℝ) : ℝ × ℝ × ℝ :=
  (w (true, true), w (true, false) + w (false, true), w (false, false))

/-- The mass `2⁻¹` of `ℝ≥0∞` has real value `1 / 2`. -/
private theorem inv_two_toReal : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by
  rw [ENNReal.toReal_inv]
  norm_num

/-- Real-valued Mendel's law: an `(x, y)` parent transmits `c` with probability `1 / 2` for
each of its two alleles that equals `c`. -/
private theorem transmit_toReal (x y c : Bool) :
    (transmit (x, y) c).toReal
      = (if x = c then (1 / 2 : ℝ) else 0) + (if y = c then (1 / 2 : ℝ) else 0) := by
  have hx : (if x = c then (2 : ℝ≥0∞)⁻¹ else 0) ≠ ∞ := by split_ifs <;> simp
  have hy : (if y = c then (2 : ℝ≥0∞)⁻¹ else 0) ≠ ∞ := by split_ifs <;> simp
  rw [transmit_apply, ENNReal.toReal_add hx hy]
  congr 1
  · split_ifs
    · exact inv_two_toReal
    · exact ENNReal.toReal_zero
  · split_ifs
    · exact inv_two_toReal
    · exact ENNReal.toReal_zero

/-- One assortative step at `AA`: homozygotes breed true, and each ordered heterozygote
contributes a quarter of its weight. -/
private theorem step_AA (w : (Bool × Bool) → ℝ) :
    assortativeStep w (true, true)
      = w (true, true) + (w (true, false) + w (false, true)) / 4 := by
  simp only [assortativeStep, Fintype.sum_prod_type, Fintype.sum_bool,
    iidGenotype_apply, ENNReal.toReal_mul, transmit_toReal]
  norm_num
  ring

/-- One assortative step at the ordered heterozygote `(true, false)`: only the heterozygote
parents contribute, a quarter of their weight each. -/
private theorem step_Aa1 (w : (Bool × Bool) → ℝ) :
    assortativeStep w (true, false) = (w (true, false) + w (false, true)) / 4 := by
  simp only [assortativeStep, Fintype.sum_prod_type, Fintype.sum_bool,
    iidGenotype_apply, ENNReal.toReal_mul, transmit_toReal]
  norm_num
  ring

/-- One assortative step at the ordered heterozygote `(false, true)`: only the heterozygote
parents contribute, a quarter of their weight each. -/
private theorem step_Aa2 (w : (Bool × Bool) → ℝ) :
    assortativeStep w (false, true) = (w (true, false) + w (false, true)) / 4 := by
  simp only [assortativeStep, Fintype.sum_prod_type, Fintype.sum_bool,
    iidGenotype_apply, ENNReal.toReal_mul, transmit_toReal]
  norm_num
  ring

/-- One assortative step at `aa`: homozygotes breed true, and each ordered heterozygote
contributes a quarter of its weight. -/
private theorem step_aa (w : (Bool × Bool) → ℝ) :
    assortativeStep w (false, false)
      = w (false, false) + (w (true, false) + w (false, true)) / 4 := by
  simp only [assortativeStep, Fintype.sum_prod_type, Fintype.sum_bool,
    iidGenotype_apply, ENNReal.toReal_mul, transmit_toReal]
  norm_num
  ring

/-- Genotype weights after one assortative step, in terms of the parental weights. -/
private theorem step_weights (w : (Bool × Bool) → ℝ) :
    genotypeWeights (assortativeStep w)
      = ((genotypeWeights w).1 + (genotypeWeights w).2.1 / 4,
        (genotypeWeights w).2.1 / 2,
        (genotypeWeights w).2.2 + (genotypeWeights w).2.1 / 4) := by
  have h1 := step_AA w
  have h2 := step_Aa1 w
  have h3 := step_Aa2 w
  have h4 := step_aa w
  simp only [genotypeWeights, h1, h2, h3, h4, Prod.mk.injEq]
  refine ⟨trivial, ?_, trivial⟩
  ring

/-- Closed form for the genotype weights after `k` assortative steps from the initial
weights `r`, `s`, `t`: the heterozygote weight halves each step while the homozygote weights
accumulate the difference. -/
private theorem weights_iter (r s t : ℝ) (k : ℕ) :
    genotypeWeights (assortativeStep^[k] (initialWeights r s t))
      = (((2 : ℝ) ^ (k + 1) * r + ((2 : ℝ) ^ k - 1) * s) / (2 : ℝ) ^ (k + 1),
        2 * s / (2 : ℝ) ^ (k + 1),
        (((2 : ℝ) ^ k - 1) * s + (2 : ℝ) ^ (k + 1) * t) / (2 : ℝ) ^ (k + 1)) := by
  induction k with
  | zero =>
      have hTT : initialWeights r s t (true, true) = r := by simp [initialWeights]
      have hTF : initialWeights r s t (true, false) = s / 2 := by simp [initialWeights]
      have hFT : initialWeights r s t (false, true) = s / 2 := by simp [initialWeights]
      have hFF : initialWeights r s t (false, false) = t := by simp [initialWeights]
      simp only [Function.iterate_zero, id_eq, genotypeWeights, hTT, hTF, hFT, hFF,
        Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> norm_num
  | succ k ih =>
      have h2k1 : (2 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
      have h2k2 : (2 : ℝ) ^ (k + 1 + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
      rw [Function.iterate_succ_apply', step_weights, ih]
      simp only [Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

set_option linter.unusedVariables false in
/-- Under complete assortative mating by genotype, without dominance and with equal fertility,
an initial population with nonnegative weights `r`, `s`, and `t` for `AA`, `Aa`, and `aa`
has the displayed genotype weights in `G₂` and every `Gₙ` for `n ≥ 2`.

The model uses the Mendelian law `transmit` and independent transmissions within each mating.
Weights factor out the common positive reproduction multiplier: actual population numbers are
proportional to these weights. No positive-total assumption is needed, so the empty population
`r = s = t = 0` is included. Real weights are finite.

Source: E. N. Wentworth and B. L. Remick, "Some breeding properties of the generalized Mendelian
population", Genetics 1 (1916), 608–616, "Assortative mating in the absence of dominance",
pp. 611–612, especially general term (4), https://doi.org/10.1093/genetics/1.6.608. -/
public theorem genotype_proportions (r s t : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    genotypeWeights (generation r s t 2) =
      ((4 * r + s) / 4, 2 * s / 4, (s + 4 * t) / 4) ∧
    ∀ n : ℕ, 2 ≤ n →
      genotypeWeights (generation r s t n) =
        (((2 : ℝ) ^ n * r + ((2 : ℝ) ^ (n - 1) - 1) * s) / (2 : ℝ) ^ n,
          2 * s / (2 : ℝ) ^ n,
          (((2 : ℝ) ^ (n - 1) - 1) * s + (2 : ℝ) ^ n * t) / (2 : ℝ) ^ n) := by
  constructor
  · simp only [generation, show (2 : ℕ) - 1 = 1 from rfl, weights_iter, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> norm_num
  · intro n hn
    have h1 : n - 1 + 1 = n := by omega
    simp only [generation, weights_iter]
    rw [h1]

end WantedExt.Biology.CompleteAssortativeMatingWanted
