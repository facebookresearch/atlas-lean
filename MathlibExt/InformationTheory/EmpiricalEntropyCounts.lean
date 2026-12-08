/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Setoid.Basic

/-!
# Empirical entropy through value counts

Let `f : ι → α` be a family over a finite index type with `N = |ι|` members, and let
`r(z) = #{i | f i = z}` be the number of members equal to `z`. With the natural logarithm, the
Shannon entropy of the empirical distribution `p(z) = r(z) / N` has the closed form

$$-\sum_z p(z) \log p(z) = \log N - \frac1N \sum_z r(z) \log r(z),$$

both sums running over the values that occur (`neg_sum_div_mul_log_div_eq`; for `N = 0` both
sides are `0`). So the count-log-count sum `countLogCount f = ∑_z r(z) log r(z)` determines the
empirical entropy. It is the sum over the members of `log r(f i)` (`countLogCount_eq_sum_log`),
and it does not decrease under coarsening: if `f i = f j` implies `g i = g j` for all `i` and
`j`, that is `Setoid.ker f ≤ Setoid.ker g`, then `countLogCount f ≤ countLogCount g`
(`countLogCount_le_of_ker_le`), so the empirical entropy of `g` is at most that of `f`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1
(Definition 2 and the expansion of `H(A)` before Equation (1)).
-/

@[expose] public section

namespace InformationTheory

open Finset Real

variable {ι α β : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β]

/-- **Count-log-count sum of a finite family.** For a family `f : ι → α` over a finite index
type, write `r(z) = #{i | f i = z}` for the number of indices with value `z`. Then
`countLogCount f = ∑_{z ∈ f(ι)} r(z) log r(z)`, the sum running over the values that occur, with
the natural logarithm. An empty family gives `0`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
terms `r^A(z) log r^A(z)` in the expansion of `H(A)` before Equation (1)). -/
noncomputable def countLogCount (f : ι → α) : ℝ :=
  ∑ z ∈ univ.image f, (#{i | f i = z} : ℝ) * log (#{i | f i = z} : ℝ)

/-- **The count-log-count sum as a sum over the members.** For a family `f : ι → α` over a finite
index type, `countLogCount f = ∑_i log r(f i)`, where `r(z) = #{j | f j = z}`: each value `z`
that occurs contributes `log r(z)` once for each of its `r(z)` members.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
expansion of `H(A)` before Equation (1)). -/
theorem countLogCount_eq_sum_log (f : ι → α) :
    countLogCount f = ∑ i, log (#{j | f j = f i} : ℝ) := by
  symm
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image f) (g := f)
    (fun i _ => mem_image_of_mem f (mem_univ i)), countLogCount]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul]

/-- **Coarsening does not decrease the count-log-count sum.** Let `f : ι → α` and `g : ι → β` be
families over the same finite index type such that `f i = f j` implies `g i = g j` for all `i`
and `j` (`Setoid.ker f ≤ Setoid.ker g`). Then `countLogCount f ≤ countLogCount g`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
observation that a reduction `A'` of `A` conveys no new information about `A`). -/
theorem countLogCount_le_of_ker_le {f : ι → α} {g : ι → β} (h : Setoid.ker f ≤ Setoid.ker g) :
    countLogCount f ≤ countLogCount g := by
  rw [countLogCount_eq_sum_log, countLogCount_eq_sum_log]
  refine sum_le_sum fun i _ => log_le_log ?_ ?_
  · exact_mod_cast card_pos.mpr ⟨i, by simp⟩
  · refine Nat.cast_le.mpr (card_le_card fun j hj => ?_)
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact Setoid.ker_def.mp (Setoid.le_def.mp h (Setoid.ker_def.mpr hj))

/-- **Families with the same level sets have the same count-log-count sum.** Let `f : ι → α` and
`g : ι → β` be families over the same finite index type with `f i = f j ↔ g i = g j` for all `i`
and `j` (`Setoid.ker f = Setoid.ker g`). Then `countLogCount f = countLogCount g`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
expansion of `H(A)` before Equation (1)). -/
theorem countLogCount_eq_of_ker_eq {f : ι → α} {g : ι → β} (h : Setoid.ker f = Setoid.ker g) :
    countLogCount f = countLogCount g :=
  le_antisymm (countLogCount_le_of_ker_le h.le) (countLogCount_le_of_ker_le h.ge)

/-- **Closed form of the empirical entropy.** For a family `f : ι → α` over a finite index type
with `N = |ι|` members and `r(z) = #{i | f i = z}`,
`-∑_z (r(z) / N) log (r(z) / N) = log N - countLogCount f / N`, the sum running over the values
that occur, with the natural logarithm. For `N = 0` both sides are `0` (Lean's `log 0 = 0` and
`x / 0 = 0`).

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
displayed expansion of `H(A)` before Equation (1)). -/
theorem neg_sum_div_mul_log_div_eq (f : ι → α) :
    -∑ z ∈ univ.image f, (#{i | f i = z} / Fintype.card ι : ℝ) *
        log (#{i | f i = z} / Fintype.card ι : ℝ) =
      log (Fintype.card ι) - countLogCount f / Fintype.card ι := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [countLogCount]
  · have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hsum : ∑ z ∈ univ.image f, (#{i | f i = z} : ℝ) = Fintype.card ι := by
      rw [← card_univ]
      exact_mod_cast (card_eq_sum_card_image f univ).symm
    have key : ∀ z ∈ univ.image f, (#{i | f i = z} / Fintype.card ι : ℝ) *
        log (#{i | f i = z} / Fintype.card ι : ℝ) =
        (#{i | f i = z} : ℝ) * log (#{i | f i = z} : ℝ) * (Fintype.card ι : ℝ)⁻¹ -
          (#{i | f i = z} : ℝ) * (log (Fintype.card ι) * (Fintype.card ι : ℝ)⁻¹) := by
      intro z hz
      have hr : (0 : ℝ) < #{i | f i = z} := by
        obtain ⟨i, -, rfl⟩ := mem_image.mp hz
        exact_mod_cast card_pos.mpr ⟨i, by simp⟩
      rw [log_div hr.ne' hN.ne']
      field_simp
    rw [sum_congr rfl key, sum_sub_distrib, ← sum_mul, ← sum_mul, hsum, countLogCount]
    field_simp
    ring

end InformationTheory
