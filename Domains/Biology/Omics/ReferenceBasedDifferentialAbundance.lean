/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identifiability of the reference-based differential abundance hypothesis

The absolute abundances `A = (A_1, …, A_d) ≥ 0` of `d` components, such as taxa, are observed
only through multinomial counts whose cell probabilities are the relative abundances
`P_i = A_i / ∑ j, A_j`. Two populations `π₁` and `π₂` of abundance vectors give the expected
relative abundances `Q_{k,i} = E_{π_k}(P_i)`. A finite set `I` of components is a
*reference set* when some `b > 0` has `Q₁ i = b * Q₂ i` for every `i ∈ I`, and the
*reference-based null hypothesis* at a component `i` relative to `I` is
`Q₁ i / ∑ j ∈ I, Q₁ j = Q₂ i / ∑ j ∈ I, Q₂ j`. Only `Q₁` and `Q₂` enter these definitions, and
here they are any real vectors.

## Main definitions and results

* `IsReferenceSet`: `I` is a reference set for `Q₁` and `Q₂`.
* `ReferenceNull`: the reference-based null hypothesis at `i` relative to `I`.
* `referenceNull_identifiability`: let `0 < Q₁ i + Q₂ i` for each of the `d` components `i`.
  Every reference set with more than `d / 2` elements has positive sums of `Q₁` and of `Q₂`, and
  any two such reference sets give the same null hypotheses at every component. For every
  `d ≥ 2` there are vectors with positive entries, each summing to `1`, with two nonempty
  reference sets of at most `d / 2` elements each and a component at which the null hypothesis
  holds relative to one of them and fails relative to the other.

The proof goes through these facts. Let `b > 0` and let `I` be a nonempty set with
`Q₁ j = b * Q₂ j` and `0 < Q₁ j + Q₂ j` for every `j ∈ I`. Then the null hypothesis at any
component `i` relative to `I` holds exactly when `Q₁ i = b * Q₂ i`
(`referenceNull_iff_of_scale`). Two such factors of two sets that share a component `k` with
`0 < Q₁ k + Q₂ k` are equal (`scale_eq_of_mem_inter`). So two reference sets that share a
component, with `0 < Q₁ j + Q₂ j` for every `j` in either of them, give the same null hypotheses
(`referenceNull_iff_of_inter_nonempty`), and two sets of components with more than `d / 2`
elements each share one. Conversely, for any two disjoint nonempty sets `I` and `J` of
components, there are vectors with positive entries, each summing to `1`, for which both are
reference sets, and the null hypotheses relative to each of them hold at its own components and
fail at those of the other (`exists_referenceNull_conflict`).

## References

* S. Wang, "Robust differential abundance test in compositional data", *Biometrika* 110 (2023),
  169–185, <https://doi.org/10.1093/biomet/asac029>. Preprint arXiv:2101.08765 (version 3,
  2022), Section 2.2: Eq. (4) (reference set), Eq. (5) (reference-based hypothesis) and
  Proposition 1, proved in Section 6.11. Proposition 1 does not state the assumption
  `0 < Q₁ i + Q₂ i`, which the preprint makes in Section 3.1.
-/

@[expose] public section

namespace Domains.Biology.Omics.ReferenceBasedDifferentialAbundance

open Finset

variable {ι : Type*}

/-- **Reference set for reference-based differential abundance.** For real vectors
`Q₁ Q₂ : ι → ℝ` (in the model, the expected relative abundances of the components in two
populations), a finite set `I` of components is a reference set when some `b > 0` has
`Q₁ i = b * Q₂ i` for every `i ∈ I`.

Source: S. Wang, "Robust differential abundance test in compositional data", Biometrika 110
(2023), 169–185; preprint arXiv:2101.08765, Section 2.2, Eq. (4). -/
def IsReferenceSet (Q₁ Q₂ : ι → ℝ) (I : Finset ι) : Prop :=
  ∃ b > 0, ∀ i ∈ I, Q₁ i = b * Q₂ i

/-- **Reference-based null hypothesis of differential abundance.** For real vectors
`Q₁ Q₂ : ι → ℝ`, a finite set `I` of components and a component `i`, the null hypothesis at `i`
relative to `I` is
`Q₁ i / ∑ j ∈ I, Q₁ j = Q₂ i / ∑ j ∈ I, Q₂ j`, with Lean's division, where `x / 0 = 0`.

Source: S. Wang, "Robust differential abundance test in compositional data", Biometrika 110
(2023), 169–185; preprint arXiv:2101.08765, Section 2.2, Eq. (5). -/
def ReferenceNull (Q₁ Q₂ : ι → ℝ) (I : Finset ι) (i : ι) : Prop :=
  Q₁ i / ∑ j ∈ I, Q₁ j = Q₂ i / ∑ j ∈ I, Q₂ j

variable {Q₁ Q₂ : ι → ℝ} {I J : Finset ι} {b c : ℝ}

-- A component with `Q₁ i = b * Q₂ i` for some `b > 0` and `0 < Q₁ i + Q₂ i` has `0 < Q₂ i`.
theorem pos_of_eq_mul (hb : 0 < b) {i : ι} (hi : Q₁ i = b * Q₂ i) (hpos : 0 < Q₁ i + Q₂ i) :
    0 < Q₂ i := by
  nlinarith

-- A nonempty reference set with `0 < Q₁ j + Q₂ j` for each of its components `j` has positive
-- sums of `Q₁` and of `Q₂` over it.
theorem IsReferenceSet.sum_pos (hI : IsReferenceSet Q₁ Q₂ I)
    (hpos : ∀ j ∈ I, 0 < Q₁ j + Q₂ j) (hne : I.Nonempty) :
    0 < ∑ j ∈ I, Q₁ j ∧ 0 < ∑ j ∈ I, Q₂ j := by
  obtain ⟨b, hb, hbI⟩ := hI
  have h₂ : ∀ j ∈ I, 0 < Q₂ j := fun j hj ↦ pos_of_eq_mul hb (hbI j hj) (hpos j hj)
  refine ⟨Finset.sum_pos (fun j hj ↦ ?_) hne, Finset.sum_pos h₂ hne⟩
  rw [hbI j hj]
  exact mul_pos hb (h₂ j hj)

-- Let `b > 0` and let `I` be nonempty, with `Q₁ j = b * Q₂ j` and `0 < Q₁ j + Q₂ j` for every
-- `j ∈ I`. Relative to `I`, the null hypothesis at any component `i` holds exactly when
-- `Q₁ i = b * Q₂ i`.
theorem referenceNull_iff_of_scale (hb : 0 < b) (hI : ∀ j ∈ I, Q₁ j = b * Q₂ j)
    (hpos : ∀ j ∈ I, 0 < Q₁ j + Q₂ j) (hne : I.Nonempty) (i : ι) :
    ReferenceNull Q₁ Q₂ I i ↔ Q₁ i = b * Q₂ i := by
  have hS : 0 < ∑ j ∈ I, Q₂ j := (IsReferenceSet.sum_pos ⟨b, hb, hI⟩ hpos hne).2
  have hsum : ∑ j ∈ I, Q₁ j = b * ∑ j ∈ I, Q₂ j := by
    rw [mul_sum]
    exact sum_congr rfl hI
  rw [ReferenceNull, hsum, div_eq_div_iff (mul_pos hb hS).ne' hS.ne',
    show Q₂ i * (b * ∑ j ∈ I, Q₂ j) = b * Q₂ i * ∑ j ∈ I, Q₂ j by ring, mul_left_inj' hS.ne']

-- If `b > 0`, `Q₁ j = b * Q₂ j` on `I` and `Q₁ j = c * Q₂ j` on `J`, then `b = c` as soon as `I`
-- and `J` share a component `k` with `0 < Q₁ k + Q₂ k`.
theorem scale_eq_of_mem_inter [DecidableEq ι] (hb : 0 < b) (hI : ∀ j ∈ I, Q₁ j = b * Q₂ j)
    (hJ : ∀ j ∈ J, Q₁ j = c * Q₂ j) {k : ι} (hk : k ∈ I ∩ J) (hpos : 0 < Q₁ k + Q₂ k) :
    b = c := by
  rw [mem_inter] at hk
  exact mul_right_cancel₀ (pos_of_eq_mul hb (hI k hk.1) hpos).ne'
    ((hI k hk.1).symm.trans (hJ k hk.2))

-- Two reference sets that share a component, with `0 < Q₁ j + Q₂ j` for every `j` in either of
-- them, give the same null hypotheses at every component.
theorem referenceNull_iff_of_inter_nonempty [DecidableEq ι] (hI : IsReferenceSet Q₁ Q₂ I)
    (hJ : IsReferenceSet Q₁ Q₂ J) (hpos : ∀ j ∈ I ∪ J, 0 < Q₁ j + Q₂ j)
    (hIJ : (I ∩ J).Nonempty) (i : ι) :
    ReferenceNull Q₁ Q₂ I i ↔ ReferenceNull Q₁ Q₂ J i := by
  obtain ⟨b, hb, hbI⟩ := hI
  obtain ⟨c, -, hcJ⟩ := hJ
  obtain ⟨k, hk⟩ := hIJ
  have hk' := mem_inter.1 hk
  obtain rfl : b = c := scale_eq_of_mem_inter hb hbI hcJ hk (hpos k (mem_union_left _ hk'.1))
  rw [referenceNull_iff_of_scale hb hbI (fun j hj ↦ hpos j (mem_union_left _ hj)) ⟨k, hk'.1⟩,
    referenceNull_iff_of_scale hb hcJ (fun j hj ↦ hpos j (mem_union_right _ hj)) ⟨k, hk'.2⟩]

-- On a finite type of components with `0 < Q₁ j + Q₂ j` for every `j`, two reference sets with
-- more elements together than there are components give the same null hypotheses.
theorem referenceNull_iff_of_card_lt_add [Fintype ι]
    (hpos : ∀ j, 0 < Q₁ j + Q₂ j) (hI : IsReferenceSet Q₁ Q₂ I) (hJ : IsReferenceSet Q₁ Q₂ J)
    (hcard : Fintype.card ι < #I + #J) (i : ι) :
    ReferenceNull Q₁ Q₂ I i ↔ ReferenceNull Q₁ Q₂ J i := by
  classical
  exact referenceNull_iff_of_inter_nonempty hI hJ (fun j _ ↦ hpos j)
    (inter_nonempty_of_card_lt_card_add_card (subset_univ I) (subset_univ J)
      (by rwa [card_univ])) i

-- For two disjoint nonempty sets `I` and `J` of components, take `Q₁` uniform and `Q₂`
-- proportional to `2` on `I` and to `1` elsewhere. Both vectors have positive entries summing
-- to `1`, `I` and `J` are reference sets, and relative to each of them the null hypothesis holds
-- at its own components and fails at those of the other.
theorem exists_referenceNull_conflict [Fintype ι] (hIJ : Disjoint I J)
    (hI : I.Nonempty) (hJ : J.Nonempty) :
    ∃ Q₁ Q₂ : ι → ℝ, (∀ i, 0 < Q₁ i) ∧ (∀ i, 0 < Q₂ i) ∧ ∑ i, Q₁ i = 1 ∧ ∑ i, Q₂ i = 1 ∧
      IsReferenceSet Q₁ Q₂ I ∧ IsReferenceSet Q₁ Q₂ J ∧
      (∀ i ∈ I, ReferenceNull Q₁ Q₂ I i ∧ ¬ ReferenceNull Q₁ Q₂ J i) ∧
      ∀ i ∈ J, ReferenceNull Q₁ Q₂ J i ∧ ¬ ReferenceNull Q₁ Q₂ I i := by
  classical
  have : Nonempty ι := ⟨hI.choose⟩
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hn : 0 < n := by rw [hn_def]; exact_mod_cast Fintype.card_pos
  set m : ℝ := n + #I with hm_def
  have hm : 0 < m := by rw [hm_def]; positivity
  set Q₁ : ι → ℝ := fun _ ↦ 1 / n with hQ₁_def
  set Q₂ : ι → ℝ := fun i ↦ (1 + if i ∈ I then 1 else 0) / m with hQ₂_def
  have hQ₁ : ∀ i, 0 < Q₁ i := fun _ ↦ by positivity
  have hQ₂ : ∀ i, 0 < Q₂ i := fun i ↦ by
    simp only [hQ₂_def]
    split_ifs <;> positivity
  have hpos : ∀ j ∈ I ∪ J, 0 < Q₁ j + Q₂ j := fun j _ ↦ add_pos (hQ₁ j) (hQ₂ j)
  have hsum₁ : ∑ i, Q₁ i = 1 := by
    simp only [hQ₁_def, sum_const, card_univ, nsmul_eq_mul]
    rw [← hn_def]
    field_simp
  have hsum₂ : ∑ i, Q₂ i = 1 := by
    simp only [hQ₂_def, ← sum_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
      sum_ite_mem, univ_inter]
    rw [← hn_def, ← hm_def]
    field_simp
  have hbI : ∀ i ∈ I, Q₁ i = m / (2 * n) * Q₂ i := fun i hi ↦ by
    simp only [hQ₁_def, hQ₂_def, hi, ↓reduceIte]
    field_simp
    ring
  have hbJ : ∀ i ∈ J, Q₁ i = m / n * Q₂ i := fun i hi ↦ by
    simp only [hQ₁_def, hQ₂_def, disjoint_right.1 hIJ hi, ↓reduceIte, add_zero]
    field_simp
  have hI₀ := referenceNull_iff_of_scale (by positivity) hbI (fun j hj ↦ hpos j
    (mem_union_left _ hj)) hI
  have hJ₀ := referenceNull_iff_of_scale (by positivity) hbJ (fun j hj ↦ hpos j
    (mem_union_right _ hj)) hJ
  refine ⟨Q₁, Q₂, hQ₁, hQ₂, hsum₁, hsum₂, ⟨_, by positivity, hbI⟩, ⟨_, by positivity, hbJ⟩,
    fun i hi ↦ ⟨(hI₀ i).2 (hbI i hi), fun h ↦ ?_⟩, fun i hi ↦ ⟨(hJ₀ i).2 (hbJ i hi), fun h ↦ ?_⟩⟩
  · have h' := (hJ₀ i).1 h
    simp only [hQ₁_def, hQ₂_def, hi, ↓reduceIte] at h'
    field_simp at h'
    linarith
  · have h' := (hI₀ i).1 h
    simp only [hQ₁_def, hQ₂_def, disjoint_right.1 hIJ hi, ↓reduceIte, add_zero] at h'
    field_simp at h'
    linarith

/-- **Identifiability of the reference-based differential abundance hypothesis.** Let `d` be the
number of components, indexed by `Fin d`, and let `#I` be the number of elements of a set `I`. A
reference set for `Q₁ Q₂ : Fin d → ℝ` is a set `I` for which some `b > 0` has
`Q₁ j = b * Q₂ j` for every `j ∈ I` (`IsReferenceSet`), and `ReferenceNull Q₁ Q₂ I i` is the
null hypothesis `Q₁ i / ∑ j ∈ I, Q₁ j = Q₂ i / ∑ j ∈ I, Q₂ j` at a component `i` relative to `I`.

1. Let `Q₁ Q₂ : Fin d → ℝ` with `0 < Q₁ i + Q₂ i` for every `i`. Every reference set `I` with
   `d < 2 * #I` has `0 < ∑ j ∈ I, Q₁ j` and `0 < ∑ j ∈ I, Q₂ j`. Any two reference sets `I` and
   `J` with `d < 2 * #I` and `d < 2 * #J` give the same null hypotheses: for every component `i`,
   `ReferenceNull Q₁ Q₂ I i ↔ ReferenceNull Q₁ Q₂ J i`.
2. If `2 ≤ d`, there are `Q₁ Q₂ : Fin d → ℝ` with `0 < Q₁ i` and `0 < Q₂ i` for every `i` (so
   `0 < Q₁ i + Q₂ i`), `∑ i, Q₁ i = 1` and `∑ i, Q₂ i = 1`, two nonempty reference sets `I` and
   `J` for them with `2 * #I ≤ d` and `2 * #J ≤ d`, and a component `i` such that
   `ReferenceNull Q₁ Q₂ I i` holds and `ReferenceNull Q₁ Q₂ J i` does not.

Source: S. Wang, "Robust differential abundance test in compositional data", Biometrika 110
(2023), 169–185; preprint arXiv:2101.08765, Section 2.2, Proposition 1 (stated there without
the assumption `0 < Q₁ i + Q₂ i`, which the preprint makes in Section 3.1) and its proof in
Section 6.11. -/
theorem referenceNull_identifiability (d : ℕ) :
    (∀ Q₁ Q₂ : Fin d → ℝ, (∀ i, 0 < Q₁ i + Q₂ i) →
      (∀ I, IsReferenceSet Q₁ Q₂ I → d < 2 * #I → 0 < ∑ j ∈ I, Q₁ j ∧ 0 < ∑ j ∈ I, Q₂ j) ∧
      ∀ I J, IsReferenceSet Q₁ Q₂ I → IsReferenceSet Q₁ Q₂ J → d < 2 * #I → d < 2 * #J →
        ∀ i, ReferenceNull Q₁ Q₂ I i ↔ ReferenceNull Q₁ Q₂ J i) ∧
    (2 ≤ d → ∃ Q₁ Q₂ : Fin d → ℝ, (∀ i, 0 < Q₁ i) ∧ (∀ i, 0 < Q₂ i) ∧
      ∑ i, Q₁ i = 1 ∧ ∑ i, Q₂ i = 1 ∧ ∃ I J : Finset (Fin d),
        IsReferenceSet Q₁ Q₂ I ∧ IsReferenceSet Q₁ Q₂ J ∧ I.Nonempty ∧ J.Nonempty ∧
        2 * #I ≤ d ∧ 2 * #J ≤ d ∧ ∃ i, ReferenceNull Q₁ Q₂ I i ∧ ¬ ReferenceNull Q₁ Q₂ J i) := by
  refine ⟨fun Q₁ Q₂ hpos ↦ ⟨fun I hI hcard ↦ ?_, fun I J hI hJ hcI hcJ i ↦ ?_⟩, fun hd ↦ ?_⟩
  · exact hI.sum_pos (fun j _ ↦ hpos j) (card_pos.1 (by omega))
  · exact referenceNull_iff_of_card_lt_add hpos hI hJ (by rw [Fintype.card_fin]; omega) i
  · set a : Fin d := ⟨0, by omega⟩
    set e : Fin d := ⟨1, by omega⟩
    have hae : a ≠ e := by simp [a, e, Fin.ext_iff]
    obtain ⟨Q₁, Q₂, h₁, h₂, hs₁, hs₂, hI, hJ, hIJ, -⟩ :=
      exists_referenceNull_conflict (disjoint_singleton.2 hae) (singleton_nonempty a)
        (singleton_nonempty e)
    exact ⟨Q₁, Q₂, h₁, h₂, hs₁, hs₂, {a}, {e}, hI, hJ, singleton_nonempty a, singleton_nonempty e,
      by rw [card_singleton]; omega, by rw [card_singleton]; omega, a,
      hIJ a (mem_singleton_self a)⟩

end Domains.Biology.Omics.ReferenceBasedDifferentialAbundance
