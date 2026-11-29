/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.PopulationGenetics.HudsonKaplan
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Haplotype allele frequency and SAFE scores

In Akbari et al., each row of the binary matrix is a sampled phased haplotype, and each column
is a biallelic site that segregates in that sample: some rows carry the derived allele (`true`)
and some carry the ancestral allele (`false`). Supply only those columns to obtain the paper's
HAF and SAFE scores. The functions do not filter columns; on other binary matrices the formulas
give an algebraic extension. `score?` checks segregation only at the focal site.

A row's haplotype allele frequency (HAF) score sums the derived **counts** of the sites it
carries. For a focal site, `kappa` divides the number of distinct HAF values among carriers by
the number in the whole sample. A carrier and a noncarrier can share a value. By contrast, `phi`
divides carrier HAF mass by total HAF mass, counting each sampled row separately.

For example, with rows `11, 01` and the first column focal, the fixed second column gives HAF
values `3, 2` and `score?` returns `some (1/5)`. Dropping that column gives rows `1, 0`, HAF
values `1, 0`, and `some 1`. These are finite-sample calculations, not distributional or ranking
claims.

Source: A. Akbari et al., *Identifying the favored mutation in a positive selective sweep*,
Nature Methods 15 (2018), 279–282, Online Methods, equations (1)–(3), and Supplementary Note 1,
§§1.1–1.3, <https://doi.org/10.1038/nmeth.4606>.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.SelectionScan.SAFE

open Cslib.Bioinformatics.PopulationGenetics.HudsonKaplan (carriers)
open Finset

/-- The number of sampled haplotypes carrying the derived allele at site `e`. -/
def derivedCount {n s : ℕ} (M : Fin n → Fin s → Bool) (e : Fin s) : ℕ :=
  (carriers M e true).card

/-- Sum of the sample derived counts of all columns where row `r` carries the derived allele.
For the paper's HAF score, supply only sites segregating in the sample. No columns are filtered;
on other binary matrices this sum is an algebraic extension. -/
def haf {n s : ℕ} (M : Fin n → Fin s → Bool) (r : Fin n) : ℕ :=
  ∑ j, if M r j then derivedCount M j else 0

/-- The sum of the HAF scores of the rows in `rows`, counting equal sequences at different
indices separately. -/
def hafMass {n s : ℕ} (M : Fin n → Fin s → Bool) (rows : Finset (Fin n)) : ℕ :=
  ∑ r ∈ rows, haf M r

/-- For any set of sampled rows, its HAF mass equals the sum over sites of the site's derived
count times the number of its carriers in the set. -/
theorem hafMass_eq_sum_inter {n s : ℕ} (M : Fin n → Fin s → Bool) (rows : Finset (Fin n)) :
    hafMass M rows = ∑ j, (rows ∩ carriers M j true).card * derivedCount M j := by
  unfold hafMass haf
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  have hfilter : rows.filter (fun r ↦ M r j = true) = rows ∩ carriers M j true := by
    ext r
    simp [carriers]
  rw [← sum_filter, hfilter, sum_const, Nat.nsmul_eq_mul]

/-- The total HAF mass of all sampled rows equals the sum of the squared derived counts over
all supplied sites. -/
theorem total_hafMass_eq_sum_sq {n s : ℕ} (M : Fin n → Fin s → Bool) :
    hafMass M univ = ∑ j, derivedCount M j ^ 2 := by
  simp [hafMass_eq_sum_inter, derivedCount, sq]

/-- The total HAF mass is positive if and only if at least one site has a derived-allele
carrier in the sample. -/
theorem total_hafMass_pos_iff {n s : ℕ} (M : Fin n → Fin s → Bool) :
    0 < hafMass M univ ↔ ∃ j, 0 < derivedCount M j := by
  simp [total_hafMass_eq_sum_sq, sum_pos_iff, Nat.pos_iff_ne_zero]

/-- At any focal site, the HAF mass of the derived-allele carriers plus that of the
noncarriers equals the HAF mass of the whole sample. -/
theorem hafMass_carriers_add_noncarriers {n s : ℕ} (M : Fin n → Fin s → Bool) (e : Fin s) :
    hafMass M (carriers M e true) + hafMass M (carriers M e false) = hafMass M univ := by
  simpa [hafMass, carriers] using
    (sum_filter_add_sum_filter_not univ (fun r ↦ M r e = true) (haf M))

/-- The HAF mass of the carriers of the focal derived allele is at least the square of its
sample derived count. -/
theorem derivedCount_sq_le_carrierMass {n s : ℕ} (M : Fin n → Fin s → Bool) (e : Fin s) :
    derivedCount M e ^ 2 ≤ hafMass M (carriers M e true) := by
  rw [hafMass_eq_sum_inter]
  simpa only [inter_self, sq, derivedCount] using
    (single_le_sum_of_canonicallyOrdered
      (f := fun j ↦ ((carriers M e true) ∩ carriers M j true).card * derivedCount M j)
      (mem_univ e))

/-- The focal derived count divided by the number of sampled rows, with value zero for an
empty sample. -/
noncomputable def frequency {n s : ℕ} (M : Fin n → Fin s → Bool) (e : Fin s) : ℝ :=
  (derivedCount M e : ℝ) / n

/-- The number of distinct HAF values attained by carriers of `e` divided by the number
attained in the whole sample (equation 1 on a window of segregating sites). A value shared by
carriers and noncarriers counts once in each of the numerator and the denominator. For an empty
sample the quotient is zero by convention. -/
noncomputable def kappa {n s : ℕ} (M : Fin n → Fin s → Bool) (e : Fin s) : ℝ :=
  (((carriers M e true).image (haf M)).card : ℝ) / (univ.image (haf M)).card

/-- The sum of HAF scores over carriers of `e` divided by the sum over all sampled rows
(equation 2 on a window of segregating sites). Both sums count row occurrences, not distinct HAF
values. The quotient is zero by convention when the total HAF mass is zero. -/
noncomputable def phi {n s : ℕ} (M : Fin n → Fin s → Bool) (e : Fin s) : ℝ :=
  (hafMass M (carriers M e true) : ℝ) / hafMass M univ

/-- For a segregating focal site `e` of sample frequency `f`, return `some` of the signed
score `(phi M e - kappa M e) / √(f * (1 - f))`; otherwise return `none`. To obtain the paper's
SAFE score (equation 3), supply only sites segregating in the sample. The function checks only
`e` and does not filter columns: on other binary matrices it gives an algebraic extension. -/
noncomputable def score? {n s : ℕ} (M : Fin n → Fin s → Bool) (e : Fin s) : Option ℝ :=
  if 0 < derivedCount M e ∧ derivedCount M e < n then
    some ((phi M e - kappa M e) / Real.sqrt (frequency M e * (1 - frequency M e)))
  else none

/-- `score?` returns `none` if and only if the focal derived count is zero or equals the
number of sampled rows. This includes the empty sample. -/
theorem score?_eq_none_iff {n s : ℕ} (M : Fin n → Fin s → Bool) (e : Fin s) :
    score? M e = none ↔ derivedCount M e = 0 ∨ derivedCount M e = n := by
  have hle : derivedCount M e ≤ n := by
    simpa [derivedCount] using (carriers M e true).card_le_univ
  unfold score?
  split <;> simp_all <;> omega

/-- If some but not all sampled rows carry the focal derived allele, its sample frequency
lies strictly between zero and one. -/
theorem frequency_mem_Ioo {n s : ℕ} (M : Fin n → Fin s → Bool) {e : Fin s}
    (hpos : 0 < derivedCount M e) (hlt : derivedCount M e < n) : frequency M e ∈ Set.Ioo 0 1 := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (hpos.trans hlt)
  exact ⟨div_pos (Nat.cast_pos.mpr hpos) hn, (div_lt_one hn).mpr (Nat.cast_lt.mpr hlt)⟩

/-- If some but not all sampled rows carry the focal derived allele, then `√(f * (1 - f))`
is strictly positive for its sample frequency `f`. -/
theorem score_denominator_pos {n s : ℕ} (M : Fin n → Fin s → Bool) {e : Fin s}
    (hpos : 0 < derivedCount M e) (hlt : derivedCount M e < n) :
    0 < Real.sqrt (frequency M e * (1 - frequency M e)) := by
  have hf := frequency_mem_Ioo M hpos hlt
  exact Real.sqrt_pos.mpr (mul_pos hf.1 (sub_pos.mpr hf.2))

private theorem ratio_mem_Ioc {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (a : ℝ) / b ∈ Set.Ioc 0 1 := by
  have hb : 0 < (b : ℝ) := Nat.cast_pos.mpr (ha.trans_le hab)
  exact ⟨div_pos (Nat.cast_pos.mpr ha) hb, (div_le_one hb).mpr (Nat.cast_le.mpr hab)⟩

/-- If at least one row carries the focal derived allele, the fraction of distinct sample HAF
values attained among its carriers lies in `(0, 1]`. -/
theorem kappa_mem_Ioc {n s : ℕ} (M : Fin n → Fin s → Bool) {e : Fin s}
    (hpos : 0 < derivedCount M e) : kappa M e ∈ Set.Ioc 0 1 := by
  have hC : (carriers M e true).Nonempty := card_pos.mp hpos
  exact ratio_mem_Ioc (card_pos.mpr (hC.image (haf M)))
    (card_le_card (image_subset_image (subset_univ _)))

/-- If at least one row carries the focal derived allele, the fraction of total sample HAF
mass contributed by its carriers lies in `(0, 1]`. -/
theorem phi_mem_Ioc {n s : ℕ} (M : Fin n → Fin s → Bool) {e : Fin s}
    (hpos : 0 < derivedCount M e) : phi M e ∈ Set.Ioc 0 1 := by
  exact ratio_mem_Ioc ((Nat.pow_pos hpos).trans_le (derivedCount_sq_le_carrierMass M e))
    (sum_le_sum_of_subset (subset_univ _))

private theorem carriers_reindex {n s : ℕ} (M : Fin n → Fin s → Bool) (ρ : Equiv.Perm (Fin n))
    (e : Fin s) : carriers (M ∘ ρ) e true = (carriers M e true).map ρ.symm.toEmbedding := by
  ext r
  simp [carriers]

private theorem derivedCount_reindex {n s : ℕ} (M : Fin n → Fin s → Bool) (ρ : Equiv.Perm (Fin n))
    (e : Fin s) : derivedCount (M ∘ ρ) e = derivedCount M e := by
  simp only [derivedCount, carriers_reindex, card_map]

/-- After reindexing the rows by a permutation `ρ`, row `r` has the HAF score of the
original row `ρ r`. -/
theorem haf_reindex {n s : ℕ} (M : Fin n → Fin s → Bool) (ρ : Equiv.Perm (Fin n)) (r : Fin n) :
    haf (M ∘ ρ) r = haf M (ρ r) := by
  simp only [haf, Function.comp_apply, derivedCount_reindex]

private theorem image_haf_reindex {n s : ℕ} (M : Fin n → Fin s → Bool) (ρ : Equiv.Perm (Fin n))
    (rows : Finset (Fin n)) :
    (rows.map ρ.symm.toEmbedding).image (haf (M ∘ ρ)) = rows.image (haf M) := by
  rw [map_eq_image, image_image]
  exact image_congr fun r _ ↦ by simp [haf_reindex]

private theorem hafMass_reindex {n s : ℕ} (M : Fin n → Fin s → Bool) (ρ : Equiv.Perm (Fin n))
    (rows : Finset (Fin n)) : hafMass (M ∘ ρ) (rows.map ρ.symm.toEmbedding) = hafMass M rows := by
  simp [hafMass, sum_map, haf_reindex]

/-- Permuting the sampled rows preserves the fraction of distinct sample HAF values attained
among the carriers of a given site. -/
theorem kappa_reindex {n s : ℕ} (M : Fin n → Fin s → Bool) (ρ : Equiv.Perm (Fin n)) (e : Fin s) :
    kappa (M ∘ ρ) e = kappa M e := by
  have hall := image_haf_reindex M ρ univ
  rw [map_univ_equiv] at hall
  simp only [kappa, carriers_reindex, image_haf_reindex, hall]

/-- Permuting the sampled rows preserves the fraction of total sample HAF mass contributed
by the carriers of a given site. -/
theorem phi_reindex {n s : ℕ} (M : Fin n → Fin s → Bool) (ρ : Equiv.Perm (Fin n)) (e : Fin s) :
    phi (M ∘ ρ) e = phi M e := by
  have hall := hafMass_reindex M ρ univ
  rw [map_univ_equiv] at hall
  simp only [phi, carriers_reindex, hafMass_reindex, hall]

/-- Permuting the sampled rows preserves `score?` at the same focal site, including `none`. -/
theorem score?_reindex {n s : ℕ} (M : Fin n → Fin s → Bool) (ρ : Equiv.Perm (Fin n)) (e : Fin s) :
    score? (M ∘ ρ) e = score? M e := by
  simp only [score?, frequency, derivedCount_reindex, phi_reindex, kappa_reindex]

end Domains.Biology.PopulationGenetics.SelectionScan.SAFE
