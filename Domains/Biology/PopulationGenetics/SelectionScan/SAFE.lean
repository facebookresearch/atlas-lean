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

A window of biallelic sites is represented by a binary matrix `M`: each row is one sampled
phased haplotype, and `true` denotes the derived allele. Its haplotype allele frequency (HAF)
score sums the **counts**, not the frequencies, of the derived alleles it carries. For a focal
site, `kappa` counts distinct HAF values, whereas `phi` counts HAF mass with one summand per
sampled row. A carrier and a noncarrier can have the same HAF value.

`total_hafMass_eq_sum_sq` counts the entire sample's HAF mass by sites rather than rows.
`score?` gives the signed SAFE score only at a segregating focal site; `score?_reindex` shows
that reordering the rows cannot change it. These are finite sample statistics, not a
distributional model or a guarantee about the rank of a favored allele.

Source: A. Akbari et al., *Identifying the favored mutation in a positive selective sweep*,
Nature Methods 15 (2018), 279–282, Online Methods, equations (1)–(3),
<https://doi.org/10.1038/nmeth.4606>.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.SelectionScan.SAFE

open Cslib.Bioinformatics.PopulationGenetics.HudsonKaplan (carriers)
open Finset

/-- The number of sampled haplotypes carrying the derived allele at site `e`. -/
def derivedCount {n s : ℕ} (M : Fin n → Fin s → Bool) (e : Fin s) : ℕ :=
  (carriers M e true).card

/-- The HAF score of sampled haplotype `r`, with each carried site weighted by its derived count. -/
def haf {n s : ℕ} (M : Fin n → Fin s → Bool) (r : Fin n) : ℕ :=
  ∑ j, if M r j then derivedCount M j else 0

/-- HAF mass of a set of sampled rows. Repeated sequences at different indices count separately. -/
def hafMass {n s : ℕ} (M : Fin n → Fin s → Bool) (rows : Finset (Fin n)) : ℕ :=
  ∑ r ∈ rows, haf M r

/-- Count HAF mass by columns: each site contributes its derived count once per carrier in
`rows`. With focal carriers for `rows`, the intersection counts co-carriage of the two sites. -/
theorem hafMass_eq_sum_inter {n s : ℕ} (M : Fin n → Fin s → Bool) (rows : Finset (Fin n)) :
    hafMass M rows = ∑ j, (rows ∩ carriers M j true).card * derivedCount M j := by
  unfold hafMass haf
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  have hfilter : rows.filter (fun r ↦ M r j = true) = rows ∩ carriers M j true := by
    ext r
    simp [carriers]
  rw [← sum_filter, hfilter, sum_const, Nat.nsmul_eq_mul]

/-- Total HAF counts ordered pairs of carriers (including self-pairs) at each site. -/
theorem total_hafMass_eq_sum_sq {n s : ℕ} (M : Fin n → Fin s → Bool) :
    hafMass M univ = ∑ j, derivedCount M j ^ 2 := by
  simp [hafMass_eq_sum_inter, derivedCount, sq]

/-- The denominator of `phi` is positive exactly when some site has a carrier. -/
theorem total_hafMass_pos_iff {n s : ℕ} (M : Fin n → Fin s → Bool) :
    0 < hafMass M univ ↔ ∃ j, 0 < derivedCount M j := by
  simp [total_hafMass_eq_sum_sq, sum_pos_iff, Nat.pos_iff_ne_zero]

/-- Carrier and noncarrier mass partition the total, even when their HAF value sets overlap. -/
theorem hafMass_carriers_add_noncarriers {n s : ℕ} (M : Fin n → Fin s → Bool) (e : Fin s) :
    hafMass M (carriers M e true) + hafMass M (carriers M e false) = hafMass M univ := by
  simpa [hafMass, carriers] using
    (sum_filter_add_sum_filter_not univ (fun r ↦ M r e = true) (haf M))

/-- The focal site alone contributes its squared derived count to its carriers' HAF mass. -/
theorem derivedCount_sq_le_carrierMass {n s : ℕ} (M : Fin n → Fin s → Bool) (e : Fin s) :
    derivedCount M e ^ 2 ≤ hafMass M (carriers M e true) := by
  rw [hafMass_eq_sum_inter]
  simpa only [inter_self, sq, derivedCount] using
    (single_le_sum_of_canonicallyOrdered
      (f := fun j ↦ ((carriers M e true) ∩ carriers M j true).card * derivedCount M j)
      (mem_univ e))

/-- The sample frequency of the focal derived allele (totalized to zero for an empty sample). -/
noncomputable def frequency {n s : ℕ} (M : Fin n → Fin s → Bool) (e : Fin s) : ℝ :=
  (derivedCount M e : ℝ) / n

/-- Fraction of attained HAF values represented among carriers (equation 1). The denominator
counts each value once, even when carriers and noncarriers share it; it is zero only for an
empty sample, where the quotient is totalized to zero. -/
noncomputable def kappa {n s : ℕ} (M : Fin n → Fin s → Bool) (e : Fin s) : ℝ :=
  (((carriers M e true).image (haf M)).card : ℝ) / (univ.image (haf M)).card

/-- Fraction of sampled HAF mass attributable to carriers (equation 2). The quotient is
totalized to zero when the total mass vanishes. -/
noncomputable def phi {n s : ℕ} (M : Fin n → Fin s → Bool) (e : Fin s) : ℝ :=
  (hafMass M (carriers M e true) : ℝ) / hafMass M univ

/-- Signed SAFE score (equation 3), undefined at an absent or fixed focal allele. -/
noncomputable def score? {n s : ℕ} (M : Fin n → Fin s → Bool) (e : Fin s) : Option ℝ :=
  if 0 < derivedCount M e ∧ derivedCount M e < n then
    some ((phi M e - kappa M e) / Real.sqrt (frequency M e * (1 - frequency M e)))
  else none

/-- SAFE is undefined exactly at absent or fixed focal alleles (including an empty sample). -/
theorem score?_eq_none_iff {n s : ℕ} (M : Fin n → Fin s → Bool) (e : Fin s) :
    score? M e = none ↔ derivedCount M e = 0 ∨ derivedCount M e = n := by
  have hle : derivedCount M e ≤ n := by
    simpa [derivedCount] using (carriers M e true).card_le_univ
  unfold score?
  split <;> simp_all <;> omega

/-- A segregating derived allele has sample frequency strictly between zero and one. -/
theorem frequency_mem_Ioo {n s : ℕ} (M : Fin n → Fin s → Bool) {e : Fin s}
    (hpos : 0 < derivedCount M e) (hlt : derivedCount M e < n) : frequency M e ∈ Set.Ioo 0 1 := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (hpos.trans hlt)
  exact ⟨div_pos (Nat.cast_pos.mpr hpos) hn, (div_lt_one hn).mpr (Nat.cast_lt.mpr hlt)⟩

/-- The square-root denominator in SAFE is strictly positive whenever the site segregates. -/
theorem score_denominator_pos {n s : ℕ} (M : Fin n → Fin s → Bool) {e : Fin s}
    (hpos : 0 < derivedCount M e) (hlt : derivedCount M e < n) :
    0 < Real.sqrt (frequency M e * (1 - frequency M e)) := by
  have hf := frequency_mem_Ioo M hpos hlt
  exact Real.sqrt_pos.mpr (mul_pos hf.1 (sub_pos.mpr hf.2))

private theorem ratio_mem_Ioc {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (a : ℝ) / b ∈ Set.Ioc 0 1 := by
  have hb : 0 < (b : ℝ) := Nat.cast_pos.mpr (ha.trans_le hab)
  exact ⟨div_pos (Nat.cast_pos.mpr ha) hb, (div_le_one hb).mpr (Nat.cast_le.mpr hab)⟩

/-- For a present allele, at least one HAF value is represented among carriers, and every
such value is represented in the entire sample. -/
theorem kappa_mem_Ioc {n s : ℕ} (M : Fin n → Fin s → Bool) {e : Fin s}
    (hpos : 0 < derivedCount M e) : kappa M e ∈ Set.Ioc 0 1 := by
  have hC : (carriers M e true).Nonempty := card_pos.mp hpos
  exact ratio_mem_Ioc (card_pos.mpr (hC.image (haf M)))
    (card_le_card (image_subset_image (subset_univ _)))

/-- A present allele's carriers have positive HAF mass, bounded by the total mass. -/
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

/-- Relabeling the sample rows transports each row's HAF score. -/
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

/-- The fraction of represented HAF values is independent of the ordering of sampled rows. -/
theorem kappa_reindex {n s : ℕ} (M : Fin n → Fin s → Bool) (ρ : Equiv.Perm (Fin n)) (e : Fin s) :
    kappa (M ∘ ρ) e = kappa M e := by
  have hall := image_haf_reindex M ρ univ
  rw [map_univ_equiv] at hall
  simp only [kappa, carriers_reindex, image_haf_reindex, hall]

/-- The fraction of HAF mass is independent of the ordering of sampled rows. -/
theorem phi_reindex {n s : ℕ} (M : Fin n → Fin s → Bool) (ρ : Equiv.Perm (Fin n)) (e : Fin s) :
    phi (M ∘ ρ) e = phi M e := by
  have hall := hafMass_reindex M ρ univ
  rw [map_univ_equiv] at hall
  simp only [phi, carriers_reindex, hafMass_reindex, hall]

/-- Permuting the sample rows changes neither definedness nor the value of SAFE. -/
theorem score?_reindex {n s : ℕ} (M : Fin n → Fin s → Bool) (ρ : Equiv.Perm (Fin n)) (e : Fin s) :
    score? (M ∘ ρ) e = score? M e := by
  simp only [score?, frequency, derivedCount_reindex, phi_reindex, kappa_reindex]

end Domains.Biology.PopulationGenetics.SelectionScan.SAFE
