/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Radiation model of commuting fluxes

This module defines the intervening population `s_ij` and the radiation-model
commuting flux `T_ij`, and proves that, for positive populations, the radiation
weight is a difference of two fractions; that in a complete enumeration of the
destinations in strictly increasing distance from the origin every prefix flux
sum telescopes, with total outflow `T_i * (1 - m_i / M)`, where `M` includes
the origin; and that, with populations and commuter counts fixed, preserving
the order of distances from the origin among destinations, ties included,
preserves intervening populations and fluxes.

Sources: M. Tizzoni, P. Bajardi, A. Decuyper, et al., "On the use of human mobility proxies
for modeling epidemics", PLoS Computational Biology 10(7) (2014) e1003716, Materials and
Methods, radiation model Eq. (1), doi:10.1371/journal.pcbi.1003716; F. Simini,
M. C. González, A. Maritan, A.-L. Barabási, "A universal model for mobility and migration
patterns", Nature 484 (2012) 96–100, doi:10.1038/nature10856.
-/

@[expose] public section

namespace WantedExt.Biology.RadiationModelWanted

open scoped BigOperators

open Classical in
/-- The intervening population `s_ij`: the total population of the locations whose distance from
the origin `i` is at most `distance i j`, excluding the origin `i` and the destination `j`
(Simini et al. 2012; Tizzoni et al. 2014, Materials and Methods). -/
noncomputable def interveningPopulation {ι : Type*} [Fintype ι]
    (population : ι → ℝ) (distance : ι → ι → ℝ) (i j : ι) : ℝ :=
  ∑ k ∈ Finset.univ.filter
    (fun k => k ≠ i ∧ k ≠ j ∧ distance i k ≤ distance i j), population k

/-- Radiation-model commuting flux from the origin `i` to a distinct destination `j`:
`T_ij = T_i * m_i * n_j / ((m_i + s_ij) * (m_i + n_j + s_ij))`, where `T_i = commuters i`,
`m_i = population i`, `n_j = population j` and `s_ij` is the intervening population. -/
noncomputable def flux {ι : Type*} [Fintype ι]
    (population commuters : ι → ℝ) (distance : ι → ι → ℝ) (i j : ι) : ℝ :=
  let s := interveningPopulation population distance i j
  commuters i * (population i * population j /
    ((population i + s) * (population i + population j + s)))

/-- The radiation weight as a difference of two fractions, over abstract denominators
`m + P` and `m + n + P`. -/
private theorem weight_eq_sub (m P n : ℝ) (hS : m + P ≠ 0) (hSn : m + n + P ≠ 0) :
    m * n / ((m + P) * (m + n + P)) = m / (m + P) - m / (m + n + P) := by
  field_simp
  ring

/-- **Radiation model of commuting fluxes.** In a finite system of positive populations,
with nonnegative commuter counts and distances, the radiation weight is a difference of
two fractions. A complete enumeration of destinations in strictly increasing distance order
has intervening populations given by prefix sums, starting at zero and increasing by the
preceding destination's population. In that case every prefix flux sum telescopes, and total
outflow is
`T_i * (1 - m_i / (m_i + ∑ j ≠ i, m_j)) = T_i * (1 - m_i / M)`, where `M` includes
the origin. The absolute shortfall is `T_i * m_i / M`; strict shortfall and the relative
shortfall `m_i / M` require `T_i > 0`. Preserving the distance order, including ties,
preserves intervening populations and fluxes when populations and commuter counts are fixed.
Distances are represented by a nonnegative array; no metric axioms are needed. Closed balls
are used, with the destination excluded. As a remark on this convention, not part of the
statement: in the strictly ordered case the open and closed balls give the same intervening
population.

Sources: M. Tizzoni, P. Bajardi, A. Decuyper, et al., "On the use of human mobility proxies
for modeling epidemics", PLoS Computational Biology 10(7) (2014) e1003716, Materials and
Methods, radiation model Eq. (1), doi:10.1371/journal.pcbi.1003716; F. Simini,
M. C. González, A. Maritan, A.-L. Barabási, "A universal model for mobility and migration
patterns", Nature 484 (2012) 96–100, doi:10.1038/nature10856. -/
public theorem radiationModel_properties {ι : Type*} [Fintype ι] [DecidableEq ι]
    (population commuters : ι → ℝ) (distance : ι → ι → ℝ)
    (hpopulation : ∀ j, 0 < population j) (hcommuters : ∀ j, 0 ≤ commuters j)
    (hdistance : ∀ j k, 0 ≤ distance j k) (i : ι) :
    let s := interveningPopulation population distance i
    let f := flux population commuters distance i
    let destinations := Finset.univ.erase i
    let M := ∑ j, population j
    let outflow := ∑ j ∈ destinations, f j
    (∀ j ∈ destinations,
      population i * population j /
          ((population i + s j) * (population i + population j + s j)) =
        population i / (population i + s j) -
          population i / (population i + population j + s j)) ∧
    (∀ (L : ℕ) (e : Fin L ≃ {j : ι // j ≠ i}),
      StrictMono (fun k => distance i (e k)) →
      (∀ k : Fin L,
        s (e k) = ∑ a ∈ Finset.univ.filter (fun a : Fin L => a < k), population (e a)) ∧
      (∀ hL : 0 < L, s (e ⟨0, hL⟩) = 0) ∧
      (∀ (k : Fin L) (hk : k.val + 1 < L),
        s (e ⟨k.val + 1, hk⟩) = s (e k) + population (e k)) ∧
      (∀ q : ℕ, q ≤ L →
        (∑ k ∈ Finset.univ.filter (fun k : Fin L => k.val < q), f (e k)) =
          commuters i * (1 - population i /
            (population i +
              ∑ k ∈ Finset.univ.filter (fun k : Fin L => k.val < q), population (e k)))) ∧
      M = population i + ∑ j ∈ destinations, population j ∧
      outflow = commuters i *
        (1 - population i / (population i + ∑ j ∈ destinations, population j)) ∧
      outflow = commuters i * (1 - population i / M) ∧
      commuters i - outflow = commuters i * (population i / M) ∧
      0 ≤ outflow ∧ outflow ≤ commuters i ∧
      (0 < commuters i →
        outflow < commuters i ∧ (commuters i - outflow) / commuters i = population i / M)) ∧
    (∀ distance' : ι → ι → ℝ,
      (∀ j k, 0 ≤ distance' j k) →
      (∀ j ∈ destinations, ∀ k ∈ destinations,
        distance' i k ≤ distance' i j ↔ distance i k ≤ distance i j) →
      ∀ j ∈ destinations,
        interveningPopulation population distance' i j = s j ∧
        flux population commuters distance' i j = f j)
    := by
  intro s f destinations M outflow
  have _ := hdistance
  have hm : 0 < population i := hpopulation i
  have hT : 0 ≤ commuters i := hcommuters i
  have hs_eq : ∀ j, s j = interveningPopulation population distance i j := fun j => rfl
  have hf_eq : ∀ j, f j = flux population commuters distance i j := fun j => rfl
  have hs_nonneg : ∀ j, 0 ≤ s j := by
    intro j
    rw [hs_eq j]
    simp only [interveningPopulation]
    exact Finset.sum_nonneg (fun k _ => le_of_lt (hpopulation k))
  refine ⟨?_, ?_, ?_⟩
  · intro j _
    have hpos1 : 0 < population i + s j := add_pos_of_pos_of_nonneg hm (hs_nonneg j)
    have hpos2 : 0 < population i + population j + s j :=
      add_pos_of_pos_of_nonneg (add_pos hm (hpopulation j)) (hs_nonneg j)
    exact weight_eq_sub _ _ _ (ne_of_gt hpos1) (ne_of_gt hpos2)
  · intro L e hmono
    have hB1 : ∀ k : Fin L,
        s (e k) = ∑ a ∈ Finset.univ.filter (fun a : Fin L => a < k), population (e a) := by
      intro k
      rw [hs_eq]
      simp only [interveningPopulation]
      have himg : (∑ x ∈ (Finset.univ.filter (fun a : Fin L => a < k)).image
          (fun a => ↑(e a)), population x) =
          ∑ a ∈ Finset.univ.filter (fun a : Fin L => a < k), population ↑(e a) :=
        Finset.sum_image (fun a _ b _ hab => e.injective (Subtype.ext hab))
      rw [← himg]
      refine Finset.sum_congr ?_ (fun x _ => rfl)
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hxi, hxk, hle⟩
        have hx : ↑(e (e.symm ⟨x, hxi⟩)) = x :=
          congrArg Subtype.val (e.apply_symm_apply ⟨x, hxi⟩)
        refine ⟨e.symm ⟨x, hxi⟩, ?_, hx⟩
        apply lt_of_le_of_ne _ _
        · apply (hmono.le_iff_le).mp
          change distance i ↑(e (e.symm ⟨x, hxi⟩)) ≤ distance i ↑(e k)
          rw [hx]
          exact hle
        · intro hcon
          apply hxk
          rw [← hx, hcon]
      · rintro ⟨a, ha, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · exact (e a).2
        · intro hcon
          have hak : a = k := e.injective (Subtype.ext hcon)
          exact (ne_of_lt ha) hak
        · exact hmono.monotone (le_of_lt ha)
    have hB2 : ∀ hL : 0 < L, s (e ⟨0, hL⟩) = 0 := by
      intro hL
      rw [hB1 ⟨0, hL⟩]
      have hempty : Finset.univ.filter (fun a : Fin L => a < ⟨0, hL⟩) = ∅ := by
        apply Finset.filter_false_of_mem
        intro a _
        rw [Fin.lt_def]
        exact Nat.not_lt_zero _
      rw [hempty, Finset.sum_empty]
    have hB3 : ∀ (k : Fin L) (hk : k.val + 1 < L),
        s (e ⟨k.val + 1, hk⟩) = s (e k) + population (e k) := by
      intro k hk
      rw [hB1 ⟨k.val + 1, hk⟩, hB1 k]
      have hsplit : Finset.univ.filter (fun a : Fin L => a < ⟨k.val + 1, hk⟩) =
          insert k (Finset.univ.filter (fun a : Fin L => a < k)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h
          rw [Fin.lt_def] at h
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | heq
          · exact Or.inr (Fin.lt_def.mpr hlt)
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | h)
          · apply Fin.lt_def.mpr
            exact Nat.lt_succ_self _
          · rw [Fin.lt_def] at h ⊢
            exact lt_of_lt_of_le h (Nat.le_succ k.val)
      have hmem : k ∉ Finset.univ.filter (fun a : Fin L => a < k) := by
        intro hcon
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcon
        exact lt_irrefl k hcon
      rw [hsplit, Finset.sum_insert hmem]
      exact add_comm _ _
    have hB4 : ∀ q : ℕ, q ≤ L →
        (∑ k ∈ Finset.univ.filter (fun k : Fin L => k.val < q), f (e k)) =
          commuters i * (1 - population i /
            (population i +
              ∑ k ∈ Finset.univ.filter (fun k : Fin L => k.val < q), population (e k))) := by
      intro q
      induction q with
      | zero =>
        intro _
        have hempty : Finset.univ.filter (fun k : Fin L => k.val < 0) = ∅ := by
          apply Finset.filter_false_of_mem
          intro a _
          exact Nat.not_lt_zero _
        rw [hempty, Finset.sum_empty, Finset.sum_empty]
        rw [add_zero, div_self (ne_of_gt hm), sub_self, mul_zero]
      | succ q ih =>
        intro hqL
        have hqL' : q ≤ L := Nat.le_of_succ_le hqL
        have hq : q < L := hqL
        have hset : Finset.univ.filter (fun k : Fin L => k.val < q + 1) =
            insert ⟨q, hq⟩ (Finset.univ.filter (fun k : Fin L => k.val < q)) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | heq
            · exact Or.inr hlt
            · exact Or.inl (Fin.ext heq)
          · rintro (rfl | h)
            · exact Nat.lt_succ_self q
            · exact lt_of_lt_of_le h (Nat.le_succ q)
        have hmem : ⟨q, hq⟩ ∉ Finset.univ.filter (fun k : Fin L => k.val < q) := by
          intro hcon
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcon
          exact lt_irrefl q hcon
        have hfilter_eq : Finset.univ.filter (fun a : Fin L => a < ⟨q, hq⟩) =
            Finset.univ.filter (fun a : Fin L => a.val < q) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Fin.lt_def
        have hsP : s (e ⟨q, hq⟩) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin L => k.val < q), population (e k) := by
          rw [hB1 ⟨q, hq⟩, hfilter_eq]
        have hPnonneg : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin L => k.val < q),
            population (e k) := Finset.sum_nonneg (fun k _ => le_of_lt (hpopulation _))
        have hSne : population i + ∑ k ∈ Finset.univ.filter (fun k : Fin L => k.val < q),
            population (e k) ≠ 0 :=
          ne_of_gt (add_pos_of_pos_of_nonneg hm hPnonneg)
        have hSnne : population i + population (e ⟨q, hq⟩) +
            ∑ k ∈ Finset.univ.filter (fun k : Fin L => k.val < q), population (e k) ≠ 0 :=
          ne_of_gt (add_pos_of_pos_of_nonneg (add_pos hm (hpopulation _)) hPnonneg)
        have hweight := weight_eq_sub (population i)
          (∑ k ∈ Finset.univ.filter (fun k : Fin L => k.val < q), population (e k))
          (population (e ⟨q, hq⟩)) hSne hSnne
        have hsP' : interveningPopulation population distance i ↑(e ⟨q, hq⟩) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin L => k.val < q), population (e k) := hsP
        have hf : f (e ⟨q, hq⟩) = commuters i * (population i * population (e ⟨q, hq⟩) /
            ((population i + ∑ k ∈ Finset.univ.filter (fun k : Fin L => k.val < q),
              population (e k)) * (population i + population (e ⟨q, hq⟩) +
              ∑ k ∈ Finset.univ.filter (fun k : Fin L => k.val < q), population (e k)))) := by
          rw [hf_eq]
          simp only [flux]
          rw [hsP']
        rw [hset, Finset.sum_insert hmem, Finset.sum_insert hmem, ih hqL', hf, hweight]
        have heq : population i + (population (e ⟨q, hq⟩) +
            ∑ k ∈ Finset.univ.filter (fun k : Fin L => k.val < q), population (e k)) =
            population i + population (e ⟨q, hq⟩) +
            ∑ k ∈ Finset.univ.filter (fun k : Fin L => k.val < q), population (e k) := by
          ring
        rw [heq]
        field_simp
        ring
    have hB5 : M = population i + ∑ j ∈ destinations, population j :=
      (Finset.add_sum_erase Finset.univ population (Finset.mem_univ i)).symm
    have hB6 : outflow = commuters i *
        (1 - population i / (population i + ∑ j ∈ destinations, population j)) := by
      have huniv : Finset.univ.filter (fun k : Fin L => k.val < L) = Finset.univ := by
        apply Finset.filter_true_of_mem
        intro k _
        exact k.2
      have hB4L := hB4 L le_rfl
      rw [huniv] at hB4L
      have hmap : (Finset.univ.image (fun a : Fin L => ↑(e a))) = Finset.univ.erase i := by
        ext x
        simp only [Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨a, _, rfl⟩
          exact ⟨(e a).2, Finset.mem_univ _⟩
        · rintro ⟨hxi, -⟩
          refine ⟨e.symm ⟨x, hxi⟩, Finset.mem_univ _, ?_⟩
          exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hxi⟩)
      have hfreidx : (∑ k ∈ Finset.univ, f (e k)) = ∑ j ∈ destinations, f j := by
        have h := Finset.sum_image (s := Finset.univ) (g := fun a : Fin L => ↑(e a))
          (f := f) (fun a _ b _ hab => e.injective (Subtype.ext hab))
        rw [hmap] at h
        exact h.symm
      have hpreidx : (∑ k ∈ Finset.univ, population (e k)) =
          ∑ j ∈ destinations, population j := by
        have h := Finset.sum_image (s := Finset.univ) (g := fun a : Fin L => ↑(e a))
          (f := population) (fun a _ b _ hab => e.injective (Subtype.ext hab))
        rw [hmap] at h
        exact h.symm
      rw [hfreidx, hpreidx] at hB4L
      exact hB4L
    have hB7 : outflow = commuters i * (1 - population i / M) := by
      rw [← hB5] at hB6
      exact hB6
    have hB8 : commuters i - outflow = commuters i * (population i / M) := by
      rw [hB7]
      ring
    have hM : 0 < M := by
      change (0:ℝ) < ∑ j, population j
      exact Finset.sum_pos (fun j _ => hpopulation j) ⟨i, Finset.mem_univ i⟩
    have hPdest : 0 ≤ ∑ j ∈ destinations, population j :=
      Finset.sum_nonneg (fun j _ => le_of_lt (hpopulation j))
    have hle : population i ≤ M := by
      rw [hB5]
      exact le_add_of_nonneg_right hPdest
    have hmM0 : 0 ≤ population i / M := div_nonneg (le_of_lt hm) (le_of_lt hM)
    have hmM1 : population i / M ≤ 1 := (div_le_one hM).mpr hle
    have hB9 : 0 ≤ outflow ∧ outflow ≤ commuters i := by
      have hX0 : (0:ℝ) ≤ 1 - population i / M := sub_nonneg.mpr hmM1
      have hX1 : (1:ℝ) - population i / M ≤ 1 := sub_le_self 1 hmM0
      rw [hB7]
      constructor
      · exact mul_nonneg hT hX0
      · have h := mul_le_mul_of_nonneg_left hX1 hT
        simpa using h
    have hB10 : 0 < commuters i →
        outflow < commuters i ∧ (commuters i - outflow) / commuters i = population i / M := by
      intro hTpos
      have hpos : 0 < population i / M := div_pos hm hM
      have hXlt : (1:ℝ) - population i / M < 1 := by
        have h := sub_lt_sub_left hpos (1:ℝ)
        simpa using h
      constructor
      · rw [hB7]
        have h := mul_lt_mul_of_pos_left hXlt hTpos
        simpa using h
      · rw [hB8]
        exact mul_div_cancel_left₀ _ hTpos.ne'
    exact ⟨hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, hB9.1, hB9.2, hB10⟩
  · intro distance' _ hord j hj
    have hP : ∀ k : ι, (k ≠ i ∧ k ≠ j ∧ distance' i k ≤ distance' i j) ↔
        (k ≠ i ∧ k ≠ j ∧ distance i k ≤ distance i j) := by
      intro k
      by_cases hki : k = i
      · subst hki
        simp
      · have hkdest : k ∈ destinations := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
        have hiff := hord j hj k hkdest
        exact and_congr Iff.rfl (and_congr Iff.rfl hiff)
    have hI : interveningPopulation population distance' i j = s j := by
      rw [hs_eq j]
      simp only [interveningPopulation]
      refine Finset.sum_congr ?_ (fun k _ => rfl)
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hP k
    have hF : flux population commuters distance' i j = f j := by
      simp only [flux]
      rw [hI]
      rfl
    exact ⟨hI, hF⟩

end WantedExt.Biology.RadiationModelWanted
