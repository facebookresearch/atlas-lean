/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The last h-vector entry of a loopless rank-two matroid

For a loopless rank-two matroid on all of `Fin n`, independent pairs connect different
parallel classes. This gives the partition-size formula for the last h-vector entry.
The proof adapts the formalization of Erik Stokes, *The h-vectors of 1-dimensional Matroid
Complexes and a Conjecture of Stanley*, arXiv:0903.3569v1, Theorem 3.5.
-/

namespace Matroid

open Finset

private noncomputable def colorFiber {α β : Type*} [Fintype α]
    (f : α → β) (i : β) : Finset α := by
  classical
  exact univ.filter (fun x => f x = i)

private noncomputable def crossPairs {α β : Type*} [Fintype α]
    (f : α → β) : Finset (Finset α) := by
  classical
  exact (univ.powersetCard 2).filter (fun F => Set.InjOn f (F : Set α))

private lemma mem_colorFiber {α β : Type*} [Fintype α]
    (f : α → β) (i : β) (x : α) : x ∈ colorFiber f i ↔ f x = i := by
  classical
  simp [colorFiber]

private lemma mem_crossPairs {α β : Type*} [Fintype α]
    (f : α → β) (F : Finset α) :
    F ∈ crossPairs f ↔ F.card = 2 ∧ Set.InjOn f (F : Set α) := by
  classical
  simp [crossPairs]

private lemma fiber_sum {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) : ∑ i, (colorFiber f i).card = Fintype.card α := by
  classical
  simpa [colorFiber] using
    Finset.sum_card_fiberwise_eq_card_filter (univ : Finset α) (univ : Finset β) f

private lemma fiber_pos {α β : Type*} [Fintype α]
    (f : α → β) (hf : Function.Surjective f) (i : β) :
    0 < (colorFiber f i).card := by
  obtain ⟨x, hx⟩ := hf i
  exact card_pos.mpr ⟨x, (mem_colorFiber f i x).2 hx⟩

private lemma pair_not_injective {α β : Type*} [Fintype α]
    (f : α → β) {F : Finset α} (hF : F.card = 2) :
    ¬ Set.InjOn f (F : Set α) ↔ ∃ i, F ⊆ colorFiber f i := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hF
  simp only [coe_pair, Set.injOn_pair]
  constructor
  · intro h
    have hfeq : f a = f b := by
      by_contra hn
      exact h (fun he => (hn he).elim)
    refine ⟨f a, ?_⟩
    intro x hx
    rcases (show x = a ∨ x = b by simpa only [mem_insert, mem_singleton] using hx) with rfl | rfl
    · exact (mem_colorFiber f _ _).2 rfl
    · exact (mem_colorFiber f _ _).2 hfeq.symm
  · rintro ⟨i, hi⟩ hinj
    have ha := (mem_colorFiber f i a).1 (hi (by simp))
    have hb := (mem_colorFiber f i b).1 (hi (by simp))
    exact hab (hinj (ha.trans hb.symm))

private lemma crossPairs_card {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) :
    (crossPairs f).card + ∑ i, ((colorFiber f i).card).choose 2 =
      (Fintype.card α).choose 2 := by
  classical
  let P : Finset (Finset α) := (univ : Finset α).powersetCard 2
  have heq : P.filter (fun F : Finset α => ¬ Set.InjOn f (F : Set α)) =
      univ.biUnion (fun i => (colorFiber f i).powersetCard 2) := by
    ext F
    simp only [mem_filter, mem_biUnion, mem_univ, true_and, mem_powersetCard,
      subset_univ, P]
    constructor
    · rintro ⟨hcard, hnot⟩
      obtain ⟨i, hi⟩ := (pair_not_injective f hcard).1 hnot
      exact ⟨i, hi, hcard⟩
    · rintro ⟨i, hi, hcard⟩
      exact ⟨hcard, (pair_not_injective f hcard).2 ⟨i, hi⟩⟩
  have hdisj : ((univ : Finset β) : Set β).PairwiseDisjoint
      (fun i => (colorFiber f i).powersetCard 2) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro F hi hj
    obtain ⟨hi, hcard⟩ := mem_powersetCard.mp hi
    obtain ⟨hj, _⟩ := mem_powersetCard.mp hj
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < F.card)
    exact hij (((mem_colorFiber f i x).1 (hi hx)).symm.trans
      ((mem_colorFiber f j x).1 (hj hx)))
  have hcount := card_filter_add_card_filter_not (s := P)
    (fun F : Finset α => Set.InjOn f (F : Set α))
  rw [heq, card_biUnion hdisj] at hcount
  simpa only [card_powersetCard, card_univ, P, crossPairs] using hcount

private lemma choose_shift (n : ℕ) (hn : 1 ≤ n) :
    (n.choose 2 : ℤ) = ((n - 1).choose 2 : ℤ) + (n : ℤ) - 1 := by
  have h : n = (n - 1) + 1 := by omega
  have hp : n.choose 2 = (n - 1) + (n - 1).choose 2 := by
    conv_lhs => rw [h]
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  rw [hp, Nat.cast_add]
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [hcast]
  omega

private lemma fiber_card_comp_equiv {α β ι : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ι) (i : ι) :
    (colorFiber (f ∘ e) i).card = (colorFiber f i).card := by
  classical
  have h := Fintype.card_congr
    (e.subtypeEquiv (p := fun x => f (e x) = i) (q := fun y => f y = i)
      (fun _ => Iff.rfl))
  simpa [Fintype.card_subtype, colorFiber, Function.comp_def] using h

private lemma sigma_fiber_card {k : ℕ} (m : Fin k → ℕ) (i : Fin k) :
    (colorFiber (fun x : (j : Fin k) × Fin (m j + 1) => x.1) i).card = m i + 1 := by
  classical
  have h := Fintype.card_congr (Equiv.sigmaSubtype (β := fun j => Fin (m j + 1)) i)
  simpa [Fintype.card_subtype, colorFiber] using h

private lemma parameters_coloring {n k : ℕ} (m : Fin k → ℕ)
    (hsum : (∑ i, (m i : ℤ)) = (n : ℤ) - (k : ℤ)) :
    ∃ f : Fin n → Fin k, ∀ i, (colorFiber f i).card = m i + 1 := by
  classical
  have hz : (((∑ i, m i) + k : ℕ) : ℤ) = (n : ℤ) := by
    rw [Nat.cast_add, Nat.cast_sum]
    omega
  have hnat : (∑ i, m i) + k = n := Int.ofNat_inj.mp hz
  let A := (i : Fin k) × Fin (m i + 1)
  have hcard : Fintype.card A = n := by
    dsimp [A]
    simp only [Fintype.card_sigma, Fintype.card_fin, sum_add_distrib, sum_const,
      card_univ, nsmul_eq_mul, mul_one]
    exact hnat
  let e : Fin n ≃ A := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun x => (e x).1, ?_⟩
  intro i
  change (colorFiber ((fun x : A => x.1) ∘ e) i).card = m i + 1
  rw [fiber_card_comp_equiv]
  exact sigma_fiber_card m i

private lemma h2_crossPairs {n k : ℕ} (f : Fin n → Fin k) (m : Fin k → ℕ)
    (hf : ∀ i, (colorFiber f i).card = m i + 1) (hn : 1 ≤ n) :
    1 - (n : ℤ) + ((crossPairs f).card : ℤ) =
      ((n - 1).choose 2 : ℤ) - ∑ i, ((m i + 1).choose 2 : ℤ) := by
  have h := congrArg (fun x : ℕ => (x : ℤ)) (crossPairs_card f)
  simp only [Nat.cast_add, Nat.cast_sum, Fintype.card_fin, hf] at h
  have hchoose := choose_shift n hn
  omega

private lemma two_le_of_crossPairs_nonempty {α : Type*} [Fintype α] {k : ℕ}
    {f : α → Fin k} (hf : (crossPairs f).Nonempty) : 2 ≤ k := by
  classical
  obtain ⟨F, hF⟩ := hf
  obtain ⟨hcard, hinj⟩ := (mem_crossPairs f F).1 hF
  have hle := card_le_card (subset_univ (F.image f))
  rwa [card_image_of_injOn hinj, hcard, card_univ, Fintype.card_fin] at hle

private lemma exists_coloring {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (hL : M.Loopless) :
    ∃ (k : ℕ) (f : Fin n → Fin k), Function.Surjective f ∧
      (crossPairs f : Set (Finset (Fin n))) =
        {F : Finset (Fin n) | M.Indep (F : Set (Fin n)) ∧ F.card = 2} := by
  classical
  let := hL
  have hnonloop (a : Fin n) : M.IsNonloop a := M.isNonloop_of_loopless (by simp [hE])
  let s := Setoid.ker (fun a : Fin n => M.closure {a})
  let e := Fintype.equivFin (Quotient s)
  let f := e ∘ Quotient.mk s
  refine ⟨_, f, e.surjective.comp Quotient.mk_surjective, ?_⟩
  have heq (a b : Fin n) : f a = f b ↔ M.closure {a} = M.closure {b} := by
    change e (Quotient.mk s a) = e (Quotient.mk s b) ↔ _
    rw [e.injective.eq_iff, Quotient.eq]
    rfl
  ext F
  change F ∈ crossPairs f ↔ M.Indep (F : Set (Fin n)) ∧ F.card = 2
  rw [mem_crossPairs, and_comm]
  by_cases hF : F.card = 2
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hF
    simp only [card_pair hab, and_true, coe_pair, Set.injOn_pair]
    have hne : a ∉ ({b} : Set (Fin n)) := by simpa using hab
    rw [← (hnonloop b).indep.notMem_closure_iff_of_notMem hne (by simp [hE])]
    have hclosure : M.closure {a} = M.closure {b} ↔ a ∈ M.closure {b} :=
      ⟨fun h => by rw [← h]; exact M.mem_closure_self a,
        (hnonloop a).closure_eq_of_mem_closure⟩
    rw [← hclosure, ← heq]
    exact ⟨fun h he => hab (h he), fun h he => (h he).elim⟩
  · simp [hF]

private noncomputable def coloringMatroid {α β : Type*} (f : α → β) : Matroid α := by
  classical
  refine (IndepMatroid.ofFinset Set.univ
    (fun F => F.card ≤ 2 ∧ Set.InjOn f (F : Set α))
    (by simp) (fun _ _ hJ hIJ => ⟨(card_le_card hIJ).trans hJ.1, hJ.2.mono hIJ⟩)
    ?_ (fun _ _ => Set.subset_univ _)).matroid
  intro I J hI hJ hIJ
  have hcard : (I.image f).card < (J.image f).card := by
    rwa [card_image_of_injOn hI.2, card_image_of_injOn hJ.2]
  obtain ⟨y, hy, hny⟩ := exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  have hxI : x ∉ I := fun hxI => hny (mem_image_of_mem f hxI)
  refine ⟨x, hx, hxI, ?_, ?_⟩
  · rw [card_insert_of_notMem hxI]
    exact hIJ.trans_le hJ.1
  · rw [coe_insert, Set.injOn_insert (by simpa using hxI), and_iff_right hI.2]
    rw [← coe_image]
    exact hny

private lemma coloringMatroid_indep {α β : Type*} (f : α → β) (F : Finset α) :
    (coloringMatroid f).Indep (F : Set α) ↔ F.card ≤ 2 ∧ Set.InjOn f (F : Set α) := by
  classical
  simp [coloringMatroid]

private lemma coloringMatroid_loopless {α β : Type*} (f : α → β) :
    (coloringMatroid f).Loopless := by
  classical
  rw [loopless_iff_forall_isNonloop]
  intro x _
  rw [← indep_singleton]
  simpa using (coloringMatroid_indep f {x}).2 (by simp)

private lemma coloringMatroid_eRank {α β : Type*} [Finite α] (f : α → β)
    {x y : α} (hxy : f x ≠ f y) : (coloringMatroid f).eRank = 2 := by
  classical
  let := Fintype.ofFinite α
  apply le_antisymm
  · obtain ⟨B, hB⟩ := (coloringMatroid f).exists_isBase
    have hc := ((coloringMatroid_indep f B.toFinset).1 (by simpa using hB.indep)).1
    rw [← hB.encard_eq_eRank, Set.encard_eq_coe_toFinset_card]
    exact_mod_cast hc
  · have hne : x ≠ y := fun h => hxy (congrArg f h)
    have hind := (coloringMatroid_indep f {x, y}).2
      ⟨card_le_two, by simpa only [coe_pair, Set.injOn_pair] using (fun h => (hxy h).elim)⟩
    have hle := hind.encard_le_eRank
    rw [Set.encard_coe_eq_coe_finsetCard, card_pair hne] at hle
    exact hle

private lemma coloringMatroid_pair_count {α β : Type*} [Fintype α] (f : α → β) :
    {F : Finset α | (coloringMatroid f).Indep (F : Set α) ∧ F.card = 2}.ncard =
      (crossPairs f).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq, mem_coe, mem_crossPairs, coloringMatroid_indep]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩⟩

/-- An integer `h₂` is realizable as `1 - n` plus the number of independent pairs in a loopless
rank-two matroid on all of `Fin n` iff it has the displayed binomial form for a partition into
`k ≥ 2` positive parts of sizes `m i + 1`. -/
public theorem exists_rank_two_h2_iff {n : ℕ} {h₂ : ℤ} :
    (∃ M : Matroid (Fin n), M.E = Set.univ ∧ M.Loopless ∧ M.eRank = 2 ∧
      h₂ = 1 - (n : ℤ) +
        ({F : Finset (Fin n) | M.Indep (F : Set (Fin n)) ∧ F.card = 2}.ncard : ℤ)) ↔
    ∃ (k : ℕ) (m : Fin k → ℕ), 2 ≤ k ∧
      (∑ i, (m i : ℤ)) = (n : ℤ) - (k : ℤ) ∧
      h₂ = ((n - 1).choose 2 : ℤ) - ∑ i, ((m i + 1).choose 2 : ℤ) := by
  classical
  constructor
  · rintro ⟨M, hE, hL, hr, hh⟩
    obtain ⟨k, f, hsurj, hpairs⟩ := exists_coloring M hE hL
    have hnonempty : (crossPairs f).Nonempty := by
      obtain ⟨B, hB⟩ := M.exists_isBase
      have hBcard := hB.encard_eq_eRank.trans hr
      rw [Set.encard_eq_coe_toFinset_card] at hBcard
      have h : B.toFinset ∈ ({F : Finset (Fin n) |
          M.Indep (F : Set (Fin n)) ∧ F.card = 2} : Set _) :=
        ⟨by simpa using hB.indep, by exact_mod_cast hBcard⟩
      rw [← hpairs] at h
      exact ⟨B.toFinset, h⟩
    have hk := two_le_of_crossPairs_nonempty hnonempty
    have hkn : k ≤ n := by simpa using Fintype.card_le_of_surjective f hsurj
    let m : Fin k → ℕ := fun i => (colorFiber f i).card - 1
    have hm (i : Fin k) : (colorFiber f i).card = m i + 1 :=
      (Nat.sub_add_cancel (fiber_pos f hsurj i)).symm
    have hsum : (∑ i, m i) + k = n := by
      simpa [hm, sum_add_distrib] using (fiber_sum f)
    have hsum' := congrArg (fun x : ℕ => (x : ℤ)) hsum
    simp only [Nat.cast_add, Nat.cast_sum] at hsum'
    rw [← hpairs, Set.ncard_coe_finset] at hh
    exact ⟨k, m, hk, by omega, hh.trans (h2_crossPairs f m hm (by omega))⟩
  · rintro ⟨k, m, hk, hsum, hh⟩
    obtain ⟨f, hf⟩ := parameters_coloring m hsum
    have hsurj (i : Fin k) : ∃ x, f x = i := by
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [hf]; omega : 0 < (colorFiber f i).card)
      exact ⟨x, (mem_colorFiber f i x).1 hx⟩
    obtain ⟨x, hx⟩ := hsurj ⟨0, by omega⟩
    obtain ⟨y, hy⟩ := hsurj ⟨1, by omega⟩
    have hxy : f x ≠ f y := by
      rw [hx, hy]
      exact fun h => Nat.zero_ne_one (congrArg Fin.val h)
    have hkn : k ≤ n := by simpa using Fintype.card_le_of_surjective f hsurj
    refine ⟨coloringMatroid f, rfl, coloringMatroid_loopless f, coloringMatroid_eRank f hxy, ?_⟩
    rw [coloringMatroid_pair_count]
    exact hh.trans (h2_crossPairs f m hf (by omega)).symm

/-- Stokes's Theorem 3.5, in its form with `2 ≤ n` and `0 ≤ h₂`. Under these hypotheses,
the sum and binomial formula already force `2 ≤ k`. -/
public theorem exists_rank_two_h2_iff_of_nonneg {n : ℕ} {h₂ : ℤ} (hn : 2 ≤ n) (hh₂ : 0 ≤ h₂) :
    (∃ M : Matroid (Fin n), M.E = Set.univ ∧ M.Loopless ∧ M.eRank = 2 ∧
      h₂ = 1 - (n : ℤ) +
        ({F : Finset (Fin n) | M.Indep (F : Set (Fin n)) ∧ F.card = 2}.ncard : ℤ)) ↔
    ∃ (k : ℕ) (m : Fin k → ℕ),
      (∑ i, (m i : ℤ)) = (n : ℤ) - (k : ℤ) ∧
      h₂ = ((n - 1).choose 2 : ℤ) - ∑ i, ((m i + 1).choose 2 : ℤ) := by
  rw [exists_rank_two_h2_iff]
  constructor
  · rintro ⟨k, m, _, hs, hh⟩
    exact ⟨k, m, hs, hh⟩
  · rintro ⟨k, m, hs, hh⟩
    obtain ⟨f, hf⟩ := parameters_coloring m hs
    have hvalue := hh.trans (h2_crossPairs f m hf (by omega)).symm
    have hpos : 0 < (crossPairs f).card := by omega
    exact ⟨k, m, two_le_of_crossPairs_nonempty (card_pos.mp hpos), hs, hh⟩

end Matroid
