/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.SiteFrequencySpectrum
public import Domains.Biology.PopulationGenetics.MultispeciesCoalescent
import Domains.Biology.PopulationGenetics.Coalescent.SFSFuCovariance

/-!
# Closest reference haplotypes at a site

One target and `n ≥ 1` reference leaves are sampled. The closest references are the
leaves of the *other* lineage at the target's first merger, not all the leaves of the
resulting clade. Only the tree topology enters.

`randomJoining_closestCount` computes the probability of the count event on ranked histories;
`integral_closestCount` and `tendsto_integral_closestCount` give its mean and limit. The proof
conditions on the first pair, not on independence of nested clades. A fixed set of `m` current
reference blocks can be the eventual partner after an internal or an external reference merger,
or immediately if it consists of one block. Summing the resulting weights for all sets with
`u` descendants gives the law. The probability that all references form a clade, computed
from (1), has the same value as the endpoint mass in (2).
This is the topology law of random joining; no demographic time-change result is needed.

Source: Y. Si, B. Vanderwerff and S. Zöllner, *Why are rare variants hard to impute?*,
Genetics 217 (2021), doi:10.1093/genetics/iyab011, Methods, “Number of most closely
related templates”, equations (1)–(3).
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Domains.Biology.PopulationGenetics.Coalescent.ClosestReferenceHaplotypes

/-- For `n` reference leaves the mass at count `u` in Si et al., (2), is `4 / (u(u+1)(u+2))`
for `1 ≤ u < n` and `2 / (n(n+1))` for `u = n ≥ 1`. All other counts have mass zero;
in particular, the empty panel is assigned zero mass everywhere. -/
noncomputable def mass (n u : ℕ) : ℝ :=
  if u = 0 then 0 else if u < n then 4 / (u * (u + 1) * (u + 2) : ℝ)
  else if u = n then 2 / (u * (u + 1) : ℝ) else 0

/-- All masses are nonnegative, including the off-support zeros. -/
theorem mass_nonneg (n u : ℕ) : 0 ≤ mass n u := by
  unfold mass
  split_ifs <;> positivity

private lemma sum_interior (n : ℕ) (hn : 1 ≤ n) :
    (∑ u ∈ Ico 1 n, 4 / (u * (u + 1) * (u + 2) : ℝ)) =
      1 - 2 / (n * (n + 1) : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, ih]
    push_cast
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    field_simp
    ring

/-- For `n ≥ 1` reference leaves, the masses `mass n u` sum to one over `1 ≤ u ≤ n`. -/
theorem sum_mass {n : ℕ} (hn : 1 ≤ n) : ∑ u ∈ Icc 1 n, mass n u = 1 := by
  rw [← insert_right_Ico hn, sum_insert (by simp)]
  have hi : ∀ u ∈ Ico 1 n, mass n u = 4 / (u * (u + 1) * (u + 2) : ℝ) := by
    intro u hu
    obtain ⟨hu, hun⟩ := mem_Ico.mp hu
    simp [mass, hun, show u ≠ 0 by omega]
  rw [sum_congr rfl hi, sum_interior n hn]
  simp [mass, show n ≠ 0 by omega]

private lemma firstMoment_interior (n : ℕ) (hn : 1 ≤ n) :
    (∑ u ∈ Ico 1 n, 4 / ((u + 1) * (u + 2) : ℝ)) = 2 - 4 / (n + 1 : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, ih]
    push_cast
    field_simp
    ring

/-- For `n ≥ 1` references, the sum of `u * mass n u` over `1 ≤ u ≤ n` is `2n/(n+1)`,
the first moment in Si et al., (3). -/
theorem sum_mul_mass {n : ℕ} (hn : 1 ≤ n) :
    ∑ u ∈ Icc 1 n, (u : ℝ) * mass n u = 2 * n / (n + 1 : ℝ) := by
  rw [← insert_right_Ico hn, sum_insert (by simp)]
  have hi : ∀ u ∈ Ico 1 n, (u : ℝ) * mass n u = 4 / ((u + 1) * (u + 2) : ℝ) := by
    intro u hu
    obtain ⟨hu, hun⟩ := mem_Ico.mp hu
    simp only [mass, show u ≠ 0 by omega, hun, ↓reduceIte]
    have hu' : 0 < (u : ℝ) := by exact_mod_cast hu
    field_simp
  rw [sum_congr rfl hi, firstMoment_interior n hn]
  simp only [mass, show n ≠ 0 by omega, lt_irrefl, ↓reduceIte]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  field_simp
  ring

/-- The sum of `u * mass n u` over `1 ≤ u ≤ n` tends to two as `n` tends to infinity. -/
theorem tendsto_firstMoment : Tendsto (fun n : ℕ => ∑ u ∈ Icc 1 n, (u : ℝ) * mass n u)
    atTop (𝓝 2) := by
  have h := tendsto_const_nhds (x := (2 : ℝ)) |>.sub
    (tendsto_const_nhds (x := (2 : ℝ)) |>.mul tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [sum_mul_mass hn]
  field_simp
  ring

open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent

/-- For a fixed set `S` of `k` among `m` labeled leaves with `1 ≤ k < m`, the probability
under random joining that `S` forms a clade is `2 (k−1)! (m−k)! / ((k+1) (m−1)!)`
(Si et al., (1)). -/
theorem randomJoining_clade_factorials {m k : ℕ} (S : Finset (Fin m)) (hS : S.card = k)
    (hk : 1 ≤ k) (hkm : k < m) :
    (randomJoining m).real {h | IsClade h S} =
      2 * (k - 1).factorial * (m - k).factorial / ((k + 1 : ℝ) * (m - 1).factorial) := by
  rw [randomJoining_isClade S (by omega) (by omega), hS]
  have hf := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_factorial_mul_factorial hkm.le)
  rw [show k.factorial = k * (k - 1).factorial by
    simpa [Nat.sub_add_cancel hk] using Nat.factorial_succ (k - 1),
    show m.factorial = m * (m - 1).factorial by
      have hm : 1 ≤ m := by omega
      simpa [Nat.sub_add_cancel hm] using Nat.factorial_succ (m - 1)] at hf
  push_cast at hf
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hc : 0 < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkm.le
  field_simp
  linear_combination -hf

/-- For `n ≥ 1` and any target among `n + 1` labeled leaves, the probability under random
joining that the other `n` leaves form a clade is `mass n n`, the endpoint in Si et al., (2). -/
theorem randomJoining_all_references {n : ℕ} (hn : 1 ≤ n) (target : Fin (n + 1)) :
    (randomJoining (n + 1)).real {h | IsClade h (univ.erase target)} = mass n n := by
  have hc : (univ.erase target).card = n := by simp
  rw [randomJoining_isClade _ (by omega) (by omega), hc, Nat.choose_succ_self_right]
  simp only [mass, show n ≠ 0 by omega, lt_irrefl, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  field_simp

open SiteFrequencySpectrum in
/-- Let `b` list the positive descendant counts of the current reference blocks. When the
target is still a singleton and `b.length = r` with `r ≥ 1`, `firstJoinProb r b u` is the
probability under uniform pair joining that the target's first partner has `u` reference leaves.
Of the `(r + 1).choose 2` possible pairs, `b.count u` give an immediate hit; a pair of reference
blocks merges and the recursion continues. The recursion is defined for arbitrary lists and
returns zero when `r = 0`. -/
noncomputable def firstJoinProb : ℕ → List ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | k + 1, b, u =>
    ((b.count u : ℝ) + ∑ p ∈ blockPairs b.length,
      firstJoinProb k (mergeBlocks b p.1 p.2) u) / ((k + 2).choose 2 : ℝ)

private noncomputable def subsetWeight (n m : ℕ) : ℝ := mass n m / (n.choose m : ℝ)

private lemma subsetWeight_endpoint (a : ℕ) :
    ((a + 1).choose 2 : ℝ) * subsetWeight a a + (if a = 0 then 1 else 0) =
      ((a + 2).choose 2 : ℝ) * subsetWeight (a + 1) (a + 1) := by
  cases a with
  | zero => norm_num [subsetWeight, mass]
  | succ a =>
    simp only [subsetWeight, mass, Nat.succ_ne_zero, lt_irrefl, ↓reduceIte, Nat.choose_self,
      Nat.cast_choose_two, Nat.cast_succ]
    field_simp
    ring

private lemma outside_weight {a m : ℕ} (hm : m ≤ a) :
    ((a + 1 - m).choose 2 : ℝ) * subsetWeight a m * ((a + 1).choose m : ℝ) =
      (a + 1 : ℝ) * ((a : ℝ) - m) / 2 * mass a m := by
  have hc : 0 < (a.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have hh := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq a m)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : m ≤ a + 1)] at hh
  push_cast at hh
  rw [subsetWeight, Nat.cast_choose_two, Nat.cast_sub (by omega : m ≤ a + 1)]
  push_cast
  field_simp
  linear_combination (mass a m * ((a : ℝ) - m)) * -hh

private lemma inside_weight {a m : ℕ} (hm : m ≤ a) :
    ((m + 1).choose 2 : ℝ) * subsetWeight a m * ((a + 1).choose (m + 1) : ℝ) =
      (a + 1 : ℝ) * m / 2 * mass a m := by
  have hc : 0 < (a.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have hh := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq a m)
  push_cast at hh
  rw [subsetWeight, Nat.cast_choose_two]
  push_cast
  field_simp
  linear_combination -((m : ℝ) * mass a m) * hh

private lemma subsetWeight_step (a m : ℕ) (hm : m ≤ a + 1) :
    (if m = 1 then 1 else 0) + (((a + 1 - m).choose 2 : ℝ) * subsetWeight a m +
      (m.choose 2 : ℝ) * subsetWeight a (m - 1)) =
        ((a + 2).choose 2 : ℝ) * subsetWeight (a + 1) m := by
  rcases Nat.eq_or_lt_of_le hm with rfl | h
  · simpa [Nat.add_sub_cancel, add_comm] using subsetWeight_endpoint a
  cases m with
  | zero => simp [subsetWeight, mass]
  | succ m =>
    have hc : 0 < ((a + 1).choose (m + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hm
    apply mul_right_cancel₀ hc.ne'
    rw [add_mul, add_mul, outside_weight (by omega), Nat.add_sub_cancel, inside_weight (by omega),
      subsetWeight, mul_assoc, div_mul_cancel₀ _ hc.ne']
    cases m with
    | zero =>
      rcases Nat.eq_or_lt_of_le (show 1 ≤ a by omega) with rfl | ha
      · norm_num [mass]
      · simp [mass, ha, show 1 < a + 1 by omega, Nat.cast_choose_two]
        ring
    | succ m =>
      have hm' : m + 1 < a := by omega
      simp only [Nat.succ_ne_zero, mass, h, hm', ↓reduceIte, Nat.cast_choose_two, Nat.cast_succ]
      rcases Nat.eq_or_lt_of_le (show m + 2 ≤ a by omega) with rfl | ha
      · simp
        field_simp
        ring
      · simp [ha]
        field_simp
        ring

open SFSFuCovariance

private noncomputable def partnerStat (n u : ℕ) (b : Multiset ℕ) : ℝ :=
  (b.powerset.map fun s => subsetWeight n s.card * sizeInd u s.sum).sum

private lemma partnerStat_merge (a u : ℕ) (B t : Multiset ℕ) (ht : t.card = 2) :
    partnerStat a u (t.sum ::ₘ (B - t)) =
      ((B - t).powerset.map fun s => subsetWeight a s.card * sizeInd u s.sum).sum +
      ((B - t).powerset.map fun s =>
        subsetWeight a ((t + s).card - 1) * sizeInd u (t + s).sum).sum := by
  rw [partnerStat, Multiset.powerset_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun s _ => ?_
  simp [ht, show ∀ x : ℕ, 2 + x - 1 = x + 1 by omega]

private lemma partnerStat_step (a u : ℕ) (B : Multiset ℕ) (hb : B.card = a + 1) :
    (B.map (sizeInd u)).sum + ((B.powersetCard 2).map fun t =>
      partnerStat a u (t.sum ::ₘ (B - t))).sum =
        ((a + 2).choose 2 : ℝ) * partnerStat (a + 1) u B := by
  rw [Multiset.map_congr rfl (fun t ht => partnerStat_merge a u B t
    (Multiset.mem_powersetCard.mp ht).2), Multiset.sum_map_add,
    sum_powersetCard_sum_powerset_sub, sum_powersetCard_sum_powerset_add 2 B
      (fun s => subsetWeight a (s.card - 1) * sizeInd u s.sum), hb,
    ← sum_powerset_card_eq_one, partnerStat, ← Multiset.sum_map_mul_left,
    ← Multiset.sum_map_add, ← Multiset.sum_map_add]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun s hs => ?_)
  have hm : s.card ≤ a + 1 := hb ▸ Multiset.card_le_card (Multiset.mem_powerset.mp hs)
  have h := congrArg (· * sizeInd u s.sum) (subsetWeight_step a s.card hm)
  split_ifs at h ⊢ <;> linarith only [h]

open SiteFrequencySpectrum in
private lemma firstJoinProb_eq_stat (n : ℕ) (b : List ℕ) (hb : b.length = n) (u : ℕ) :
    firstJoinProb n b u = partnerStat n u b := by
  induction n generalizing b with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hb
    simp [firstJoinProb, partnerStat, subsetWeight, mass]
  | succ a ih =>
    rw [firstJoinProb]
    have hp : 0 < ((a + 2).choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    rw [div_eq_iff hp.ne']
    have hm (p) (h : p ∈ blockPairs b.length) :
        firstJoinProb a (SiteFrequencySpectrum.mergeBlocks b p.1 p.2) u =
        partnerStat a u (SiteFrequencySpectrum.mergeBlocks b p.1 p.2) :=
      ih _ (by rw [length_mergeBlocks h, hb, Nat.add_sub_cancel])
    rw [sum_congr rfl hm, sum_blockPairs_eq_powersetCard b (partnerStat a u),
      count_eq_sum_sizeInd, mul_comm]
    exact partnerStat_step a u b hb

private lemma partnerStat_singletons (n u : ℕ) :
    partnerStat n u (Multiset.replicate n 1) = mass n u := by
  rw [partnerStat, ← Multiset.bind_powerset_len, Multiset.map_bind, Multiset.sum_bind,
    Multiset.card_replicate]
  change (Multiset.map _ (range (n + 1)).val).sum = _
  rw [← sum_eq_multiset_sum]
  have ht (k : ℕ) (hk : k ∈ range (n + 1)) :
      (((Multiset.replicate n 1).powersetCard k).map fun s =>
        subsetWeight n s.card * sizeInd u s.sum).sum = (if k = u then mass n k else 0) := by
    have he (s) (hs : s ∈ (Multiset.replicate n 1).powersetCard k) :
        subsetWeight n s.card * sizeInd u s.sum = subsetWeight n k * sizeInd u k := by
      obtain ⟨hs, hc⟩ := Multiset.mem_powersetCard.mp hs
      obtain ⟨j, -, rfl⟩ := Multiset.le_replicate_iff.mp hs
      simpa using congrArg (fun m => subsetWeight n m * sizeInd u m) (by simpa using hc : j = k)
    rw [Multiset.map_congr rfl he, Multiset.map_const', Multiset.sum_replicate,
      Multiset.card_powersetCard, Multiset.card_replicate, nsmul_eq_mul]
    have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (mem_range_succ_iff.mp hk)
    split_ifs with h
    · subst u
      simp [sizeInd, subsetWeight, mul_div_cancel₀ _ hc.ne']
    · simp [sizeInd, h]
  rw [sum_congr rfl ht, sum_ite_eq']
  split_ifs with hu
  · rfl
  · have hnu : n < u := by simpa using hu
    simp [mass, hnu.asymm, hnu.ne']

/-- For every `n` and `u`, the recursion started with `n` singleton references equals
`mass n u`. For `n ≥ 1` this gives (2), including the endpoint and off-support zeros; for
`n = 0` both sides are zero by definition. -/
theorem firstJoinProb_singletons (n u : ℕ) :
    firstJoinProb n (List.replicate n 1) u = mass n u := by
  rw [firstJoinProb_eq_stat n _ (List.length_replicate ..)]
  exact partnerStat_singletons n u

private def splitHistory (k : ℕ) :
    RankedHistory (k + 2) ≃ LineagePair (k + 2) × RankedHistory (k + 1) :=
  (Fin.consEquiv (fun i : Fin (k + 1) => LineagePair (k + 2 - i))).symm.trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight fun i =>
      Equiv.cast (by simp)))

private def pairPositions {k : ℕ} (q : LineagePair k) : ℕ × ℕ :=
  ((q.val.map Fin.valEmbedding).min.getD 0, (q.val.map Fin.valEmbedding).max.getD 0)

private lemma pairPositions_mk {k : ℕ} (x y : Fin k) (h : x < y) :
    pairPositions ⟨{x, y}, card_pair h.ne⟩ = (x.val, y.val) := by
  have hxy : x.val ≤ y.val := h.le
  simp only [pairPositions, map_insert, map_singleton, Fin.valEmbedding_apply,
    Finset.min_insert, Finset.min_singleton, Finset.max_insert, Finset.max_singleton,
    min_eq_left (WithTop.coe_le_coe.mpr hxy), max_eq_right (WithBot.coe_le_coe.mpr hxy)]
  rfl

private lemma orderedPair {k : ℕ} (q : LineagePair k) :
    ∃ x y : Fin k, ∃ h : x < y, q = ⟨{x, y}, card_pair h.ne⟩ := by
  obtain ⟨x, y, h, he⟩ := card_eq_two.mp q.property
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨x, y, h, Subtype.ext he⟩
  · exact ⟨y, x, h, Subtype.ext (he.trans (pair_comm ..))⟩

open SiteFrequencySpectrum in
private lemma sum_pairPositions (k : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ q : LineagePair k, f (pairPositions q) = ∑ p ∈ blockPairs k, f p := by
  apply sum_nbij pairPositions
  · rintro q -
    obtain ⟨x, y, h, rfl⟩ := orderedPair q
    simp [pairPositions_mk x y h, blockPairs, x.isLt, y.isLt, show x.val < y.val from h]
  · rintro q _ r _ he
    obtain ⟨x, y, h, rfl⟩ := orderedPair q
    obtain ⟨z, w, h', rfl⟩ := orderedPair r
    rw [pairPositions_mk x y h, pairPositions_mk z w h'] at he
    obtain rfl := Fin.ext (congrArg Prod.fst he)
    obtain rfl := Fin.ext (congrArg Prod.snd he)
    rfl
  · rintro ⟨i, j⟩ hp
    obtain ⟨⟨hi, hj⟩, hij⟩ := (show (i < k ∧ j < k) ∧ i < j by simpa [blockPairs] using hp)
    exact ⟨_, mem_univ _, pairPositions_mk (⟨i, hi⟩ : Fin k) ⟨j, hj⟩ hij⟩
  · intros; rfl

private def mergeSizes (b : List ℕ) (i j : ℕ) : List ℕ :=
  (b.set i (b.getD i 0 + b.getD j 0)).eraseIdx j

private lemma mergeSizes_perm (b : List ℕ) {i j : ℕ} (hij : i < j) (hj : j < b.length) :
    (mergeSizes b i j).Perm (SiteFrequencySpectrum.mergeBlocks b i j) := by
  let s := b.getD i 0 + b.getD j 0
  have h : i < (b.eraseIdx j).length := by rw [List.length_eraseIdx_of_lt hj]; omega
  have he : (b.set i s).eraseIdx j = (b.eraseIdx j).set i s := by
    exact List.eraseIdx_set_gt hij
  rw [mergeSizes, show b.getD i 0 + b.getD j 0 = s from rfl, he]
  exact (List.set_perm_cons_eraseIdx h s).trans (List.perm_append_singleton s _).symm

private def firstPartner : (n : ℕ) → List ℕ → RankedHistory (n + 1) → ℕ
  | 0, _, _ => 0
  | k + 1, b, h =>
    let (q, rest) := splitHistory k h
    let (i, j) := pairPositions q
    if i = 0 then b.getD (j - 1) 0
    else firstPartner k (mergeSizes b (i - 1) (j - 1)) rest

/-- The number of closest reference leaves in a ranked history, with leaf zero the target.
Until that leaf first participates, it stays at index zero. For a reference-reference
merger the new lineage keeps the lower index, exactly as in `Coalescent.mergeBlocks`;
we need only add the two descendant counts. The empty panel returns zero. -/
@[no_expose] def closestCount (n : ℕ) (h : RankedHistory (n + 1)) : ℕ :=
  firstPartner n (List.replicate n 1) h

open MeasureTheory in
private lemma integral_splitHistory (k : ℕ)
    (f : LineagePair (k + 2) × RankedHistory (k + 1) → ℝ) :
    (∫ h, f (splitHistory k h) ∂randomJoining (k + 2)) =
      (∑ q, ∫ g, f (q, g) ∂randomJoining (k + 1)) / ((k + 2).choose 2 : ℝ) := by
  simp_rw [integral_randomJoining]
  rw [(splitHistory k).sum_comp f, Fintype.sum_prod_type, ← sum_div, div_div,
    prod_Icc_succ_top (by omega : 2 ≤ k + 1 + 1)]

open SiteFrequencySpectrum in
private lemma sum_target_or_references (k : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ q : LineagePair (k + 1), f (pairPositions q) =
      (∑ j ∈ range k, f (0, j + 1)) + ∑ p ∈ blockPairs k, f (p.1 + 1, p.2 + 1) := by
  rw [sum_pairPositions]
  simp only [blockPairs, sum_filter, sum_product]
  rw [sum_range_succ']
  simp only [sum_range_succ' _ k, Nat.succ_pos, ↓reduceIte, Nat.lt_irrefl,
    add_zero, Nat.add_lt_add_iff_right, Nat.not_lt_zero]
  rw [add_comm]

private lemma sum_sizeInd_getD (u : ℕ) (b : List ℕ) :
    ∑ j ∈ range b.length, sizeInd u (b.getD j 0) = (b.count u : ℝ) := by
  rw [count_eq_sum_sizeInd]
  induction b with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← ih]
    simp [add_comm]

open MathlibExt.Biology.PopulationGenetics MeasureTheory SiteFrequencySpectrum in
private lemma integral_firstPartner (n : ℕ) (b : List ℕ) (hb : b.length = n) (hn : 1 ≤ n)
    (u : ℕ) : (∫ h, sizeInd u (firstPartner n b h) ∂Coalescent.randomJoining (n + 1)) =
      firstJoinProb n b u := by
  induction n generalizing b with
  | zero => omega
  | succ k ih =>
    let f (p : ℕ × ℕ) (g : RankedHistory (k + 1)) := sizeInd u <|
      if p.1 = 0 then b.getD (p.2 - 1) 0 else firstPartner k (mergeSizes b (p.1 - 1) (p.2 - 1)) g
    change (∫ h, (fun x : LineagePair (k + 2) × RankedHistory (k + 1) =>
      f (pairPositions x.1) x.2) (splitHistory k h) ∂Coalescent.randomJoining (k + 2)) = _
    rw [integral_splitHistory k (fun x => f (pairPositions x.1) x.2), firstJoinProb]
    change (∑ q : LineagePair (k + 2), (fun p => ∫ g, f p g ∂Coalescent.randomJoining (k + 1))
      (pairPositions q)) / _ = _
    rw [sum_target_or_references (k + 1) (fun p => ∫ g, f p g ∂Coalescent.randomJoining (k + 1))]
    congr 2
    · simpa [f, ← hb] using sum_sizeInd_getD u b
    · rw [← congrArg blockPairs hb]
      apply sum_congr rfl
      intro p hp
      obtain ⟨⟨_, hj⟩, hij⟩ := (show (p.1 < b.length ∧ p.2 < b.length) ∧ p.1 < p.2 by
        simpa [blockPairs] using hp)
      have perm := mergeSizes_perm b hij hj
      have len : (SiteFrequencySpectrum.mergeBlocks b p.1 p.2).length = k := by
        rw [length_mergeBlocks hp, hb, Nat.add_sub_cancel]
      simp only [f, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih _ (perm.length_eq.trans len) (by omega),
        firstJoinProb_eq_stat k _ (perm.length_eq.trans len), firstJoinProb_eq_stat k _ len,
        Multiset.coe_eq_coe.mpr perm]

open MeasureTheory in
/-- **Law of the number of most closely related references** (Si et al., (2)). For `n ≥ 1`
reference leaves and target leaf zero, the probability under random joining that the target's
first partner has exactly `u` reference descendants is `mass n u`, for every natural `u`. -/
theorem randomJoining_closestCount {n : ℕ} (hn : 1 ≤ n) (u : ℕ) :
    (randomJoining (n + 1)).real {h | closestCount n h = u} = mass n u := by
  rw [← integral_indicator_one (.of_discrete)]
  simpa [Set.indicator_apply, sizeInd, closestCount] using
    (integral_firstPartner n (List.replicate n 1) List.length_replicate hn u).trans
      (firstJoinProb_singletons n u)

open MeasureTheory in
/-- With `n ≥ 1` reference leaves and leaf zero as target, the expected number of closest
references under random joining is `2n/(n+1)` (Si et al., (3)). -/
theorem integral_closestCount {n : ℕ} (hn : 1 ≤ n) :
    (∫ h, (closestCount n h : ℝ) ∂randomJoining (n + 1)) = 2 * n / (n + 1 : ℝ) := by
  classical
  let s := (univ.image (closestCount n)) ∪ Icc 1 n
  have hex (h : RankedHistory (n + 1)) : (closestCount n h : ℝ) =
      ∑ u ∈ s, (u : ℝ) * sizeInd u (closestCount n h) := by
    simp [sizeInd, mul_ite, s]
  have hi (u : ℕ) : (∫ h, sizeInd u (closestCount n h) ∂randomJoining (n + 1)) = mass n u := by
    simpa [closestCount] using
      (integral_firstPartner n (List.replicate n 1) List.length_replicate hn u).trans
        (firstJoinProb_singletons n u)
  simp_rw [hex]
  rw [integral_finsetSum s (fun _ _ => .of_finite)]
  simp_rw [integral_const_mul, hi]
  rw [← sum_mul_mass hn]
  refine (sum_subset (s₁ := Icc 1 n) (s₂ := s) subset_union_right ?_).symm
  intro u _ hu
  simp only [mem_Icc, not_and] at hu
  rcases Nat.eq_zero_or_pos u with rfl | h
  · simp
  · have hnu : n < u := lt_of_not_ge (hu h)
    simp [mass, h.ne', hnu.asymm, hnu.ne']

open MeasureTheory in
/-- As the reference panel grows, the expected size of the first partner clade tends to two. -/
theorem tendsto_integral_closestCount :
    Tendsto (fun n : ℕ => ∫ h, (closestCount n h : ℝ) ∂randomJoining (n + 1)) atTop (𝓝 2) := by
  apply tendsto_firstMoment.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [sum_mul_mass hn, integral_closestCount hn]

end Domains.Biology.PopulationGenetics.Coalescent.ClosestReferenceHaplotypes
