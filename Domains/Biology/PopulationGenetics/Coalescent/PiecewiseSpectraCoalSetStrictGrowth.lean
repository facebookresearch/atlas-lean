/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
import MathlibExt.Analysis.SpecialFunctions.ExpSumZeros

/-!
# Strict growth of the coalescence image with the epoch count

For `n ≥ 2` and `1 ≤ k < ⌈n/2⌉`, the `k`-epoch coalescence image is a proper
subset of the `(k+1)`-epoch image. The inclusion embeds a `k`-epoch history by
splitting its last epoch in two halves of equal size at factor one half.
Strictness exhibits a `(k+1)`-epoch history with strictly increasing sizes and
calendar starts whose vector no `k`-epoch history attains: the difference of
the two exponential sums for `C(m,2) c_m` would have at most `2k` terms yet
vanish at the `n - 1 ≥ 2k` pair counts, forcing a unit size jump to be zero.

Source: Z. Rosen, A. Bhaskar, S. Roch and Y. S. Song, *Geometry of the sample frequency
spectrum and the perils of demographic inference*, Genetics 210 (2018), 665–682,
doi:10.1534/genetics.118.300733, Propositions 1–6, Theorem 8 and Appendix, Lemma 9.
-/

@[expose] public noncomputable section

namespace Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra

open MathlibExt.Biology.PopulationGenetics.Coalescent.VariableSFS
open MeasureTheory SFSClassLength

/-- The coalescent-time breakpoint of piece `j`: the cumulative rate at its start. -/
private def rate {K : ℕ} (h : PiecewiseHistory K) (j : ℕ) : ℝ :=
  cumRate h.sizeFn (h.start j)

/-- The coefficient of the rate `u` in the exponential-sum form of `C(m,2) c_m`:
the initial size at rate zero plus the size jumps at pieces starting at `u`. -/
private def coef {K : ℕ} (h : PiecewiseHistory K) (u : ℝ) : ℝ :=
  (if u = 0 then h.size 0 else 0) +
    ∑ j ∈ Finset.Ico 1 K, if rate h j = u then h.size j - h.size (j - 1) else 0

/-- Summing `coef` against `exp(-a u)` over any rate set containing zero and all
breakpoints recovers the closed form of `C(m,2) c_m`. -/
private lemma sum_coef_mul_exp {K : ℕ} (h : PiecewiseHistory K) {S : Finset ℝ}
    (h0 : (0 : ℝ) ∈ S) (hS : ∀ j ∈ Finset.Ico 1 K, rate h j ∈ S) (a : ℝ) :
    ∑ u ∈ S, coef h u * Real.exp (-(a * u)) =
      h.size 0 + ∑ j ∈ Finset.Ico 1 K, (h.size j - h.size (j - 1)) *
        Real.exp (-a * rate h j) := by
  simp only [coef, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_mul]
  rw [Finset.sum_ite_eq' S 0, ite_eq_left h0, Finset.sum_comm]
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_ite_eq S (rate h j), ite_eq_left (hS j hj), neg_mul]

/-- The pair counts `C(m,2)` for `2 ≤ m ≤ n` are `n - 1` distinct reals. -/
private lemma card_image_choose_two (n : ℕ) :
    ((Finset.Icc 2 n).image fun m => ((m.choose 2 : ℕ) : ℝ)).card = n - 1 := by
  rw [Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro x hx y hy hxy
    simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy
    simp only [Nat.cast_choose_two] at hxy
    have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx.1
    have hy' : (2 : ℝ) ≤ y := by exact_mod_cast hy.1
    have h2 : ((x : ℝ) - y) * (x + y - 1) = 0 := by linear_combination 2 * hxy
    rcases mul_eq_zero.1 h2 with h | h
    · exact_mod_cast sub_eq_zero.1 h
    · linarith

/-- A `(k+1)`-piece witness history with sizes `j + 1` and starts `j`, so every
size jump equals one. -/
private def witHist (k : ℕ) : PiecewiseHistory (k + 1) where
  size j := (j : ℝ) + 1
  start j := (j : ℝ)
  size_pos j _ := add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) one_pos
  start_zero := by simp
  start_lt j _ := by exact_mod_cast Nat.lt_succ_self j

/-- Every size jump of the witness history equals one. -/
private lemma wit_size_sub (k j : ℕ) (hj : 1 ≤ j) :
    (witHist k).size j - (witHist k).size (j - 1) = 1 := by
  have hs1 : (witHist k).size j = (j : ℝ) + 1 := rfl
  have hs2 : (witHist k).size (j - 1) = ((j - 1 : ℕ) : ℝ) + 1 := rfl
  rw [hs1, hs2, Nat.cast_sub hj, Nat.cast_one]
  ring

/-- The witness breakpoints are strictly increasing, since its starts are. -/
private lemma wit_rate_lt (k a b : ℕ) (hab : a < b) :
    rate (witHist k) a < rate (witHist k) b := by
  have hsa : (witHist k).start a = (a : ℝ) := rfl
  have hsb : (witHist k).start b = (b : ℝ) := rfl
  have hlt : (witHist k).start a < (witHist k).start b := by
    rw [hsa, hsb]
    exact_mod_cast hab
  have ha0 : (witHist k).start a ∈ Set.Ici (0 : ℝ) :=
    Set.mem_Ici.mpr (by rw [hsa]; positivity)
  have hb0 : (witHist k).start b ∈ Set.Ici (0 : ℝ) :=
    Set.mem_Ici.mpr (by rw [hsb]; positivity)
  exact (witHist k).cumRate_strictMonoOn (by omega) ha0 hb0 hlt

/-- The witness breakpoints are pairwise distinct. -/
private lemma wit_rate_injOn (k : ℕ) :
    Set.InjOn (rate (witHist k)) ↑(Finset.Ico 1 (k + 1)) := by
  intro a _ b _ hab
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exfalso
    have h := wit_rate_lt k a b hlt
    rw [hab] at h
    exact lt_irrefl _ h
  · exact heq
  · exfalso
    have h := wit_rate_lt k b a hgt
    rw [← hab] at h
    exact lt_irrefl _ h

/-- Every positive witness breakpoint is a positive rate. -/
private lemma wit_rate_pos (k j : ℕ) (hj : 1 ≤ j) : 0 < rate (witHist k) j := by
  have hs0 : (witHist k).start 0 = (0 : ℝ) := Nat.cast_zero
  have h0 : rate (witHist k) 0 = 0 := by
    unfold rate
    rw [hs0]
    simp [cumRate]
  have hlt := wit_rate_lt k 0 j (by omega : 0 < j)
  rw [h0] at hlt
  exact hlt

/-- The factors of the embedded history: the old factors below the last epoch,
one half at the split epoch, zero above. -/
private def embedX (l : ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun j => if j + 1 < l + 1 then x j else if j < l + 1 then 1 / 2 else 0

/-- The sizes of the embedded history: the old sizes below the new top epoch,
the old last size at the top. -/
private def embedY (l : ℕ) (y : ℕ → ℝ) : ℕ → ℝ :=
  fun j => if j < l + 1 then y j else y l

private lemma embedX_of_lt {l : ℕ} (x : ℕ → ℝ) {j : ℕ} (hj : j + 1 < l + 1) :
    embedX l x j = x j :=
  ite_eq_left hj

private lemma embedX_mid {l : ℕ} (x : ℕ → ℝ) {j : ℕ} (hj : ¬ j + 1 < l + 1)
    (hj2 : j < l + 1) : embedX l x j = 1 / 2 := by
  unfold embedX
  rw [ite_eq_right hj, ite_eq_left hj2]

private lemma embedX_top {l : ℕ} (x : ℕ → ℝ) {j : ℕ} (hj : ¬ j + 1 < l + 1)
    (hj2 : ¬ j < l + 1) : embedX l x j = 0 := by
  unfold embedX
  rw [ite_eq_right hj, ite_eq_right hj2]

private lemma embedY_of_lt {l : ℕ} (y : ℕ → ℝ) {j : ℕ} (hj : j < l + 1) :
    embedY l y j = y j :=
  ite_eq_left hj

private lemma embedY_top {l : ℕ} (y : ℕ → ℝ) {j : ℕ} (hj : ¬ j < l + 1) :
    embedY l y j = y l := by
  unfold embedY
  rw [ite_eq_right hj]

/-- A `k`-epoch factor-size pair embeds into a `(k+1)`-epoch pair with the same
epoch sums: split the last epoch at factor one half with equal sizes. -/
private lemma subset_witness {l : ℕ} (x y : ℕ → ℝ)
    (hx : ∀ j, j + 1 < l + 1 → x j ∈ Set.Ioo 0 1) (hlast : x l = 0)
    (hy : ∀ j < l + 1, 0 < y j) :
    ∃ x' y' : ℕ → ℝ, (∀ j, j + 1 < l + 1 + 1 → x' j ∈ Set.Ioo 0 1) ∧
      x' (l + 1) = 0 ∧ (∀ j < l + 1 + 1, 0 < y' j) ∧
      ∀ a : ℕ, a ≠ 0 → epochSum (l + 1) a x y = epochSum (l + 1 + 1) a x' y' := by
  refine ⟨embedX l x, embedY l y, ?_, ?_, ?_, ?_⟩
  · intro j hj2
    by_cases hj1 : j + 1 < l + 1
    · rw [embedX_of_lt x hj1]
      exact hx j hj1
    · rw [embedX_mid x hj1 (by omega)]
      constructor <;> norm_num
  · exact embedX_top x (by omega) (by omega)
  · intro j _
    by_cases hj1 : j < l + 1
    · rw [embedY_of_lt y hj1]
      exact hy j hj1
    · rw [embedY_top y hj1]
      exact hy l (by omega)
  · intro a ha0
    have h0a : ((0 : ℝ) ^ a) = 0 := zero_pow ha0
    have hterm : ∀ j ∈ Finset.range l,
        embedY l y j / a * (∏ r ∈ Finset.range j, embedX l x r ^ a) * (1 - embedX l x j ^ a) =
          y j / a * (∏ r ∈ Finset.range j, x r ^ a) * (1 - x j ^ a) := by
      intro j hj
      have hjl : j < l := Finset.mem_range.1 hj
      have hprod : (∏ r ∈ Finset.range j, embedX l x r ^ a) =
          ∏ r ∈ Finset.range j, x r ^ a := by
        refine Finset.prod_congr rfl fun r hr => ?_
        rw [embedX_of_lt x (by have hr' := Finset.mem_range.1 hr; omega)]
      rw [hprod, embedY_of_lt y (by omega), embedX_of_lt x (by omega)]
    have hPl : (∏ r ∈ Finset.range l, embedX l x r ^ a) =
        ∏ r ∈ Finset.range l, x r ^ a := by
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [embedX_of_lt x (by have hr' := Finset.mem_range.1 hr; omega)]
    have hPl1 : (∏ r ∈ Finset.range (l + 1), embedX l x r ^ a) =
        (∏ r ∈ Finset.range l, x r ^ a) * (1 / 2) ^ a := by
      rw [Finset.prod_range_succ, hPl, embedX_mid x (by omega) (by omega)]
    have hlast_eq : (embedY l y l / a * (∏ r ∈ Finset.range l, embedX l x r ^ a) *
          (1 - embedX l x l ^ a) + embedY l y (l + 1) / a *
          (∏ r ∈ Finset.range (l + 1), embedX l x r ^ a) * (1 - embedX l x (l + 1) ^ a)) =
          y l / a * (∏ r ∈ Finset.range l, x r ^ a) * (1 - x l ^ a) := by
      rw [embedY_of_lt y (by omega : l < l + 1), embedY_top y (by omega : ¬ l + 1 < l + 1),
        hPl, embedX_mid x (by omega : ¬ l + 1 < l + 1) (by omega : l < l + 1), hPl1,
        embedX_top x (by omega : ¬ l + 1 + 1 < l + 1) (by omega : ¬ l + 1 < l + 1),
        hlast, h0a]
      ring
    have hS := Finset.sum_congr rfl hterm
    rw [epochSum, epochSum, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, hS, add_assoc, hlast_eq]

/-- For `n ≥ 2` and `1 ≤ k < ⌈n/2⌉`, the `k`-epoch coalescence image is a proper subset
of the `(k+1)`-epoch image (Proposition 6). -/
public theorem coalSet_strict_growth {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (hlt : k < (n + 1) / 2) : coalSet n k ⊂ coalSet n (k + 1) := by
  have _ := hn
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    intro c hc
    obtain ⟨x, y, hx, hlast, hy, hceq⟩ := (mem_coalSet_iff_epochSum hk c).mp hc
    have hlast' : x l = 0 := by
      have hsub : l + 1 - 1 = l := Nat.add_sub_cancel l 1
      rwa [hsub] at hlast
    obtain ⟨x', y', hx', hlast'', hy', heq⟩ := subset_witness x y hx hlast' hy
    refine (mem_coalSet_iff_epochSum (by omega : 0 < l + 1 + 1) c).mpr
      ⟨x', y', hx', ?_, hy', ?_⟩
    · have hsub : l + 1 + 1 - 1 = l + 1 := by omega
      rwa [hsub]
    · intro i
      rw [hceq i]
      exact heq _ ((Nat.choose_pos (by omega : 2 ≤ i.val + 2)).ne')
  · have hmem : coalVector n (witHist k).sizeFn ∈ coalSet n (k + 1) := ⟨witHist k, rfl⟩
    have hnmem : coalVector n (witHist k).sizeFn ∉ coalSet n k := by
      rintro ⟨h, heq⟩
      have hceq : ∀ m ∈ Finset.Icc 2 n,
          firstCoalMean h.sizeFn m = firstCoalMean (witHist k).sizeFn m := by
        intro m hm
        obtain ⟨hm2, hmn⟩ := Finset.mem_Icc.1 hm
        have hi : m - 2 < n - 1 := by omega
        have e := congrFun heq (⟨m - 2, hi⟩ : Fin (n - 1))
        simp only [coalVector] at e
        rwa [Nat.sub_add_cancel hm2] at e
      set S : Finset ℝ := insert 0 ((Finset.Ico 1 (k + 1)).image (rate (witHist k)) ∪
        (Finset.Ico 1 k).image (rate h)) with hSdef
      have h0 : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
      have hSw : ∀ j ∈ Finset.Ico 1 (k + 1), rate (witHist k) j ∈ S := fun j hj =>
        Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj))
      have hSh : ∀ j ∈ Finset.Ico 1 k, rate h j ∈ S := fun j hj =>
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
      have h2k : 2 * k ≤ n - 1 := by omega
      have hcard : S.card ≤
          ((Finset.Icc 2 n).image fun m => ((m.choose 2 : ℕ) : ℝ)).card := by
        have hS : S.card ≤ 2 * k := by
          rw [hSdef]
          have e3 := Finset.card_image_le (s := Finset.Ico 1 (k + 1)) (f := rate (witHist k))
          have e4 := Finset.card_image_le (s := Finset.Ico 1 k) (f := rate h)
          rw [Nat.card_Ico] at e3 e4
          have hU := Finset.card_union_le
            ((Finset.Ico 1 (k + 1)).image (rate (witHist k)))
            ((Finset.Ico 1 k).image (rate h))
          have hI := Finset.card_insert_le (0 : ℝ)
            ((Finset.Ico 1 (k + 1)).image (rate (witHist k)) ∪
              (Finset.Ico 1 k).image (rate h))
          omega
        rw [card_image_choose_two]
        exact hS.trans h2k
      have hcoef : ∀ u ∈ S, coef h u - coef (witHist k) u = 0 := by
        refine Real.eq_zero_of_sum_mul_exp_eq_zero
          (P := (Finset.Icc 2 n).image fun m => ((m.choose 2 : ℕ) : ℝ)) hcard _ fun a ha => ?_
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ha
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [sum_coef_mul_exp h h0 hSh, sum_coef_mul_exp (witHist k) h0 hSw]
        simp only [rate]
        rw [← h.choose_two_mul_firstCoalMean hk (Finset.mem_Icc.1 hm).1,
          ← (witHist k).choose_two_mul_firstCoalMean (by omega) (Finset.mem_Icc.1 hm).1,
          hceq m hm, sub_self]
      have hcardW : ((Finset.Ico 1 (k + 1)).image (rate (witHist k))).card = k := by
        rw [Finset.card_image_of_injOn (wit_rate_injOn k), Nat.card_Ico]
        omega
      have hcardH : ((Finset.Ico 1 k).image (rate h)).card ≤ k - 1 :=
        Finset.card_image_le.trans (by rw [Nat.card_Ico])
      have hsub : ¬ (Finset.Ico 1 (k + 1)).image (rate (witHist k)) ⊆
          (Finset.Ico 1 k).image (rate h) := by
        intro hss
        have hle := Finset.card_le_card hss
        omega
      obtain ⟨w, hwmem, hwnmem⟩ := Finset.not_subset.1 hsub
      obtain ⟨jw, hjwmem, rfl⟩ := Finset.mem_image.1 hwmem
      have hjw1 : 1 ≤ jw := (Finset.mem_Ico.1 hjwmem).1
      have hUne0 : rate (witHist k) jw ≠ 0 := ne_of_gt (wit_rate_pos k jw hjw1)
      have h0eq := hcoef _ (hSw jw hjwmem)
      have hch : coef h (rate (witHist k) jw) = 0 := by
        simp only [coef, ite_eq_right hUne0, zero_add]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : rate h j ≠ rate (witHist k) jw := by
          intro hcon
          have hmem := Finset.mem_image_of_mem (rate h) hj
          rw [hcon] at hmem
          exact hwnmem hmem
        rw [ite_eq_right hne]
      have hcw : coef (witHist k) (rate (witHist k) jw) = 1 := by
        simp only [coef, ite_eq_right hUne0, zero_add]
        rw [Finset.sum_eq_single jw]
        · rw [ite_eq_left rfl]
          exact wit_size_sub k jw hjw1
        · intro j hj hne
          have hne' : rate (witHist k) j ≠ rate (witHist k) jw := fun hcon =>
            hne ((wit_rate_injOn k) (Finset.mem_coe.mpr hj) (Finset.mem_coe.mpr hjwmem) hcon)
          rw [ite_eq_right hne']
        · intro hcon
          exact absurd hjwmem hcon
      rw [hch, hcw] at h0eq
      norm_num at h0eq
    intro hEq
    apply hnmem
    rw [hEq]
    exact hmem

end Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
