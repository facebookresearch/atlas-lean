/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PositiveEmpiricalProcess.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Order.Compact
import MathlibExt.Probability.PositiveEmpiricalProcess.TupleCounts

/-!
# Minimum fragments of multisets

The multiset form of the minimum-fragment argument of Park and Pham. A family $\mathcal{F}$ of
multisets, each $U$ carrying nonnegative weights $w_U$, admits a cheap cover once multisets of
size $K N$ that are far from every member of $\mathcal{F}$ carry at least half of the
multinomial mass.
-/

open Finset
open scoped NNReal Nat

namespace MathlibExt.PositiveEmpiricalProcess

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

namespace MultisetCover

/-! ### Capped overlaps -/

-- The overlap of `A` with `u`, each point weighted by `v` capped at `a`.
private noncomputable def cap (u : Ω → ℕ) (v : Ω → ℝ) (a : ℝ) (A : Ω → ℕ) : ℝ :=
  ∑ x, min (A x : ℝ) (u x) * min (v x) a

-- The part of `u` whose weight exceeds `a`.
private noncomputable def heavy (u : Ω → ℕ) (v : Ω → ℝ) (a : ℝ) (x : Ω) : ℕ :=
  if a < v x then u x else 0

private lemma min_add_le_min_add (a t u : ℝ) (ht : 0 ≤ t) : min (a + t) u ≤ min a u + t := by
  rcases le_total a u with h | h
  · rw [min_eq_left h]
    exact min_le_left _ _
  · rw [min_eq_right h]
    linarith [min_le_right (a + t) u]

omit [DecidableEq Ω] in
private lemma cap_add_le (u : Ω → ℕ) {v : Ω → ℝ} (hv : ∀ x, 0 ≤ v x) {b : ℝ} (hb : 0 ≤ b)
    (A T : Ω → ℕ) : cap u v b (A + T) ≤ cap u v b A + ((∑ x, T x : ℕ) : ℝ) * b := by
  unfold cap
  rw [Nat.cast_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  have hm0 : 0 ≤ min (v x) b := le_min (hv x) hb
  have hmb : min (v x) b ≤ b := min_le_right _ _
  have h1 := min_add_le_min_add (A x : ℝ) (T x) (u x) (Nat.cast_nonneg _)
  rw [Pi.add_apply, Nat.cast_add]
  calc min ((A x : ℝ) + T x) (u x) * min (v x) b
      ≤ (min (A x : ℝ) (u x) + T x) * min (v x) b := mul_le_mul_of_nonneg_right h1 hm0
    _ ≤ min (A x : ℝ) (u x) * min (v x) b + T x * b := by
      rw [add_mul]
      gcongr

omit [DecidableEq Ω] in
private lemma cap_add_eq (u : Ω → ℕ) (v : Ω → ℝ) (a : ℝ) (W T : Ω → ℕ)
    (hT : ∀ x, 0 < T x → a < v x ∧ u x = W x + T x) :
    cap u v a (W + T) = cap u v a W + ((∑ x, T x : ℕ) : ℝ) * a := by
  unfold cap
  rw [Nat.cast_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Pi.add_apply, Nat.cast_add]
  rcases Nat.eq_zero_or_pos (T x) with h | h
  · simp [h]
  · obtain ⟨hav, hu⟩ := hT x h
    have hu' : (u x : ℝ) = W x + T x := by exact_mod_cast hu
    have hT0 : (0 : ℝ) ≤ T x := Nat.cast_nonneg _
    rw [hu', min_self, min_eq_left (show (W x : ℝ) ≤ W x + T x by linarith),
      min_eq_right hav.le]
    ring

omit [DecidableEq Ω] in
private lemma cap_step (u : Ω → ℕ) (v : Ω → ℝ) (A : Ω → ℕ) {a b : ℝ} (hab : a ≤ b)
    (hb : ∀ x, a < v x → b ≤ v x) :
    cap u v b A =
      cap u v a A + (b - a) * ∑ x, if a < v x then min (A x : ℝ) (u x) else 0 := by
  unfold cap
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases h : a < v x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), min_eq_right (hb x h), min_eq_right h.le]
    ring
  · have h' : v x ≤ a := le_of_not_gt h
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), min_eq_left h',
      min_eq_left (h'.trans hab)]
    ring

-- At the greatest feasible cutoff, raising the cutoff to the next weight breaks feasibility.
-- Up to that weight the change is linear, with slope given by the two heavy sizes.
omit [DecidableEq Ω] in
private lemma improve_cutoff (u : Ω → ℕ) (v : Ω → ℝ) (W : Ω → ℕ) (hv : ∀ x, 0 ≤ v x)
    (hbad : 2 * ∑ x, (min (W x) (u x) : ℝ) * v x < ∑ x, (u x : ℝ) * v x)
    {a₀ : ℝ} (h₀ : cap u v a₀ u ≤ 2 * cap u v a₀ W) :
    ∃ a ≥ a₀, cap u v a u ≤ 2 * cap u v a W ∧
      ∑ x, heavy u v a x ≤ 2 * ∑ x, (heavy u v a x - W x) ∧ heavy u v a - W ≠ 0 := by
  let M := ∑ x, v x
  have hM x : v x ≤ M := single_le_sum (fun y _ ↦ hv y) (mem_univ x)
  have hn a (ha : M ≤ a) : ¬ cap u v a u ≤ 2 * cap u v a W := by
    simpa only [cap, min_self, min_eq_left ((hM _).trans ha)] using not_le_of_gt hbad
  have haM : a₀ < M := lt_of_not_ge fun ha ↦ hn a₀ ha h₀
  let K := {a | cap u v a u ≤ 2 * cap u v a W} ∩ Set.Icc a₀ M
  have hcont (A : Ω → ℕ) : Continuous fun a ↦ cap u v a A := by
    unfold cap
    exact continuous_finsetSum _ fun x _ ↦
      continuous_const.mul (continuous_const.min continuous_id)
  have hK : IsCompact K :=
    isCompact_Icc.inter_left (isClosed_le (hcont u) (continuous_const.mul (hcont W)))
  obtain ⟨a, ha, hamax⟩ := hK.exists_isGreatest ⟨a₀, h₀, le_rfl, haM.le⟩
  have haM' : a < M := lt_of_not_ge fun hh ↦ hn a hh ha.1
  let B := insert M ((univ.filter fun x ↦ a < v x).image v)
  have hB : B.Nonempty := ⟨M, mem_insert_self _ _⟩
  let b := B.min' hB
  have hb : a < b := by
    have hm : b ∈ B := min'_mem B hB
    rcases mem_insert.mp hm with h | h
    · rw [h]
      exact haM'
    · obtain ⟨x, hx, hxb⟩ := mem_image.mp h
      rw [← hxb]
      exact (mem_filter.mp hx).2
  have hbM : b ≤ M := min'_le B _ (mem_insert_self _ _)
  have hbw x (hx : a < v x) : b ≤ v x :=
    min'_le B _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hx⟩)))
  have hb' : ¬ cap u v b u ≤ 2 * cap u v b W :=
    fun h ↦ (not_le_of_gt hb) (hamax ⟨h, ha.2.1.trans hb.le, hbM⟩)
  rw [cap_step u v u hb.le hbw, cap_step u v W hb.le hbw] at hb'
  set H := heavy u v a with hHdef
  have hH : (∑ x, if a < v x then min (u x : ℝ) (u x) else 0) = ((∑ x, H x : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases h : a < v x <;> simp [H, heavy, h]
  have hO : (∑ x, if a < v x then min (W x : ℝ) (u x) else 0) =
      ((∑ x, min (W x) (H x) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases h : a < v x <;> simp [H, heavy, h]
  rw [hH, hO] at hb'
  have hcard : 2 * ∑ x, min (W x) (H x) < ∑ x, H x := by
    by_contra! h
    have h' : ((∑ x, H x : ℕ) : ℝ) ≤ 2 * ((∑ x, min (W x) (H x) : ℕ) : ℝ) := by
      exact_mod_cast h
    have hmul := mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hb.le)
    have hcapA : cap u v a u ≤ 2 * cap u v a W := ha.1
    exact hb' (by linarith only [hcapA, hmul])
  have hparts : ∑ x, H x = ∑ x, min (W x) (H x) + ∑ x, (H x - W x) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by omega
  refine ⟨a, ha.2.1, ha.1, ?_, fun h0 ↦ ?_⟩
  · change ∑ x, H x ≤ 2 * ∑ x, (H x - W x)
    omega
  have hz : ∑ x, (H x - W x) = 0 :=
    sum_eq_zero fun x _ ↦ by simpa using congrFun h0 x
  omega

/-! ### Minimum fragments -/

variable (F : Finset (Ω → ℕ)) (w : (Ω → ℕ) → Ω → ℝ)

-- `T` completes `W` towards `S`: it is the part of a feasible heavy set outside `W`.
private def completion (W S T : Ω → ℕ) : Prop :=
  T ≤ S - W ∧ ∃ U ∈ F, ∃ a ≥ (0 : ℝ), heavy U (w U) a - W = T ∧
    cap U (w U) a U ≤ 2 * cap U (w U) a W

-- The completions of `W` of minimum size towards some member of `F`.
private noncomputable def fragments (W : Ω → ℕ) : Finset (Ω → ℕ) := by
  classical
  exact (F.biUnion fun S ↦ Fintype.piFinset fun x ↦ range (S x + 1)).filter fun T ↦
    ∃ S ∈ F, completion F w W S T ∧ ∀ T', completion F w W S T' → ∑ x, T x ≤ ∑ x, T' x

private lemma fragments_cover (hw : ∀ U x, 0 ≤ w U x) (W : Ω → ℕ) {S : Ω → ℕ} (hS : S ∈ F) :
    ∃ T ∈ fragments F w W, T ≤ S := by
  classical
  have hle : heavy S (w S) 0 ≤ S := fun x ↦ by
    unfold heavy
    split_ifs <;> simp
  have h₀ : completion F w W S (heavy S (w S) 0 - W) := by
    refine ⟨tsub_le_tsub_right hle W, S, hS, 0, le_rfl, rfl, ?_⟩
    simp [cap, min_eq_right (hw S _)]
  let cand := (Fintype.piFinset fun x ↦ range (S x + 1)).filter (completion F w W S)
  have hmem T (hT : completion F w W S T) : T ∈ cand := by
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun x ↦ mem_range.mpr ?_, hT⟩
    have := hT.1 x
    simp only [Pi.sub_apply] at this
    omega
  obtain ⟨T, hT, hmin⟩ := cand.exists_min_image (fun T ↦ ∑ x, T x) ⟨_, hmem _ h₀⟩
  have hT' := (mem_filter.mp hT).2
  refine ⟨T, mem_filter.mpr ⟨mem_biUnion.mpr ⟨S, hS, (mem_filter.mp hT).1⟩, S, hS, hT',
    fun T' h ↦ hmin T' (hmem T' h)⟩, ?_⟩
  exact hT'.1.trans tsub_le_self

private lemma le_of_mem_fragments {W T : Ω → ℕ} (hT : T ∈ fragments F w W) :
    ∃ S ∈ F, T ≤ S := by
  classical
  obtain ⟨S, hS, hTS⟩ := mem_biUnion.mp (mem_filter.mp hT).1
  refine ⟨S, hS, fun x ↦ ?_⟩
  exact Nat.lt_succ_iff.mp (mem_range.mp (Fintype.mem_piFinset.mp hTS x))

-- `P` is a heavy set inside `Z` of size at most `2 k` that stays feasible after paying `k a`.
private def encodes (Z : Ω → ℕ) (k : ℕ) (P : Ω → ℕ) : Prop :=
  P ≤ Z ∧ ∑ x, P x ≤ 2 * k ∧ ∃ U ∈ F, ∃ a ≥ (0 : ℝ), heavy U (w U) a = P ∧
    cap U (w U) a U + 2 * k * a ≤ 2 * cap U (w U) a Z

private noncomputable def canonical (Z : Ω → ℕ) (k : ℕ) : Ω → ℕ := by
  classical
  exact if h : ∃ P, encodes F w Z k P then h.choose else 0

omit [DecidableEq Ω] in
private lemma canonical_card (Z : Ω → ℕ) (k : ℕ) : ∑ x, canonical F w Z k x ≤ 2 * k := by
  classical
  by_cases h : ∃ P, encodes F w Z k P
  · rw [canonical, dite_eq_left h]
    exact h.choose_spec.2.1
  · rw [canonical, dite_eq_right h]
    simp

omit [DecidableEq Ω] in
private lemma eq_of_le_of_sum_le {A B : Ω → ℕ} (h : A ≤ B) (hs : ∑ x, B x ≤ ∑ x, A x) :
    A = B := by
  have := (sum_eq_sum_iff_of_le (s := univ) fun x _ ↦ h x).mp
    (le_antisymm (sum_le_sum fun x _ ↦ h x) hs)
  funext x
  exact this x (mem_univ x)

-- A fragment `T` of `W` is recovered from `W + T` and `|T|`: it lies inside the canonical
-- heavy set, which agrees with `W + T` on the support of `T`.
private lemma fragment_encoding (hw : ∀ U x, 0 ≤ w U x) {W T : Ω → ℕ}
    (hbad : ∀ U ∈ F, 2 * ∑ x, (min (W x) (U x) : ℝ) * w U x < ∑ x, (U x : ℝ) * w U x)
    (hT : T ∈ fragments F w W) :
    T ≠ 0 ∧ T ≤ canonical F w (W + T) (∑ x, T x) ∧
      ∀ x, 0 < T x → canonical F w (W + T) (∑ x, T x) x = W x + T x := by
  classical
  obtain ⟨S, _, ⟨hsub, U, hU, a₀, ha₀, hr, h₀⟩, hmin⟩ := (mem_filter.mp hT).2
  obtain ⟨a, haa, hac, hap, hne⟩ := improve_cutoff U (w U) W (hw U) (hbad U hU) h₀
  set H := heavy U (w U) a with hHdef
  have hmono : H ≤ heavy U (w U) a₀ := fun x ↦ by
    simp only [H, heavy]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (haa.trans_lt h1) h2
    · exact Nat.zero_le _
    · exact le_rfl
  have hsm : H - W ≤ T := hr ▸ tsub_le_tsub_right hmono W
  have heq : H - W = T :=
    eq_of_le_of_sum_le hsm (hmin _ ⟨hsm.trans hsub, U, hU, a, ha₀.trans haa, rfl, hac⟩)
  have hTx x (hx : 0 < T x) : a < w U x ∧ U x = W x + T x := by
    have h1 : H x - W x = T x := congrFun heq x
    simp only [H, heavy] at h1
    split_ifs at h1 with h
    · exact ⟨h, by omega⟩
    · omega
  have hsumT : ∑ x, (H x - W x) = ∑ x, T x := sum_congr rfl fun x _ ↦ congrFun heq x
  -- Moving from `W` to `W + T` adds exactly `|T| a` to the capped overlap.
  have hc : ∃ P, encodes F w (W + T) (∑ x, T x) P := by
    refine ⟨H, fun x ↦ ?_, hsumT ▸ hap, U, hU, a, ha₀.trans haa, rfl, ?_⟩
    · have h1 : H x - W x = T x := congrFun heq x
      simp only [Pi.add_apply]
      omega
    · rw [cap_add_eq U (w U) a W T hTx]
      linarith
  have hcs : encodes F w (W + T) (∑ x, T x) (canonical F w (W + T) (∑ x, T x)) := by
    rw [canonical, dite_eq_left hc]
    exact hc.choose_spec
  set P := canonical F w (W + T) (∑ x, T x) with hPdef
  obtain ⟨hP, _, V, hV, b, hb, hPb, hcap⟩ := hcs
  have ht' : P - W ≤ T := fun x ↦ by
    have := hP x
    simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
    omega
  -- Removing `T` from `W + T` costs at most `|T| b`, so `P - W` is a completion inside `T`.
  have hcap' : cap V (w V) b V ≤ 2 * cap V (w V) b W := by
    have := cap_add_le V (hw V) hb W T
    linarith
  have heq' : P - W = T :=
    eq_of_le_of_sum_le ht' (hmin _ ⟨ht'.trans hsub, V, hV, b, hb, by rw [hPb], hcap'⟩)
  refine ⟨heq ▸ hne, heq' ▸ tsub_le_self, fun x hx ↦ ?_⟩
  have h1 : P x - W x = T x := congrFun heq' x
  omega

/-! ### Counting -/

omit [DecidableEq Ω] in
private lemma mass_mul_cost (μ : Ω → ℝ) (M N : ℕ) (W T : Ω → ℕ) :
    multinomialMass μ M W * coverCost μ N T * ((M + ∑ x, T x)! : ℝ) =
      (M ! : ℝ) * (Real.exp 1 * N) ^ (∑ x, T x) *
        (∏ x, ((W x + T x).choose (T x) : ℝ)) *
          multinomialMass μ (M + ∑ x, T x) (W + T) := by
  have hfac x : (((W x + T x)! : ℕ) : ℝ) =
      ((W x + T x).choose (T x) : ℝ) * (W x)! * (T x)! := by
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial (W x) (T x)).symm
  have hW : (∏ x, ((W x)! : ℝ)) ≠ 0 := prod_ne_zero_iff.mpr fun x _ ↦ by positivity
  have hT : (∏ x, ((T x)! : ℝ)) ≠ 0 := prod_ne_zero_iff.mpr fun x _ ↦ by positivity
  have hC : (∏ x, ((W x + T x).choose (T x) : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun x _ ↦ by
      have := Nat.choose_pos (Nat.le_add_left (T x) (W x))
      positivity
  unfold multinomialMass coverCost
  simp only [Pi.add_apply, hfac, prod_mul_distrib, mul_pow, pow_add, prod_div_distrib,
    prod_pow_eq_pow_sum]
  field_simp

omit [DecidableEq Ω] in
private lemma mass_mul_cost_le {μ : Ω → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) {N K : ℕ} (hN : 0 < N)
    (hK : 0 < K) (W T : Ω → ℕ) :
    multinomialMass μ (K * N) W * coverCost μ N T ≤
      (Real.exp 1 / K) ^ (∑ x, T x) * (∏ x, ((W x + T x).choose (T x) : ℝ)) *
        multinomialMass μ (K * N + ∑ x, T x) (W + T) := by
  set k := ∑ x, T x
  set X := (∏ x, ((W x + T x).choose (T x) : ℝ)) * multinomialMass μ (K * N + k) (W + T)
  have hX : 0 ≤ X :=
    mul_nonneg (prod_nonneg fun x _ ↦ Nat.cast_nonneg _) (multinomialMass_nonneg hμ0 _ _)
  have hid := mass_mul_cost μ (K * N) N W T
  have hfpos : (0 : ℝ) < ((K * N + k)! : ℝ) := by positivity
  have hfac : ((K * N)! : ℝ) * ((K * N : ℕ) : ℝ) ^ k ≤ ((K * N + k)! : ℝ) := by
    have h1 := Nat.factorial_mul_pow_le_factorial (m := K * N) (n := k)
    have h2 : (K * N) ^ k ≤ (K * N + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ _) k
    exact_mod_cast (Nat.mul_le_mul_left _ h2).trans h1
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hcoef : ((K * N)! : ℝ) * (Real.exp 1 * N) ^ k ≤
      (Real.exp 1 / K) ^ k * ((K * N + k)! : ℝ) := by
    have he : (Real.exp 1 * N) ^ k = (Real.exp 1 / K) ^ k * ((K * N : ℕ) : ℝ) ^ k := by
      rw [← mul_pow]
      congr 1
      push_cast
      field_simp
    rw [he, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hfac (by positivity)
  refine le_of_mul_le_mul_right ?_ hfpos
  calc multinomialMass μ (K * N) W * coverCost μ N T * ((K * N + k)! : ℝ)
      = ((K * N)! : ℝ) * (Real.exp 1 * N) ^ k * X := by rw [hid]; ring
    _ ≤ (Real.exp 1 / K) ^ k * ((K * N + k)! : ℝ) * X := mul_le_mul_of_nonneg_right hcoef hX
    _ = _ := by ring

private lemma sum_prod_choose (P : Ω → ℕ) :
    ∑ T ∈ Fintype.piFinset (fun x ↦ range (P x + 1)), ∏ x, ((P x).choose (T x) : ℝ) =
      2 ^ (∑ x, P x) := by
  rw [← prod_univ_sum (fun x ↦ range (P x + 1)) fun x t ↦ ((P x).choose t : ℝ),
    ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun x _ ↦ ?_
  exact_mod_cast Nat.sum_range_choose (P x)

private lemma geom_le (B : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 5) :
    ∑ k ∈ range B, r ^ (k + 1) ≤ 1 / 4 := by
  refine (sum_le_sum fun k _ ↦ pow_le_pow_left₀ hr0 hr (k + 1)).trans ?_
  have h := geom_sum_eq (show (1 / 5 : ℝ) ≠ 1 by norm_num) B
  simp_rw [pow_succ]
  rw [← sum_mul, h]
  have : 0 ≤ (1 / 5 : ℝ) ^ B := by positivity
  linarith [show ((1 / 5 : ℝ) ^ B - 1) / (1 / 5 - 1) * (1 / 5) = (1 - (1 / 5 : ℝ) ^ B) / 4 by
    ring]

-- Charge each pair `(W, T)` to `(|T|, W + T, T)`; for fixed `W + T` and `|T|`, the fragments
-- lie inside the canonical heavy set, of size at most `2 |T|`.
private lemma weighted_sum_le {μ : Ω → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) {N K : ℕ}
    (hN : 0 < N) (hK : 64 ≤ K) (hw : ∀ U x, 0 ≤ w U x) (bad : Finset (Ω → ℕ))
    (hsize : ∀ W ∈ bad, ∑ x, W x = K * N)
    (hbad : ∀ W ∈ bad, ∀ U ∈ F,
      2 * ∑ x, (min (W x) (U x) : ℝ) * w U x < ∑ x, (U x : ℝ) * w U x) :
    ∑ W ∈ bad, multinomialMass μ (K * N) W * ∑ T ∈ fragments F w W, coverCost μ N T ≤
      1 / 4 := by
  classical
  set M := K * N
  set B := F.sup fun S ↦ ∑ x, S x
  set r := Real.exp 1 / K
  have hKpos : 0 < K := by omega
  have hKr : (64 : ℝ) ≤ K := by exact_mod_cast hK
  have hr0 : 0 ≤ r := by positivity
  have hr : 4 * r ≤ 1 / 5 := by
    have he := Real.exp_one_lt_d9
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  let domain := bad.sigma (fragments F w)
  let choices (k : ℕ) := (piAntidiag univ (M + (k + 1))).sigma fun Z ↦
    Fintype.piFinset fun x ↦ range (canonical F w Z (k + 1) x + 1)
  let imageSet := (range B).sigma choices
  let encode : (Σ _ : Ω → ℕ, Ω → ℕ) → (Σ _ : ℕ, Σ _ : Ω → ℕ, Ω → ℕ) :=
    fun p ↦ ⟨(∑ x, p.2 x) - 1, p.1 + p.2, p.2⟩
  let g : (Σ _ : ℕ, Σ _ : Ω → ℕ, Ω → ℕ) → ℝ := fun q ↦
    r ^ (q.1 + 1) * (∏ x, ((canonical F w q.2.1 (q.1 + 1) x).choose (q.2.2 x) : ℝ)) *
      multinomialMass μ (M + (q.1 + 1)) q.2.1
  have henc (W T : Ω → ℕ) (hW : W ∈ bad) (hT : T ∈ fragments F w W) :=
    fragment_encoding F w hw (hbad W hW) hT
  have hkpos (W T : Ω → ℕ) (hW : W ∈ bad) (hT : T ∈ fragments F w W) : 0 < ∑ x, T x := by
    by_contra! h
    refine (henc W T hW hT).1 (funext fun x ↦ ?_)
    exact (sum_eq_zero_iff.mp (Nat.le_zero.mp h)) x (mem_univ x)
  have hkey (W T : Ω → ℕ) (hW : W ∈ bad) (hT : T ∈ fragments F w W) :
      (∑ x, T x) - 1 + 1 = ∑ x, T x := by
    have := hkpos W T hW hT
    omega
  have hin (p) (hp : p ∈ domain) : encode p ∈ imageSet := by
    obtain ⟨W, T⟩ := p
    obtain ⟨hW, hT⟩ := mem_sigma.mp hp
    have hk := hkey W T hW hT
    obtain ⟨S, hS, hTS⟩ := le_of_mem_fragments F w hT
    have hTB : ∑ x, T x ≤ B :=
      (sum_le_sum fun x _ ↦ hTS x).trans (le_sup (f := fun S : Ω → ℕ ↦ ∑ x, S x) hS)
    refine mem_sigma.mpr ⟨mem_range.mpr ?_, mem_sigma.mpr ⟨?_, ?_⟩⟩
    · change (∑ x, T x) - 1 < B
      have := hkpos W T hW hT
      omega
    · change W + T ∈ piAntidiag univ (M + ((∑ x, T x) - 1 + 1))
      rw [hk, mem_piAntidiag]
      refine ⟨?_, fun x _ ↦ mem_univ x⟩
      change ∑ x, (W x + T x) = _
      rw [sum_add_distrib, hsize W hW]
    · change T ∈ Fintype.piFinset fun x ↦
        range (canonical F w (W + T) ((∑ x, T x) - 1 + 1) x + 1)
      rw [hk]
      exact Fintype.mem_piFinset.mpr fun x ↦ mem_range.mpr (Nat.lt_succ_of_le
        ((henc W T hW hT).2.1 x))
  have hinj : Set.InjOn encode (↑domain : Set (Σ _ : Ω → ℕ, Ω → ℕ)) := by
    intro ⟨W, T⟩ _ ⟨V, U⟩ _ h
    have hT : T = U := congrArg (fun q : Σ _ : ℕ, Σ _ : Ω → ℕ, Ω → ℕ ↦ q.2.2) h
    have hZ : W + T = V + U := congrArg (fun q : Σ _ : ℕ, Σ _ : Ω → ℕ, Ω → ℕ ↦ q.2.1) h
    subst hT
    obtain rfl := add_right_cancel hZ
    rfl
  have hg0 (q : Σ _ : ℕ, Σ _ : Ω → ℕ, Ω → ℕ) : 0 ≤ g q :=
    mul_nonneg (mul_nonneg (pow_nonneg hr0 _) (prod_nonneg fun x _ ↦ Nat.cast_nonneg _))
      (multinomialMass_nonneg hμ0 _ _)
  have hbound (k : ℕ) : ∑ q ∈ choices k, g ⟨k, q⟩ ≤ (4 * r) ^ (k + 1) := by
    dsimp only [choices, g]
    rw [sum_sigma]
    calc ∑ Z ∈ piAntidiag univ (M + (k + 1)), ∑ T ∈ Fintype.piFinset fun x ↦
          range (canonical F w Z (k + 1) x + 1),
          r ^ (k + 1) * (∏ x, ((canonical F w Z (k + 1) x).choose (T x) : ℝ)) *
            multinomialMass μ (M + (k + 1)) Z
        = ∑ Z ∈ piAntidiag univ (M + (k + 1)), r ^ (k + 1) *
            2 ^ (∑ x, canonical F w Z (k + 1) x) * multinomialMass μ (M + (k + 1)) Z := by
          refine sum_congr rfl fun Z _ ↦ ?_
          rw [← sum_mul, ← mul_sum, sum_prod_choose]
      _ ≤ ∑ Z ∈ piAntidiag univ (M + (k + 1)), (4 * r) ^ (k + 1) *
            multinomialMass μ (M + (k + 1)) Z := by
          refine sum_le_sum fun Z _ ↦ mul_le_mul_of_nonneg_right ?_
            (multinomialMass_nonneg hμ0 _ _)
          have h2 : (2 : ℝ) ^ (∑ x, canonical F w Z (k + 1) x) ≤ 2 ^ (2 * (k + 1)) :=
            pow_le_pow_right₀ (by norm_num) (canonical_card F w Z (k + 1))
          calc r ^ (k + 1) * 2 ^ (∑ x, canonical F w Z (k + 1) x)
              ≤ r ^ (k + 1) * 2 ^ (2 * (k + 1)) :=
                mul_le_mul_of_nonneg_left h2 (pow_nonneg hr0 _)
            _ = (4 * r) ^ (k + 1) := by rw [pow_mul, mul_pow]; ring
      _ = (4 * r) ^ (k + 1) := by rw [← mul_sum, sum_multinomialMass, hμ1, one_pow, mul_one]
  calc ∑ W ∈ bad, multinomialMass μ M W * ∑ T ∈ fragments F w W, coverCost μ N T
      = ∑ p ∈ domain, multinomialMass μ M p.1 * coverCost μ N p.2 := by
        dsimp only [domain]
        rw [sum_sigma]
        simp_rw [mul_sum]
    _ ≤ ∑ q ∈ imageSet, g q := by
        refine sum_le_sum_of_injOn encode hinj ?_ (fun p hp ↦ ?_) (fun q _ _ ↦ hg0 q)
        · exact image_subset_iff.mpr hin
        · obtain ⟨W, T⟩ := p
          obtain ⟨hW, hT⟩ := mem_sigma.mp hp
          have hk := hkey W T hW hT
          obtain ⟨_, _, hPx⟩ := henc W T hW hT
          change multinomialMass μ M W * coverCost μ N T ≤
            r ^ ((∑ x, T x) - 1 + 1) *
              (∏ x, ((canonical F w (W + T) ((∑ x, T x) - 1 + 1) x).choose (T x) : ℝ)) *
                multinomialMass μ (M + ((∑ x, T x) - 1 + 1)) (W + T)
          rw [hk]
          have hch : (∏ x, ((W x + T x).choose (T x) : ℝ)) =
              ∏ x, ((canonical F w (W + T) (∑ x, T x) x).choose (T x) : ℝ) := by
            refine prod_congr rfl fun x _ ↦ ?_
            rcases Nat.eq_zero_or_pos (T x) with h | h
            · simp [h]
            · rw [hPx x h]
          rw [← hch]
          exact mass_mul_cost_le hμ0 hN hKpos W T
    _ = ∑ k ∈ range B, ∑ q ∈ choices k, g ⟨k, q⟩ := by
        dsimp only [imageSet]
        rw [sum_sigma]
    _ ≤ ∑ k ∈ range B, (4 * r) ^ (k + 1) := sum_le_sum fun k _ ↦ hbound k
    _ ≤ 1 / 4 := geom_le B (by positivity) hr

end MultisetCover

omit [DecidableEq Ω] in
open MultisetCover in
/-- **Cheap covers from bad multisets.** Let $\mu$ be a probability vector on a finite type
$\Omega$, let $N > 0$ and $K \ge 64$, and let $\mathcal{F}$ be a finite family of multisets,
each $U \in \mathcal{F}$ with weights $w_U \ge 0$. Suppose a finite set of multisets $W$ of
size $K N$ has multinomial mass at least $1/2$ and each of its members satisfies
$2 \sum_x \min(W(x), U(x)) w_U(x) < \sum_x U(x) w_U(x)$ for all $U \in \mathcal{F}$. Then there
is a finite set $\mathcal{G}$ of multisets such that every member of $\mathcal{F}$ contains a
member of $\mathcal{G}$ and
$\sum_{G \in \mathcal{G}} \prod_x (e N \mu(x))^{G(x)} / G(x)! \le 1/2$.

This is the counting core of Park and Pham's Theorem 3.3 (Section 3.3), proved here by the
minimum-fragment argument for multisets rather than through the paper's decomposition into
weight scales $100^{-j}$. -/
public theorem exists_cheap_cover_of_bad_mass {μ : Ω → ℝ} (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x = 1) {N K : ℕ} (hN : 0 < N) (hK : 64 ≤ K) (F : Finset (Ω → ℕ))
    (w : (Ω → ℕ) → Ω → ℝ) (hw : ∀ U x, 0 ≤ w U x) (bad : Finset (Ω → ℕ))
    (hsize : ∀ W ∈ bad, ∑ x, W x = K * N)
    (hmass : 1 / 2 ≤ ∑ W ∈ bad, multinomialMass μ (K * N) W)
    (hbad : ∀ W ∈ bad, ∀ U ∈ F,
      2 * ∑ x, (min (W x) (U x) : ℝ) * w U x < ∑ x, (U x : ℝ) * w U x) :
    ∃ G : Finset (Ω → ℕ), (∀ S ∈ F, ∃ T ∈ G, T ≤ S) ∧ ∑ T ∈ G, coverCost μ N T ≤ 1 / 2 := by
  classical
  have hsum := weighted_sum_le F w hμ0 hμ1 hN hK hw bad hsize hbad
  obtain ⟨W, hW, hcost⟩ : ∃ W ∈ bad, ∑ T ∈ fragments F w W, coverCost μ N T ≤ 1 / 2 := by
    by_contra! hh
    obtain ⟨W, hm, hpos⟩ : ∃ W ∈ bad, 0 < multinomialMass μ (K * N) W := by
      by_contra! hn
      have : ∑ W ∈ bad, multinomialMass μ (K * N) W ≤ 0 := sum_nonpos hn
      linarith
    have hlt : ∑ W ∈ bad, multinomialMass μ (K * N) W * (1 / 2) <
        ∑ W ∈ bad, multinomialMass μ (K * N) W * ∑ T ∈ fragments F w W, coverCost μ N T :=
      sum_lt_sum (fun V hV ↦ mul_le_mul_of_nonneg_left (hh V hV).le
          (multinomialMass_nonneg hμ0 _ _))
        ⟨W, hm, mul_lt_mul_of_pos_left (hh W hm) hpos⟩
    rw [← sum_mul] at hlt
    linarith
  exact ⟨fragments F w W, fun S hS ↦ fragments_cover F w hw W hS, hcost⟩

end MathlibExt.PositiveEmpiricalProcess
