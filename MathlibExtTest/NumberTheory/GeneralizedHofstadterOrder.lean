/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.NumberTheory.GeneralizedHofstadterIterateCounts
import MathlibExt.NumberTheory.GeneralizedHofstadterOrder
import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofLIterateBasic

/-!
# Tests for generalized Hofstadter substitution words, prefix counts, and image lengths
-/

open MetaMathlibExt MetaMathlibExt.hofCount_one_succ_le

example (k : ℕ) : hofCount k (· = 1) 0 = 0 := by rw [hofCount_eq_card]; simp

-- The one-letter alphabet gives a prefix consisting entirely of ones.
example : hofPrefix 1 5 = [1, 1, 1, 1, 1] ∧ hofCount 1 (· = 1) 5 = 5 := by
  have hw (n : ℕ) : hofWord 1 n = 1 :=
    le_antisymm (letter_bounds le_rfl n).2 (letter_bounds le_rfl n).1
  have hp : hofPrefix 1 5 = [1, 1, 1, 1, 1] := by
    rw [hofPrefix_eq_map]
    calc
      _ = (List.range 5).map (fun _ => 1) := List.map_congr_left fun n _ => hw n
      _ = _ := by decide
  exact ⟨hp, by rw [hofCount_eq_countP, hp]; decide⟩

private theorem prefix_eight_two : hofPrefix 2 8 = [2, 1, 2, 2, 1, 2, 1, 2] :=
  (hofPrefix_eq_map 2 8).trans hofWord_small_values.1

private theorem prefix_eight_three : hofPrefix 3 8 = [3, 1, 2, 3, 3, 1, 3, 1] :=
  (hofPrefix_eq_map 3 8).trans hofWord_small_values.2.1

-- Extending the prefixes can turn a strict inequality into equality.
example : hofCount 3 (· = 1) 5 = 1 ∧ hofCount 2 (· = 1) 5 = 2 := by
  simp only [hofCount_eq_countP, ← take_hofPrefix (n := 8) (by decide : 5 ≤ 8),
    prefix_eight_two, prefix_eight_three]
  decide

example : hofCount 3 (· = 1) 8 = 3 ∧ hofCount 2 (· = 1) 8 = 3 := by
  simp only [hofCount_eq_countP, prefix_eight_two, prefix_eight_three]
  decide

example (n : ℕ) : hofCount 3 (· = 1) n ≤ hofCount 2 (· = 1) n :=
  hofCount_one_succ_le (by decide : 1 ≤ 2) n

-- Two substitutions already distinguish the one-letter and two-letter alphabets.
private theorem hofL_one_iterate_two : (hofL 1)^[2] 1 = 4 := by
  have h := (hofL_iterate_basic (k := 1) le_rfl 2).2.2.2.2.1 (by decide)
  have h₁ := (hofL_iterate_basic (k := 1) le_rfl 1).2.2.2.1 le_rfl
  simpa only [show (2 : ℕ) - 1 = 1 by decide, h₁] using h

example : (hofL 2)^[2] 1 = 3 ∧ (hofL 1)^[2] 1 = 4 :=
  ⟨(hofL_iterate_basic (k := 2) (by decide) 2).2.2.2.1 le_rfl, hofL_one_iterate_two⟩

-- Equality can persist for a nonempty prefix and a positive iterate.
example : (hofL 3)^[2] 1 = 3 ∧ (hofL 2)^[2] 1 = 3 :=
  ⟨(hofL_iterate_basic (k := 3) (by decide) 2).2.2.2.1 (by decide),
    (hofL_iterate_basic (k := 2) (by decide) 2).2.2.2.1 le_rfl⟩

example (j n : ℕ) : (hofL 3)^[j] n ≤ (hofL 2)^[j] n :=
  hofL_iterate_succ_le (by decide : 1 ≤ 2) j n

-- At the smallest positive boundary, the top letter itself is repeated.
example : (hofTauList 1)^[1] [1] = [1, 1] :=
  (hofTauList_iterate_self (k := 1) le_rfl 1).1 le_rfl

-- At the common endpoint the zero iterate supplies the final letter.
example {k : ℕ} (hk : 1 ≤ k) :
    (hofTauList k)^[k] [k] = (hofTauList k)^[k - 1] [k] ++ [k] := by
  simpa using (hofTauList_iterate_self hk k).2 le_rfl

-- Beyond the endpoint, the order of the two earlier words matters.
example : (hofTauList 3)^[4] [3] = [3, 1, 2, 3, 3, 1] :=
  by
    rw [(hofTauList_iterate_self (k := 3) (by decide) 4).2 (by decide)]
    change (hofTauList 3)^[3] [3] ++ (hofTauList 3)^[1] [3] = _
    rw [(hofTauList_iterate_self (k := 3) (by decide) 3).1 (by decide),
      (hofTauList_iterate_self (k := 3) (by decide) 1).1 (by decide)]
    decide

-- The zero iterate brackets each positive threshold between consecutive naturals.
example (m : ℕ) (hm : 1 ≤ m) : ∃! n : ℕ, 1 ≤ n ∧ n - 1 < m ∧ m ≤ n := by
  simpa only [Function.iterate_zero, id_eq] using
    existsUnique_hofL_iterate_bracket (k := 2) (by decide) hm 0

-- The first bracket includes its upper endpoint, 4.
example (n : ℕ) (hn : 1 ≤ n ∧ (hofL 1)^[2] (n - 1) < 4 ∧ 4 ≤ (hofL 1)^[2] n) : n = 1 :=
  (existsUnique_hofL_iterate_bracket (k := 1) le_rfl (by decide : 1 ≤ 4) 2).unique hn (by
    simp [(hofL_iterate_basic (k := 1) le_rfl 2).2.1, hofL_one_iterate_two])

-- The next bracket excludes 4 and contains 5.
example (n : ℕ) (hn : 1 ≤ n ∧ (hofL 1)^[2] (n - 1) < 5 ∧ 5 ≤ (hofL 1)^[2] n) : n = 2 :=
  (existsUnique_hofL_iterate_bracket (k := 1) le_rfl (by decide : 1 ≤ 5) 2).unique hn (by
    have h := (hofL_iterate_basic (k := 1) le_rfl 2).2.2.2.2.2.1
    have hlo : 4 < (hofL 1)^[2] 2 := hofL_one_iterate_two ▸ h (by decide : 1 < 2)
    exact ⟨by decide, hofL_one_iterate_two ▸ (by decide : 4 < 5), hlo⟩)

private theorem f_three_at {n : ℕ} (hn : n < 11) :
    hofstadterF 3 n = [0, 1, 1, 2, 3, 4, 4, 5, 5, 6, 7][n] := by
  have h := congrArg (fun w : List ℕ => w[n]?) hofstadterF_small_values.2
  rw [List.getElem?_eq_getElem (by simpa using hn),
    List.getElem?_eq_getElem (by simpa using hn)] at h
  exact Option.some.inj (by simpa only [List.getElem_map, List.getElem_range] using h)

-- The letter 2 has increments 1 then 0; the next top letter increments at depth 2.
example : hofWord 3 2 = 2 ∧
    (hofstadterF 3)^[1] 3 = (hofstadterF 3)^[1] 2 + 1 ∧
    (hofstadterF 3)^[2] 3 = (hofstadterF 3)^[2] 2 ∧
    hofWord 3 3 = 3 ∧ (hofstadterF 3)^[2] 4 = (hofstadterF 3)^[2] 3 + 1 := by
  have hw : hofWord 3 2 = 2 ∧ hofWord 3 3 = 3 := by
    have h := congrArg (fun l : List ℕ => (l[2]?, l[3]?))
      ((hofPrefix_eq_map 3 8).symm.trans prefix_eight_three)
    simp only [List.getElem?_map, List.getElem?_range (by decide : 2 < 8),
      List.getElem?_range (by decide : 3 < 8), Option.map_some, Prod.mk.injEq] at h
    exact ⟨Option.some.inj h.1, Option.some.inj h.2⟩
  have h₁ : hofstadterF 3 1 = 1 := f_three_at (by decide)
  have h₂ : hofstadterF 3 2 = 1 := f_three_at (by decide)
  have h₃ : hofstadterF 3 3 = 2 := f_three_at (by decide)
  have h₄ : hofstadterF 3 4 = 3 := f_three_at (by decide)
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, h₁, h₂, h₃, h₄]
  exact ⟨hw.1, by decide, by decide, hw.2, by decide⟩

-- When k = 1 the only letter is the top letter, detected by the zero iterate.
example : hofWord 1 0 = 1 ∧ (hofstadterF 1)^[0] 1 = (hofstadterF 1)^[0] 0 + 1 := by
  obtain ⟨hl, hu⟩ := letter_bounds (k := 1) le_rfl 0
  exact ⟨le_antisymm hu hl, by rw [Function.iterate_zero_apply, Function.iterate_zero_apply]⟩

example (h : (hofstadterF 3)^[2] 4 = (hofstadterF 3)^[2] 3 + 1) : hofWord 3 3 = 3 :=
  (hofWord_eq_iff_hofstadterF_iterate_diff (k := 3) (by decide) 3).2.mpr h

-- At n = 5, the two iterates give 3 and 4. The five-letter prefix 31233 has
-- three top letters and four letters greater than 1.
example : (hofstadterF 3)^[2] 5 = 3 ∧ hofCount 3 (· = 3) 5 = 3 ∧
    (hofstadterF 3)^[1] 5 = 4 ∧ hofCount 3 (1 < ·) 5 = 4 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
    f_three_at (by decide : 5 < 11), hofCount_eq_countP,
    ← take_hofPrefix (n := 8) (by decide : 5 ≤ 8), prefix_eight_three]
  refine ⟨?_, by decide, by decide, by decide⟩
  change hofstadterF 3 4 = 3
  rw [f_three_at (by decide : 4 < 11)]
  decide

-- The shift by one includes the next 1 (position 5) in the prefix of length 6.
example : (hofstadterF 3)^[3] 5 = 2 ∧ hofCount 3 (· = 1) (5 + 1) = 2 := by
  constructor
  · rw [Function.iterate_succ_apply, f_three_at (by decide : 5 < 11)]
    change (hofstadterF 3)^[2] 4 = 2
    rw [Function.iterate_succ_apply, f_three_at (by decide : 4 < 11)]
    change hofstadterF 3 3 = 2
    rw [f_three_at (by decide : 3 < 11)]
    decide
  · rw [hofCount_eq_countP, ← take_hofPrefix (n := 8) (by decide : 5 + 1 ≤ 8), prefix_eight_three]
    decide

-- The two-letter prefix has no 2, so the shifted count at n = 0 vanishes.
example : hofCount 3 (· = 2) 2 = 0 ∧ (hofstadterF 3)^[4] 0 = 0 := by
  rw [hofCount_eq_countP, ← take_hofPrefix (n := 8) (by decide : 2 ≤ 8), prefix_eight_three,
    Function.iterate_fixed (hofstadterF_zero 3)]
  decide

example : (hofstadterF 3)^[3] 5 = hofCount 3 (· = 1) 6 :=
  (hofstadterF_iterate_eq_hofCount (k := 3) (by decide) 5).2.2 1 le_rfl (by decide)

/-! ### Positive roots of the Hofstadter polynomials -/

-- At `k = 1` the equations are linear; both finite bounds are attained.
example :
    (1 / 2 : ℝ) ^ 1 + 1 / 2 - 1 = 0 ∧
      (2 : ℝ) ^ 1 - 2 ^ ((1 : ℕ) - 1) - 1 = 0 ∧
      1 + 1 / (1 : ℝ) = 2 ∧ (2 : ℝ) = 1 + 1 / Real.sqrt 1 ∧
      Real.sqrt 1 = (2 : ℝ) ^ ((1 : ℕ) - 1) ∧ (2 : ℝ) ^ ((1 : ℕ) - 1) = 1 := by
  norm_num

-- At `k = 2` the two positive quadratic roots verify both comparisons and all four bounds.
example :
    let a := (Real.sqrt 5 - 1) / 2
    let b := (1 + Real.sqrt 5) / 2
    a ^ 2 + a - 1 = 0 ∧ b ^ 2 - b ^ ((2 : ℕ) - 1) - 1 = 0 ∧
      (1 / 2 : ℝ) < a ∧ b < 2 ∧
      1 + 1 / (2 : ℝ) ≤ b ∧ b ≤ 1 + 1 / Real.sqrt 2 ∧
      Real.sqrt 2 ≤ b ^ ((2 : ℕ) - 1) ∧ b ^ ((2 : ℕ) - 1) ≤ 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h₁ := (Real.le_sqrt' (show (0 : ℝ) < 2 by norm_num)).2 (by norm_num : (2 : ℝ) ^ 2 ≤ 5)
  have h₂ := (Real.sqrt_lt' (show (0 : ℝ) < 7 / 3 by norm_num)).2
    (by norm_num : (5 : ℝ) < (7 / 3) ^ 2)
  have h₃ := (Real.sqrt_lt' (show (0 : ℝ) < 3 / 2 by norm_num)).2
    (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)
  have h₄ := one_div_le_one_div_of_le (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)) h₃.le
  norm_num only [Nat.reduceSub, pow_one] at *
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

open Filter Topology Asymptotics in
-- Check the limits independently: use decay of a fixed geometric sequence for `α → 1`,
-- then use the derivative of `log` at 1 and take logs of `k * (1 - α k)`.
example (α β : ℕ → ℝ)
    (hα : ∀ k, 1 ≤ k → 0 < α k ∧ α k ^ k + α k - 1 = 0)
    (hβ : ∀ k, 1 ≤ k → 0 < β k ∧ β k ^ k - β k ^ (k - 1) - 1 = 0) :
    Tendsto α atTop (𝓝 1) ∧ Tendsto β atTop (𝓝 1) ∧
      Tendsto (fun k : ℕ => (1 - α k) / (Real.log k / k)) atTop (𝓝 1) ∧
      Tendsto (fun k : ℕ => (β k - 1) / (Real.log k / k)) atTop (𝓝 1) := by
  have hk : ∀ᶠ k : ℕ in atTop, 1 ≤ k := eventually_ge_atTop 1
  let d (k : ℕ) := 1 - α k
  have hd k (hk : 1 ≤ k) : d k = α k ^ k := by dsimp [d]; linarith [(hα k hk).2]
  have hdpos k (hk : 1 ≤ k) : 0 < d k := by rw [hd k hk]; exact pow_pos (hα k hk).1 _
  have halt k (hk : 1 ≤ k) : α k < 1 := sub_pos.mp (hdpos k hk)
  have ha : Tendsto α atTop (𝓝 1) := by
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro c hc
      by_cases hc0 : 0 < c
      · have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc
        have hsmall := (tendsto_order.mp hp).2 (1 - c) (sub_pos.mpr hc)
        filter_upwards [hk, hsmall] with k hk hs
        by_contra! h
        have hpow := pow_le_pow_left₀ (hα k hk).1.le h k
        linarith [(hα k hk).2]
      · exact hk.mono fun k hk => (le_of_not_gt hc0).trans_lt (hα k hk).1
    · intro c hc
      exact hk.mono fun k hk => (halt k hk).trans hc
  have ha' : Tendsto α atTop (𝓝[≠] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, hk.mono fun k hk => by simpa using (halt k hk).ne⟩
  have hd' : Tendsto d atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa [d] using (tendsto_const_nhds (x := (1 : ℝ))).sub ha,
      hk.mono fun k hk => hdpos k hk⟩
  have hslope : Tendsto (fun k => -Real.log (α k) / d k) atTop (𝓝 1) := by
    have hs := (Real.hasDerivAt_log (x := 1) one_ne_zero).tendsto_slope.comp ha'
    rw [inv_one] at hs
    refine hs.congr' (Eventually.of_forall fun k => ?_)
    change slope Real.log 1 (α k) = -Real.log (α k) / d k
    rw [slope_def_field, Real.log_one, sub_zero, show α k - 1 = -d k by dsimp [d]; ring,
      div_neg, neg_div]
  have hlogd k (hk : 1 ≤ k) : Real.log (d k) = (k : ℝ) * Real.log (α k) := by
    rw [hd k hk, Real.log_pow]
  have hy : Tendsto (fun k : ℕ => (k : ℝ) * d k) atTop atTop := by
    have ht := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hd')
    have hi := hslope.inv₀ one_ne_zero
    rw [inv_one] at hi
    refine (ht.atTop_mul_pos one_pos hi).congr' (hk.mono fun k hk => ?_)
    change -Real.log (d k) * (-Real.log (α k) / d k)⁻¹ = (k : ℝ) * d k
    have hn := (Real.log_neg (hα k hk).1 (halt k hk)).ne
    rw [hlogd k hk, inv_div]
    field_simp
  have hlogy := (Real.isLittleO_log_id_atTop.comp_tendsto hy).tendsto_div_nhds_zero
  have hinv : Tendsto (fun k : ℕ => Real.log (k : ℝ) / ((k : ℝ) * d k)) atTop (𝓝 1) := by
    have h := hlogy.add hslope
    rw [zero_add] at h
    refine h.congr' (hk.mono fun k hk => ?_)
    change Real.log ((k : ℝ) * d k) / ((k : ℝ) * d k) + -Real.log (α k) / d k = _
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [Real.log_mul hk0 (hdpos k hk).ne', hlogd k hk]
    field_simp [(hdpos k hk).ne']
    ring
  have hgap : Tendsto (fun k : ℕ => (1 - α k) / (Real.log k / k)) atTop (𝓝 1) := by
    have h := hinv.inv₀ one_ne_zero
    rw [inv_one] at h
    refine h.congr' (Eventually.of_forall fun k => ?_)
    change (Real.log (k : ℝ) / ((k : ℝ) * d k))⁻¹ = d k / (Real.log k / k)
    rw [inv_div, div_div_eq_mul_div, mul_comm]
  have hrecip : ∀ᶠ k in atTop, β k = (α k)⁻¹ := hk.mono fun k hk => by
    have hb0 := (hβ k hk).1.ne'
    have hpow : β k ^ k = β k ^ (k - 1) * β k := by rw [← pow_succ, Nat.sub_add_cancel hk]
    have hbpow : (β k)⁻¹ ^ k = 1 - (β k)⁻¹ := by
      rw [inv_pow, inv_eq_one_div (β k ^ k), div_eq_iff (pow_ne_zero _ hb0), hpow]
      field_simp
      have h := (hβ k hk).2
      rw [hpow] at h
      linarith
    have hmono : StrictMonoOn (fun x : ℝ => x ^ k + x) (Set.Ici 0) := by
      intro x hx y _ hxy
      exact add_lt_add_of_le_of_lt (pow_le_pow_left₀ hx hxy.le _) hxy
    have he : (β k)⁻¹ = α k :=
      hmono.injOn (inv_pos.mpr (hβ k hk).1).le (hα k hk).1.le (by linarith [(hα k hk).2])
    rw [← he, inv_inv]
  have hinva : Tendsto (fun k => (α k)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using ha.inv₀ one_ne_zero
  refine ⟨ha, hinva.congr' (hrecip.mono fun _ h => h.symm), hgap, ?_⟩
  have hg := hgap.div ha one_ne_zero
  rw [div_one] at hg
  refine hg.congr' ((hk.and hrecip).mono fun k ⟨hk, he⟩ => ?_)
  change d k / (Real.log k / k) / α k = (β k - 1) / (Real.log k / k)
  rw [div_right_comm, he]
  congr 1
  dsimp [d]
  field_simp [(hα k hk).1.ne']

open Filter Topology Asymptotics in
example (α β : ℕ → ℝ)
    (hα : ∀ k, 1 ≤ k → 0 < α k ∧ α k ^ k + α k - 1 = 0)
    (hβ : ∀ k, 1 ≤ k → 0 < β k ∧ β k ^ k - β k ^ (k - 1) - 1 = 0) :
    (fun k : ℕ => α k - (1 - Real.log k / k)) =o[atTop] (fun k : ℕ => Real.log k / k) ∧
      (fun k : ℕ => β k - (1 + Real.log k / k)) =o[atTop] (fun k : ℕ => Real.log k / k) :=
  (hofstadter_roots_monotone_asymptotics α β hα hβ).2.2.2.2.2
