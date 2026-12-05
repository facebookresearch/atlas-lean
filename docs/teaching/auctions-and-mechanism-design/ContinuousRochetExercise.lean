/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RochetLottery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An unattained Rochet price on a continuum of types

One buyer and one item. Alternative `0` is no sale and alternative `1` is the sale; a buyer of
type `t ∈ (0, 1]` values them at `0` and `t`, so its valuation vector is `(0, t)`. The rule sells
to a buyer reporting `w` with probability `w`: it assigns the Bernoulli lottery with weight
`1 - w` on no sale and `w` on the sale. The expected gross utility of type `v` reporting `w` is
then `v * w` (`lotteryUtility_saleLottery`), and the gain of the step `w → v` is `v (v - w)`.

Writing `v (v - w) = (v ² - w ²) / 2 + (v - w) ² / 2` and telescoping, every walk from the
anchor type `1` to the type `1/2` has total gain `-3/8` plus half the sum of its squared
increments (`walkGain_sale`). That sum is positive, since the walk moves, so no walk attains
`-3/8` (`neg_three_eighths_lt_of_mem_pathCosts`); the uniform mesh with `N` steps has total
`-3/8 + 1/(8N)` (`walkGain_mesh`). Hence the Rochet price of `RochetLottery` anchored at `1` is
exactly `-3/8` at `1/2` (`price_terminal`), strictly between the return-step bound `-1/2` and
the direct-step bound `-1/4` (`price_terminal_bounds`).
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.MechanismDesign.ContinuousRochetExercise

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.RochetLottery

/-- The valuation vectors `(0, t)` with `t ∈ (0, 1]`: no sale is worth `0`, the sale `t`. -/
def saleTypes : Set (Fin 2 → ℝ) := {x | x 0 = 0 ∧ 0 < x 1 ∧ x 1 ≤ 1}

/-- The type of a buyer: its value for the sale. -/
def typeValue (v : saleTypes) : ℝ := (v : Fin 2 → ℝ) 1

theorem typeValue_pos (v : saleTypes) : 0 < typeValue v := v.2.2.1

theorem typeValue_le_one (v : saleTypes) : typeValue v ≤ 1 := v.2.2.2

/-- The rule: the Bernoulli lottery selling with probability equal to the reported type. -/
noncomputable def saleLottery (w : saleTypes) : Convexity.StdSimplex ℝ (Fin 2) :=
  Convexity.StdSimplex.duple 0 1 (sub_nonneg.2 (typeValue_le_one w)) (typeValue_pos w).le
    (sub_add_cancel 1 _)

/-- The quasilinear gross utility of the lottery rule, made explicit: type `v` reporting `w`
expects `v * w`. -/
theorem lotteryUtility_saleLottery (v w : saleTypes) :
    lotteryUtility saleLottery v w = typeValue v * typeValue w := by
  classical
  have h0 : (v : Fin 2 → ℝ) 0 = 0 := v.2.1
  change (∑ a, v.val a * (saleLottery w).weights a) = _
  simp [saleLottery, typeValue, Fin.sum_univ_two, Finsupp.single_apply, h0]

/-- The gain of the step `w → v` is `v (v - w)`. -/
theorem gain_sale (w v : saleTypes) :
    gain (lotteryUtility saleLottery) w v = typeValue v * (typeValue v - typeValue w) := by
  simp only [gain, lotteryUtility_saleLottery]
  ring

/-- Telescoping squared increments: the total gain of a walk is half the change of the squared
type plus half the sum of the squared increments. -/
theorem walkGain_sale {n : ℕ} (c : Fin (n + 1) → saleTypes) :
    walkGain (lotteryUtility saleLottery) c =
      (typeValue (c (Fin.last n)) ^ 2 - typeValue (c 0) ^ 2) / 2 +
        (∑ k : Fin n, (typeValue (c k.succ) - typeValue (c k.castSucc)) ^ 2) / 2 := by
  have hterm (k : Fin n) : gain (lotteryUtility saleLottery) (c k.castSucc) (c k.succ) =
      1 / 2 * ((typeValue (c k.succ) ^ 2 - typeValue (c k.castSucc) ^ 2) +
        (typeValue (c k.succ) - typeValue (c k.castSucc)) ^ 2) := by
    rw [gain_sale]
    ring
  unfold walkGain
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have hs := Fin.sum_univ_succ (fun j ↦ typeValue (c j) ^ 2)
  have hq := Fin.sum_univ_castSucc (fun j ↦ typeValue (c j) ^ 2)
  linarith

/-- Every closed walk has total gain half its sum of squared increments, so the utility is
cyclically monotone. -/
theorem isCyclicallyMonotone_sale : IsCyclicallyMonotone (lotteryUtility saleLottery) := by
  intro n c hc
  rw [walkGain_sale, hc, sub_self, zero_div, zero_add]
  positivity

/-- The type with sale value `t ∈ (0, 1]`. -/
def saleType (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1) : saleTypes :=
  ⟨![0, t], by refine ⟨?_, ?_, ?_⟩ <;> simp [h0, h1]⟩

theorem typeValue_saleType (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1) :
    typeValue (saleType t h0 h1) = t := by
  simp [typeValue, saleType]

theorem saleType_congr {t t' : ℝ} (h : t = t') {h0 : 0 < t} {h1 : t ≤ 1} {h0' : 0 < t'}
    {h1' : t' ≤ 1} : saleType t h0 h1 = saleType t' h0' h1' := by
  subst h
  rfl

/-- The anchor, type `1`. -/
def anchor : saleTypes := saleType 1 one_pos le_rfl

/-- The terminal type `1/2`. -/
noncomputable def terminal : saleTypes := saleType (1 / 2) (by norm_num) (by norm_num)

theorem typeValue_anchor : typeValue anchor = 1 := typeValue_saleType _ _ _

theorem typeValue_terminal : typeValue terminal = 1 / 2 := typeValue_saleType _ _ _

/-- **No walk attains `-3/8`.** Every walk from the anchor `1` to `1/2` has total gain
`-3/8` plus half the sum of its squared increments, and that sum is positive. -/
theorem neg_three_eighths_lt_of_mem_pathCosts {d : ℝ}
    (hd : d ∈ SocialChoiceMonotonicity.pathCosts (gain (lotteryUtility saleLottery)) anchor
      terminal) : -3 / 8 < d := by
  obtain ⟨n, c, hc0, hcn, rfl⟩ := hd
  change -3 / 8 < walkGain (lotteryUtility saleLottery) c
  have htel : ∑ k : Fin n, (typeValue (c k.succ) - typeValue (c k.castSucc)) =
      typeValue (c (Fin.last n)) - typeValue (c 0) := by
    rw [Finset.sum_sub_distrib]
    have hs := Fin.sum_univ_succ (fun j ↦ typeValue (c j))
    have hq := Fin.sum_univ_castSucc (fun j ↦ typeValue (c j))
    linarith
  rw [hcn, hc0, typeValue_anchor, typeValue_terminal] at htel
  have hsq : 0 < ∑ k : Fin n, (typeValue (c k.succ) - typeValue (c k.castSucc)) ^ 2 := by
    refine (Finset.sum_nonneg fun k _ ↦ sq_nonneg _).lt_of_ne fun h ↦ ?_
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg
      (typeValue (c k.succ) - typeValue (c k.castSucc))).1 h.symm
    have hzero : ∑ k : Fin n, (typeValue (c k.succ) - typeValue (c k.castSucc)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ (pow_eq_zero_iff two_ne_zero).1 (hz k hk)
    linarith
  rw [walkGain_sale, hcn, hc0, typeValue_anchor, typeValue_terminal]
  have hval : ((1 / 2 : ℝ) ^ 2 - 1 ^ 2) / 2 = -3 / 8 := by norm_num
  linarith

/-- The uniform mesh from `1` down to `1/2` in `N` steps: the `k`-th type is `1 - k/(2N)`. -/
noncomputable def mesh (N : ℕ) (hN : 1 ≤ N) (k : Fin (N + 1)) : saleTypes :=
  saleType (1 - (k : ℝ) / (2 * N))
    (by
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have hk : (k : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 k.isLt
      have : (k : ℝ) / (2 * N) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith)
    (by
      have : 0 ≤ (k : ℝ) / (2 * N) := by positivity
      linarith)

theorem mesh_zero (N : ℕ) (hN : 1 ≤ N) : mesh N hN 0 = anchor :=
  saleType_congr (by simp)

theorem mesh_last (N : ℕ) (hN : 1 ≤ N) : mesh N hN (Fin.last N) = terminal := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  refine saleType_congr ?_
  rw [Fin.val_last]
  field_simp
  ring

/-- The uniform mesh with `N` steps has total gain `-3/8 + 1/(8N)`. -/
theorem walkGain_mesh (N : ℕ) (hN : 1 ≤ N) :
    walkGain (lotteryUtility saleLottery) (mesh N hN) = -3 / 8 + 1 / (8 * (N : ℝ)) := by
  have hN' : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    exact this.ne'
  have hinc (k : Fin N) :
      (typeValue (mesh N hN k.succ) - typeValue (mesh N hN k.castSucc)) ^ 2 =
        1 / (4 * (N : ℝ) ^ 2) := by
    simp only [mesh, typeValue_saleType, Fin.val_succ, Fin.val_castSucc]
    push_cast
    field_simp
    ring
  rw [walkGain_sale, Finset.sum_congr rfl fun k _ ↦ hinc k, mesh_last, mesh_zero,
    typeValue_anchor, typeValue_terminal]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem walkGain_mesh_mem (N : ℕ) (hN : 1 ≤ N) :
    (-3 / 8 + 1 / (8 * (N : ℝ)) : ℝ) ∈
      SocialChoiceMonotonicity.pathCosts (gain (lotteryUtility saleLottery)) anchor terminal :=
  ⟨N, mesh N hN, mesh_zero N hN, mesh_last N hN, (walkGain_mesh N hN).symm⟩

/-- **The Rochet price anchored at `1` is `-3/8` at `1/2`.** It is the infimum of the totals
`-3/8 + 1/(8N)` of the uniform meshes, and no walk attains it. -/
theorem price_terminal : price (lotteryUtility saleLottery) anchor terminal = -3 / 8 := by
  apply le_antisymm
  · by_contra h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.mp h))
    have hle : price (lotteryUtility saleLottery) anchor terminal ≤
        -3 / 8 + 1 / (8 * ((n + 1 : ℕ) : ℝ)) :=
      csInf_le (SocialChoiceMonotonicity.pathCosts_bddBelow isCyclicallyMonotone_sale _ _)
        (walkGain_mesh_mem (n + 1) (Nat.le_add_left 1 n))
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsmall : 1 / (8 * ((n + 1 : ℕ) : ℝ)) ≤ 1 / ((n : ℝ) + 1) := by
      push_cast
      exact one_div_le_one_div_of_le hpos (by linarith)
    linarith
  · exact le_csInf (SocialChoiceMonotonicity.pathCosts_nonempty _ _ _) fun _ hd ↦
      (neg_three_eighths_lt_of_mem_pathCosts hd).le

/-- The return step bounds the price below by `-1/2` and the direct step bounds it above by
`-1/4`; the price `-3/8` lies strictly between. -/
theorem price_terminal_bounds :
    -1 / 2 ≤ price (lotteryUtility saleLottery) anchor terminal ∧
      price (lotteryUtility saleLottery) anchor terminal ≤ -1 / 4 ∧
      -1 / 2 < (-3 / 8 : ℝ) ∧ (-3 / 8 : ℝ) < -1 / 4 := by
  have hret := neg_gain_le_price isCyclicallyMonotone_sale anchor terminal
  have hdir := price_le_gain isCyclicallyMonotone_sale anchor terminal
  rw [gain_sale, typeValue_anchor, typeValue_terminal] at hret hdir
  refine ⟨by linarith, by linarith, by norm_num, by norm_num⟩

end MathlibExtTest.GameTheory.MechanismDesign.ContinuousRochetExercise
