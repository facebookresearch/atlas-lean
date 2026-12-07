/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/OEIS/114831.lean` in `google-deepmind/formal-conjectures`,
revision `62f56e8e4dab933a720f649721875c478b0ecf1c`.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
Adapted portions: the definition of `a` and the proposition `conjecture3`, stated there as a
theorem.

`lean/OeisA114831FC.lean` in `KitaKen1/oeis-a114831-asymptotic`,
revision `54cdeeed2ef5838e3aa61a3a228e6867802d20df`.
Author: KitaKen1. The source does not specify a copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted portions: the private contraction proof and the proof of `conjecture3_holds`.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.Field

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# OEIS A114831

The sequence `a` adds the floor of the harmonic mean of its two previous terms.
`conjecture3_holds` proves that the ratio of consecutive terms tends to `sqrt(3)`.
The proof bounds the floor error, proves growth, and applies a perturbed contraction
with factor `1 / 2` to the ratios shifted by two indices.

Source record `FC-OeisA114831`, ported from FormalConjectures `OEIS/114831.lean`
and checked against oeis.org/A114831. The contraction proof is adapted from a Lean proof by
KitaKen1, OeisA114831FC.lean at 54cdeeed2ef5838e3aa61a3a228e6867802d20df,
https://github.com/KitaKen1/oeis-a114831-asymptotic/blob/54cdeeed2ef5838e3aa61a3a228e6867802d20df/lean/OeisA114831FC.lean.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA114831Wanted

/-- The primary defining sequence `a`. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | n + 3 =>
    let an1 : ℕ := a (n + 2)
    let an2 : ℕ := a (n + 1)
    let num : ℚ := (2 * an1 * an2 : ℕ).cast
    let den : ℚ := (an1 + an2 : ℕ).cast
    let harmonicTermFloor : ℕ := Int.toNat (num / den).floor
    an1 + harmonicTermFloor

/-- The ratio of consecutive terms tends to `sqrt(3)`. -/
def conjecture3 : Prop :=
  Filter.Tendsto (fun n : ℕ => ((a (n + 1) : ℝ)) / (a n : ℝ))
    Filter.atTop (nhds (Real.sqrt 3))

open Filter Real Topology

private def harmonicQ (x y : ℕ) : ℚ :=
  ((2 * x * y : ℕ) : ℚ) / ((x + y : ℕ) : ℚ)

private def harmonicFloor (x y : ℕ) : ℕ :=
  ⌊harmonicQ x y⌋₊

private lemma a_add_three (n : ℕ) :
    a (n + 3) = a (n + 2) + harmonicFloor (a (n + 2)) (a (n + 1)) := by
  rfl

private lemma harmonicQ_nonneg (x y : ℕ) : 0 ≤ harmonicQ x y := by
  unfold harmonicQ
  exact div_nonneg (by positivity) (by positivity)

private lemma harmonicFloor_le (x y : ℕ) :
    (harmonicFloor x y : ℚ) ≤ harmonicQ x y := by
  exact Nat.floor_le (harmonicQ_nonneg x y)

private lemma harmonicQ_lt_floor_add_one (x y : ℕ) :
    harmonicQ x y < harmonicFloor x y + 1 := by
  exact Nat.lt_floor_add_one _

private lemma a_mono_succ (n : ℕ) : a n ≤ a (n + 1) := by
  rcases n with (_ | _ | _ | n)
  · norm_num [a]
  · norm_num [a]
  · norm_num [a, Rat.floor, Int.toNat]
  · rw [show n + 3 + 1 = (n + 1) + 3 by omega, a_add_three]
    exact Nat.le_add_right _ _

private lemma harmonicFloor_pos {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    0 < harmonicFloor x y := by
  suffices 1 ≤ harmonicFloor x y by omega
  rw [harmonicFloor, Nat.one_le_floor_iff]
  change (1 : ℚ) ≤ ((2 * x * y : ℕ) : ℚ) / ((x + y : ℕ) : ℚ)
  rw [le_div_iff₀]
  · norm_cast
    nlinarith
  · positivity

private lemma harmonicFloor_le_two_right {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    harmonicFloor x y ≤ 2 * y := by
  have hfloor := harmonicFloor_le x y
  have hq : harmonicQ x y ≤ ((2 * y : ℕ) : ℚ) := by
    unfold harmonicQ
    rw [div_le_iff₀]
    · norm_cast
      nlinarith
    · positivity
  exact_mod_cast hfloor.trans hq

private lemma index_le_a (n : ℕ) : n ≤ a n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [a]
  | one => simp [a]
  | more n hn hn1 =>
      rcases n with (_ | n)
      · norm_num [a, Rat.floor, Int.toNat]
      · rw [show n + 1 + 2 = n + 3 by omega, a_add_three]
        have hx : n + 2 ≤ a (n + 2) := by simpa [Nat.add_assoc] using hn1
        have hy : n + 1 ≤ a (n + 1) := by simpa [Nat.add_assoc] using hn
        have hpos : 0 < harmonicFloor (a (n + 2)) (a (n + 1)) :=
          harmonicFloor_pos (by omega) (by omega)
        omega

private lemma a_pos {n : ℕ} (hn : 0 < n) : 0 < a n :=
  hn.trans_le (index_le_a n)

private lemma harmonicQ_cast_real (x y : ℕ) :
    ((harmonicQ x y : ℚ) : ℝ) =
      2 * (x : ℝ) * (y : ℝ) / ((x : ℝ) + (y : ℝ)) := by
  norm_num [harmonicQ]

private def floorError (x y : ℕ) : ℝ :=
  ((harmonicQ x y : ℚ) : ℝ) - (harmonicFloor x y : ℝ)

private lemma floorError_nonneg (x y : ℕ) : 0 ≤ floorError x y := by
  have h := harmonicFloor_le x y
  unfold floorError
  apply sub_nonneg.mpr
  exact_mod_cast h

private lemma floorError_lt_one (x y : ℕ) : floorError x y < 1 := by
  have h := harmonicQ_lt_floor_add_one x y
  have h' : harmonicQ x y - (harmonicFloor x y : ℚ) < 1 := by linarith
  unfold floorError
  exact_mod_cast h'

private noncomputable def ratio (n : ℕ) : ℝ :=
  (a (n + 1) : ℝ) / (a n : ℝ)

private noncomputable def shiftedRatio (n : ℕ) : ℝ := ratio (n + 2)

private noncomputable def ratioError (n : ℕ) : ℝ :=
  floorError (a (n + 3)) (a (n + 2)) / (a (n + 3) : ℝ)

private noncomputable def ratioMap (x : ℝ) : ℝ :=
  1 + 2 / (x + 1)

private lemma ratioMap_sqrt_three : ratioMap (Real.sqrt 3) = Real.sqrt 3 := by
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : Real.sqrt 3 + 1 ≠ 0 := by positivity
  rw [ratioMap]
  field_simp
  nlinarith

private lemma sqrt_three_bounds : (1 : ℝ) ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 2 := by
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith

private lemma ratioMap_contract {x : ℝ} (hx : 1 ≤ x) :
    |ratioMap x - Real.sqrt 3| ≤ (1 / 2 : ℝ) * |x - Real.sqrt 3| := by
  have hs := sqrt_three_bounds
  have hx1 : 0 < x + 1 := by linarith
  have hs1 : 0 < Real.sqrt 3 + 1 := by linarith
  have hden : 4 ≤ (x + 1) * (Real.sqrt 3 + 1) := by nlinarith
  have hden0 : 0 < (x + 1) * (Real.sqrt 3 + 1) := by positivity
  have hcoeff :
      |2 / ((x + 1) * (Real.sqrt 3 + 1))| ≤ (1 / 2 : ℝ) := by
    rw [abs_of_pos (div_pos (by norm_num) hden0), div_le_iff₀ hden0]
    nlinarith
  have hid : ratioMap x - ratioMap (Real.sqrt 3) =
      (2 / ((x + 1) * (Real.sqrt 3 + 1))) * (Real.sqrt 3 - x) := by
    unfold ratioMap
    field_simp
    ring
  calc
    |ratioMap x - Real.sqrt 3| = |ratioMap x - ratioMap (Real.sqrt 3)| := by
      rw [ratioMap_sqrt_three]
    _ = |2 / ((x + 1) * (Real.sqrt 3 + 1))| * |Real.sqrt 3 - x| := by
      rw [hid, abs_mul]
    _ ≤
        (1 / 2 : ℝ) * |Real.sqrt 3 - x| :=
      mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
    _ = (1 / 2 : ℝ) * |x - Real.sqrt 3| := by rw [abs_sub_comm]

private lemma shiftedRatio_rec (n : ℕ) :
    shiftedRatio (n + 1) = ratioMap (shiftedRatio n) - ratioError n := by
  have h2 : (a (n + 2) : ℝ) ≠ 0 := by
    exact_mod_cast (a_pos (by omega : 0 < n + 2)).ne'
  have h3 : (a (n + 3) : ℝ) ≠ 0 := by
    exact_mod_cast (a_pos (by omega : 0 < n + 3)).ne'
  rw [shiftedRatio, shiftedRatio, ratio, ratio, ratioMap, ratioError, floorError]
  simp only [Nat.add_assoc]
  rw [show n + 1 + 2 + 1 = (n + 1) + 3 by omega, a_add_three]
  push_cast
  rw [harmonicQ_cast_real]
  field_simp
  ring

private lemma shiftedRatio_lower (n : ℕ) : 1 ≤ shiftedRatio n := by
  rw [shiftedRatio, ratio]
  apply (le_div_iff₀ (by exact_mod_cast a_pos (by omega : 0 < n + 2))).2
  norm_num
  exact_mod_cast a_mono_succ (n + 2)

private lemma shiftedRatio_upper (n : ℕ) : shiftedRatio n ≤ 3 := by
  have hnat : a (n + 3) ≤ 3 * a (n + 2) := by
    rw [a_add_three]
    have hf := harmonicFloor_le_two_right
      (a_pos (by omega : 0 < n + 2)) (a_pos (by omega : 0 < n + 1))
    have hmono : a (n + 1) ≤ a (n + 2) := by
      simpa [Nat.add_assoc] using a_mono_succ (n + 1)
    omega
  rw [shiftedRatio, ratio]
  apply (div_le_iff₀ (by exact_mod_cast a_pos (by omega : 0 < n + 2))).2
  exact_mod_cast hnat

private lemma ratioError_nonneg (n : ℕ) : 0 ≤ ratioError n := by
  exact div_nonneg (floorError_nonneg _ _) (by positivity)

private lemma ratioError_le_inv (n : ℕ) :
    ratioError n ≤ 1 / (a (n + 3) : ℝ) := by
  apply div_le_div_of_nonneg_right (floorError_lt_one _ _).le
  positivity

private lemma tendsto_ratioError_zero : Tendsto ratioError atTop (nhds 0) := by
  have hbase : Tendsto (fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have haTop : Tendsto (fun n : ℕ ↦ (a (n + 3) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by exact_mod_cast index_le_a (n + 3)) hbase
  apply squeeze_zero ratioError_nonneg ratioError_le_inv
  simpa only [one_div] using! haTop.inv_tendsto_atTop

private lemma tendsto_zero_of_contracting_error
    (d e : ℕ → ℝ) (B : ℝ)
    (hd0 : ∀ n, 0 ≤ d n) (hdB : ∀ n, d n ≤ B)
    (he : Tendsto e atTop (nhds 0))
    (hrec : ∀ n, d (n + 1) ≤ (1 / 2 : ℝ) * d n + e n) :
    Tendsto d atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * B) atTop (nhds 0) :=
    by simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_const B
  have hpow_eventually : ∀ᶠ k in atTop, (1 / 2 : ℝ) ^ k * B < ε / 2 :=
    (tendsto_order.1 hpow).2 _ (by linarith)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hpow_eventually
  have he_eventually : ∀ᶠ n in atTop, e n < ε / 4 :=
    (tendsto_order.1 he).2 _ (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 he_eventually
  refine ⟨N + K, fun n hn ↦ ?_⟩
  let k := n - N
  have hk : K ≤ k := by dsimp [k]; omega
  have hnk : N + k = n := by dsimp [k]; omega
  have hiter : ∀ j : ℕ,
      d (N + j) ≤ (1 / 2 : ℝ) ^ j * d N + ε / 2 := by
    intro j
    induction j with
    | zero =>
        simp only [Nat.add_zero, pow_zero, one_mul]
        linarith
    | succ j ih =>
        calc
          d (N + (j + 1)) = d ((N + j) + 1) := by congr 1
          _ ≤ (1 / 2 : ℝ) * d (N + j) + e (N + j) := hrec (N + j)
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * d N + ε / 2) + ε / 4 := by
            gcongr
            exact (hN (N + j) (by omega)).le
          _ = (1 / 2 : ℝ) ^ (j + 1) * d N + ε / 2 := by
            rw [pow_succ]
            ring
  have hbound : d (N + k) ≤ (1 / 2 : ℝ) ^ k * B + ε / 2 := by
    calc
      d (N + k) ≤ (1 / 2 : ℝ) ^ k * d N + ε / 2 := hiter k
      _ ≤ (1 / 2 : ℝ) ^ k * B + ε / 2 := by
        gcongr
        exact hdB N
  have hdlt : d n < ε := by
    rw [← hnk]
    exact hbound.trans_lt (by linarith [hK k hk])
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hd0 n)] using hdlt

/--
Let $a(1)=1$, $a(2)=2$ and $a(n+2)=a(n+1)+\lfloor 2a(n+1)a(n)/(a(n+1)+a(n))\rfloor$ ($n\ge1$), so
that each term is the previous term plus the floor of the harmonic mean of the two previous terms.
Then $a(n+1)/a(n)\to\sqrt3$ ($n\to\infty$).

Source: The On-Line Encyclopedia of Integer Sequences, A114831, https://oeis.org/A114831, which asks
"What is this sequence, asymptotically?".
-/
public theorem conjecture3_holds : conjecture3
    := by
  let d : ℕ → ℝ := fun n ↦ |shiftedRatio n - Real.sqrt 3|
  have hd0 : ∀ n, 0 ≤ d n := fun n ↦ abs_nonneg _
  have hd2 : ∀ n, d n ≤ 2 := by
    intro n
    change |shiftedRatio n - Real.sqrt 3| ≤ 2
    rw [abs_le]
    have hlo := shiftedRatio_lower n
    have hupp := shiftedRatio_upper n
    have hs := sqrt_three_bounds
    constructor <;> linarith
  have hrec : ∀ n, d (n + 1) ≤ (1 / 2 : ℝ) * d n + ratioError n := by
    intro n
    change |shiftedRatio (n + 1) - Real.sqrt 3| ≤
      (1 / 2 : ℝ) * |shiftedRatio n - Real.sqrt 3| + ratioError n
    rw [shiftedRatio_rec]
    have he0 := ratioError_nonneg n
    calc
      |ratioMap (shiftedRatio n) - ratioError n - Real.sqrt 3| =
          |(ratioMap (shiftedRatio n) - Real.sqrt 3) + (-ratioError n)| := by ring_nf
      _ ≤ |ratioMap (shiftedRatio n) - Real.sqrt 3| + |-ratioError n| := abs_add_le _ _
      _ = |ratioMap (shiftedRatio n) - Real.sqrt 3| + ratioError n := by
        rw [abs_neg, abs_of_nonneg he0]
      _ ≤ (1 / 2 : ℝ) * |shiftedRatio n - Real.sqrt 3| + ratioError n := by
        gcongr
        exact ratioMap_contract (shiftedRatio_lower n)
  have hd : Tendsto d atTop (nhds 0) :=
    tendsto_zero_of_contracting_error d ratioError 2 hd0 hd2 tendsto_ratioError_zero hrec
  have hshift : Tendsto shiftedRatio atTop (nhds (Real.sqrt 3)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [Real.dist_eq] using hd
  change Tendsto ratio atTop (nhds (Real.sqrt 3))
  exact (tendsto_add_atTop_iff_nat 2).mp (by simpa only [shiftedRatio] using! hshift)



end MathlibExt.NumberTheory.OeisA114831Wanted
