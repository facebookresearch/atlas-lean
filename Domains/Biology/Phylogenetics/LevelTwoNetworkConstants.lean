/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.LevelTwoNetworkSingularity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rational enclosures for the eight asymptotic constants -/

@[expose] public section

namespace Phylogenetics.LevelTwo

private noncomputable def moment (o : Bool) (f : Family) (w : ℝ) :=
  ∑ i ∈ Finset.range 7, (sideCoeffs o f).getD i 0 * w ^ (i + 2)

private noncomputable def slope (o : Bool) (f : Family) (w : ℝ) :=
  1 + (∑ i ∈ Finset.range 7, (sideCoeffs o f).getD i 0 *
    ((((i : ℝ) + 2) * (i + 1)) * w ^ i + (i * (i + 2)) * w ^ (i + 1))) / 4

private theorem slope_spec (o : Bool) (f : Family) (w : ℝ) :
    deriv (criticalLoad o f) w = slope o f w := by
  have ht (i : ℕ) : HasDerivAt (fun z : ℝ => ((i : ℝ) + 2) * z ^ (i + 1) + i * z ^ (i + 2))
      ((((i : ℝ) + 2) * (i + 1)) * w ^ i + (i * (i + 2)) * w ^ (i + 1)) w := by
    convert! ((hasDerivAt_pow (i + 1) w).const_mul ((i : ℝ) + 2)).add
      ((hasDerivAt_pow (i + 2) w).const_mul (i : ℝ)) using 1
    simp only [show i + 1 - 1 = i by omega, show i + 2 - 1 = i + 1 by omega, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat]
    ring
  have hs := HasDerivAt.fun_sum (u := Finset.range 7) (fun i _ =>
    (ht i).const_mul ((sideCoeffs o f).getD i 0 : ℝ))
  exact ((hasDerivAt_id w).add (hs.div_const 4)).deriv

private theorem curve_ratio (o : Bool) (f : Family) (w : ℝ) :
    sideCurve o f w = (w - moment o f w / 4) / (1 + w) ^ 2 := by
  unfold sideCurve moment
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  ring

/-- For a planarity flag and structural class, the numbers in Theorem 2.1's table for
`(c,γ)`, expressed as natural numerators in units of `10⁻⁸`. These are approximations,
not definitions of the true constants.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, Theorem 2.1, table. -/
def tabulation : Bool → Family → ℕ × ℕ
  | false, .general => (2931010, 1543329950)
  | false, .treeChild => (6674185, 467104907)
  | false, .galled => (5885954, 642241234)
  | false, .galledTreeChild => (7888067, 398275804)
  | true, .general => (3486095, 1292301110)
  | true, .treeChild => (7450612, 433252428)
  | true, .galled => (6965278, 539994365)
  | true, .galledTreeChild => (8586449, 383201916)

private theorem endpoints (o : Bool) (f : Family) :
    let a : ℝ := lowerIndex o f / 10 ^ 8
    let b : ℝ := (lowerIndex o f + 1 : ℝ) / 10 ^ 8
    let lo := (a - moment o f b / 4) / (1 + b) ^ 2
    let hi := (b - moment o f a / 4) / (1 + a) ^ 2
    let d := (1 + a) * slope o f a
    let D := (1 + b) * slope o f b
    let C : ℝ := (tabulation o f).1 / 10 ^ 8
    let G : ℝ := (tabulation o f).2 / 10 ^ 8
    let ε : ℝ := 1 / 100000
    0 < lo ∧ 0 < d ∧ 0 < C - ε ∧ 0 < G - ε ∧
      (G - ε) * (2.7182818286 * hi) < 1 ∧ 1 < (G + ε) * (2.7182818283 * lo) ∧
      (C - ε) ^ 2 * D < lo ∧ hi < (C + ε) ^ 2 * d := by
  cases o <;> cases f <;>
    norm_num [lowerIndex, tabulation, moment, slope, sideCoeffs, Finset.sum_range_succ]

/-- For each structural class and either planarity regime, put `w` equal to the isolated
positive characteristic weight, `ρ=x(w)` and `L=criticalLoad`. Then `ρ>0`, and the
prefactor `√(ρ/((1+w)L'(w)))` and exponential base `1/(eρ)` each differ from their
respective tabulated values by less than `10⁻⁵`. This certifies numerical constants of
the algebraic specifications, not the analytic coefficient-transfer step.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, Theorem 2.1 and §3; interval proofs
derived here. -/
theorem constants_enclosed (o : Bool) (f : Family) :
    let w := criticalSide o f
    let ρ := sideCurve o f w
    0 < ρ ∧
      |Real.sqrt (ρ / ((1 + w) * deriv (criticalLoad o f) w)) - (tabulation o f).1 / 10 ^ 8| <
        1 / 100000 ∧
      |1 / (Real.exp 1 * ρ) - (tabulation o f).2 / 10 ^ 8| < 1 / 100000 := by
  let w := criticalSide o f
  let a : ℝ := lowerIndex o f / 10 ^ 8
  let b : ℝ := (lowerIndex o f + 1 : ℝ) / 10 ^ 8
  let lo := (a - moment o f b / 4) / (1 + b) ^ 2
  let hi := (b - moment o f a / 4) / (1 + a) ^ 2
  let ρ := sideCurve o f w
  let d := (1 + a) * slope o f a
  let D := (1 + b) * slope o f b
  let C : ℝ := (tabulation o f).1 / 10 ^ 8
  let G : ℝ := (tabulation o f).2 / 10 ^ 8
  let ε : ℝ := 1 / 100000
  obtain ⟨hal, hbu, _, _⟩ := (criticalSide_exists o f).choose_spec
  have haw : a ≤ w := hal.le
  have hwb : w ≤ b := hbu.le
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hw := ha.trans haw
  have hb := hw.trans hwb
  obtain ⟨hlo, hd, hC, hG, hgl, hgu, hcl, hcu⟩ := endpoints o f
  change 0 < lo at hlo
  change 0 < d at hd
  change 0 < C - ε at hC
  change 0 < G - ε at hG
  change (G - ε) * (2.7182818286 * hi) < 1 at hgl
  change 1 < (G + ε) * (2.7182818283 * lo) at hgu
  change (C - ε) ^ 2 * D < lo at hcl
  change hi < (C + ε) ^ 2 * d at hcu
  have mm {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : moment o f x ≤ moment o f y := by
    unfold moment; gcongr
  have sm {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : slope o f x ≤ slope o f y := by
    unfold slope; gcongr
  have sp {x : ℝ} (hx : 0 ≤ x) : 0 ≤ slope o f x := by unfold slope; positivity
  have hnum : 0 ≤ a - moment o f b / 4 :=
    (div_pos_iff_of_pos_right (by positivity : 0 < (1+b)^2)).mp hlo |>.le
  have hn : a - moment o f b / 4 ≤ w - moment o f w / 4 := by gcongr; exact mm hw hwb
  have hr : lo ≤ ρ := by
    rw [show ρ = _ from curve_ratio o f w]
    dsimp [lo]; apply div_le_div₀ (hnum.trans hn) hn (by positivity) (by gcongr)
  have hn' : w - moment o f w / 4 ≤ b - moment o f a / 4 := by
    gcongr; exact mm ha haw
  have hr' : ρ ≤ hi := by
    rw [show ρ = _ from curve_ratio o f w]
    dsimp [hi]; apply div_le_div₀ ((hnum.trans hn).trans hn') hn' (by positivity) (by gcongr)
  have hρ := hlo.trans_le hr
  have hD : d ≤ (1+w) * slope o f w :=
    mul_le_mul (add_le_add_right haw 1) (sm ha haw) (sp ha) (by positivity)
  have hD' : (1+w) * slope o f w ≤ D :=
    mul_le_mul (add_le_add_right hwb 1) (sm hw hwb) (sp hw) (by positivity)
  have hpos := hd.trans_le hD
  have he : 0 < ε := by norm_num [ε]
  change 0 < ρ ∧ |Real.sqrt (ρ / ((1+w)*deriv (criticalLoad o f) w)) - C| < ε ∧
    |1 / (Real.exp 1 * ρ) - G| < ε
  rw [slope_spec, abs_lt, abs_lt]
  refine ⟨hρ, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h : (C-ε)^2 * ((1+w)*slope o f w) < ρ :=
      (mul_le_mul_of_nonneg_left hD' (sq_nonneg _)).trans_lt (hcl.trans_le hr)
    linarith [(Real.lt_sqrt hC.le).mpr ((lt_div_iff₀ hpos).mpr h)]
  · have h : ρ < (C+ε)^2 * ((1+w)*slope o f w) :=
      hr'.trans_lt (hcu.trans_le (mul_le_mul_of_nonneg_left hD (sq_nonneg _)))
    linarith [(Real.sqrt_lt' (by linarith : 0 < C+ε)).mpr ((div_lt_iff₀ hpos).mpr h)]
  · have h : (G-ε) * (Real.exp 1 * ρ) < 1 := by
      apply lt_of_le_of_lt _ hgl
      gcongr; exact Real.exp_one_lt_d9.le
    linarith [(lt_div_iff₀ (mul_pos (Real.exp_pos _) hρ)).mpr h]
  · have h : 1 < (G+ε) * (Real.exp 1 * ρ) := by
      apply lt_of_lt_of_le hgu
      gcongr; exact Real.exp_one_gt_d9.le
    linarith [(div_lt_iff₀ (mul_pos (Real.exp_pos _) hρ)).mpr h]

end Phylogenetics.LevelTwo
