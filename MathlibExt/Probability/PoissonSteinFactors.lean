/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Uniform bounds for the Poisson Stein solution

Split the Poisson mass at the evaluation index. Adjacent probability ratios control the first
difference; bounds on the spread of the mass on each side control the solution itself.

Source: Arratia, Goldstein and Gordon (1989), Lemma 1 (not read; unverified). Proof derived here.
-/

namespace WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-- **Poisson probability.** `P(Z = w)` for `Z` Poisson of mean `λ ≥ 0`: the mass of `{w}` under
Mathlib's `ProbabilityTheory.poissonMeasure λ`, which is `e^{-λ} λ^w / w!`
(`ProbabilityTheory.poissonMeasure_real_singleton`). -/
noncomputable def poissonProb (lam : ℝ≥0) (w : ℕ) : ℝ :=
  (poissonMeasure lam).real {w}

/-- **Poisson expectation.** `E h(Z)` for `Z` Poisson of mean `λ ≥ 0`, as the Bochner integral of
`h` against `ProbabilityTheory.poissonMeasure λ`: the ordinary, finite expectation when `h` is
integrable, and `0` otherwise, even when the expectation of a nonnegative `h` is `+∞` (for `λ = 1`
and `h(w) = e · w!` every term of the weighted sum is `1`). It is the series
`∑_w e^{-λ} λ^w / w! · h(w)`, read as `0` when not summable
(`ProbabilityTheory.integral_poissonMeasure`). -/
noncomputable def poissonMean (lam : ℝ≥0) (h : ℕ → ℝ) : ℝ :=
  ∫ w, h w ∂poissonMeasure lam

/-- **Stein solution.** For the Poisson law of mean `λ ≥ 0`, `S g` is given by `(S g)(0) = 0` and
`(S g)(w + 1) = -λ⁻¹ P(Z = w)⁻¹ E(g(Z); Z ≤ w)`. For `λ > 0` it is the inverse of
`(T f)(w) = w f(w) - λ f(w + 1)` on functions with `E g(Z) = 0`. -/
noncomputable def steinSol (lam : ℝ≥0) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | w + 1 => -(lam : ℝ)⁻¹ * (poissonProb lam w)⁻¹ *
      ∑ v ∈ Finset.range (w + 1), g v * poissonProb lam v

end

namespace SteinFactors

open Finset Filter Topology

private noncomputable abbrev p := poissonProb
private noncomputable def mass (z : ℝ≥0) (k : ℕ) := ∑ i ∈ range k, p z i
private noncomputable def first (z : ℝ≥0) (k : ℕ) := ∑ i ∈ range k, (i : ℝ) * p z i
private noncomputable def lower (z : ℝ≥0) (h : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k, h i * p z i
private noncomputable abbrev sol (z : ℝ≥0) (h : ℕ → ℝ) :=
  steinSol z (fun v => h v - poissonMean z h)

private lemma p_pos {z : ℝ≥0} (hz : 0 < z) (k : ℕ) : 0 < p z k :=
  poissonMeasure_real_singleton_pos k hz

private lemma p_nn (z : ℝ≥0) (k : ℕ) : 0 ≤ p z k := measureReal_nonneg

private lemma sum_p (z : ℝ≥0) : HasSum (p z) 1 := by
  convert hasSum_one_poissonMeasure z using 1
  funext i; exact poissonMeasure_real_singleton z i

private lemma balance (z : ℝ≥0) (k : ℕ) : ((k : ℝ) + 1) * p z (k + 1) = z * p z k := by
  simp only [p, poissonProb, poissonMeasure_real_singleton, pow_succ, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ]
  field_simp

private lemma mean_sum (z : ℝ≥0) : HasSum (fun i : ℕ => (i : ℝ) * p z i) (z : ℝ) := by
  apply (hasSum_nat_add_iff' 1).mp
  simpa only [Nat.cast_add, Nat.cast_one, balance, sum_range_one, Nat.cast_zero, zero_mul, sub_zero,
    mul_one] using (sum_p z).mul_left (z : ℝ)

private lemma mass_succ (z : ℝ≥0) (k : ℕ) : mass z (k + 1) = mass z k + p z k := sum_range_succ ..

private lemma first_succ (z : ℝ≥0) (k : ℕ) : first z (k + 1) = z * mass z k := by
  induction k with
  | zero => simp [first, mass]
  | succ k ih =>
    rw [mass_succ, mul_add, ← ih, first, sum_range_succ]
    simp only [Nat.cast_succ, balance]; rfl

private lemma mass_mem (z : ℝ≥0) (k : ℕ) : mass z k ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sum_nonneg (fun i _ => p_nn z i), ?_⟩
  exact ((sum_p z).summable.sum_le_tsum (range k) (fun i _ => p_nn z i)).trans_eq (sum_p z).tsum_eq

private lemma hsum (z : ℝ≥0) (h : ℕ → ℝ) (hh : ∀ i, h i ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun i => h i * p z i) (poissonMean z h) := by
  have su : Summable fun i => h i * p z i := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (hh i).1 (p_nn z i)) (fun i => by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hh i).2 (p_nn z i)) (sum_p z).summable
  convert su.hasSum using 1
  simp only [poissonMean, integral_poissonMeasure, p, poissonProb, poissonMeasure_real_singleton,
    smul_eq_mul]; apply tsum_congr; intro i; ring

private lemma lower_succ (z : ℝ≥0) (h : ℕ → ℝ) (k : ℕ) :
    lower z h (k + 1) = lower z h k + h k * p z k := sum_range_succ ..

private lemma cut_bounds (z : ℝ≥0) (h : ℕ → ℝ) (hh : ∀ i, h i ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    lower z h k ∈ Set.Icc (0 : ℝ) (mass z k) ∧
      poissonMean z h - lower z h k ∈ Set.Icc (0 : ℝ) (1 - mass z k) := by
  have sh := hsum z h hh
  have cut := sh.summable.sum_add_tsum_nat_add k
  have prob := (sum_p z).summable.sum_add_tsum_nat_add k
  rw [sh.tsum_eq] at cut; rw [(sum_p z).tsum_eq] at prob
  have bp (i) : h i * p z i ≤ p z i := by simpa using mul_le_mul_of_nonneg_right (hh i).2 (p_nn z i)
  have hp (i) : 0 ≤ h i * p z i := mul_nonneg (hh i).1 (p_nn z i)
  refine ⟨⟨sum_nonneg (fun i _ => hp i), sum_le_sum (fun i _ => bp i)⟩, ?_⟩
  have non : 0 ≤ ∑' i, h (i + k) * p z (i + k) := tsum_nonneg (fun i => hp (i + k))
  have le := ((summable_nat_add_iff k).2 sh.summable).tsum_le_tsum (fun i => bp (i + k))
    ((summable_nat_add_iff k).2 (sum_p z).summable)
  change lower z h k + _ = _ at cut; change mass z k + _ = _ at prob
  constructor <;> linarith

private lemma sol_cut (z : ℝ≥0) (hz : 0 < z) (h : ℕ → ℝ) (k : ℕ) :
    (z : ℝ) * p z k * sol z h (k + 1) = mass z (k + 1) * poissonMean z h - lower z h (k + 1) := by
  have hn : (z : ℝ) ≠ 0 := (show 0 < (z : ℝ) from hz).ne'
  have hp := (p_pos hz k).ne'
  simp only [sol, steinSol, sub_mul, sum_sub_distrib, ← mul_sum, mass, lower, p] at *
  field_simp; ring

-- The centered partial sum is a covariance with the indicator of the lower tail.
-- A [0,1]-valued test bounds it in absolute value by F(1−F).
private lemma sol_cov (z : ℝ≥0) (hz : 0 < z) (h : ℕ → ℝ) (hh : ∀ i, h i ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) : (z : ℝ) * p z k * |sol z h (k + 1)| ≤ mass z (k + 1) * (1 - mass z (k + 1)) := by
  obtain ⟨hu, hv⟩ := cut_bounds z h hh (k + 1)
  have hf := mass_mem z (k + 1)
  rw [← abs_of_nonneg (mul_nonneg z.coe_nonneg (p_nn z k)), ← abs_mul, sol_cut z hz]
  apply abs_le.mpr
  constructor
  · nlinarith only [mul_nonneg hf.1 hv.1, mul_le_mul_of_nonneg_right hu.2 (sub_nonneg.mpr hf.2)]
  · nlinarith only [mul_le_mul_of_nonneg_left hv.2 hf.1, mul_nonneg (sub_nonneg.mpr hf.2) hu.1]

-- With atoms bounded by M, packing mass as close as possible to an endpoint
-- bounds the square of the mass by its first moment with weights 1,3,5,... .
private lemma packed (q : ℕ → ℝ) {M : ℝ} (hq : ∀ i, q i ∈ Set.Icc 0 M) (n : ℕ) :
    (∑ i ∈ range n, q i) ^ 2 ≤ M * ∑ i ∈ range n, (2 * (i : ℝ) + 1) * q i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have cap : ∑ i ∈ range n, q i ≤ n * M := by
      simpa using sum_le_sum (s := range n) (g := fun _ => M) (fun i _ => (hq i).2)
    rw [sum_range_succ, sum_range_succ]
    nlinarith only [ih, mul_le_mul_of_nonneg_right cap (hq n).1,
      mul_le_mul_of_nonneg_right (hq n).2 (hq n).1]

private lemma left_spread (z : ℝ≥0) (k : ℕ) {M : ℝ} (cap : ∀ i, p z i ≤ M) :
    mass z (k + 1) ^ 2 ≤ M * ((2 * k + 1) * mass z (k + 1) - 2 * first z (k + 1)) := by
  have h := packed (fun i => p z (k - i))
    (fun i => ⟨p_nn .., cap _⟩ : ∀ i, p z (k - i) ∈ Set.Icc 0 M) (k + 1)
  rw [sum_flip (p z)] at h
  refine h.trans_eq (congrArg (M * ·) ?_)
  simp only [mass, first, mul_sum, ← sum_sub_distrib]
  rw [← sum_flip (fun i => (2 * k + 1 : ℝ) * p z i - 2 * ((i : ℝ) * p z i))]
  apply sum_congr rfl; intro i hi
  rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hi))]; ring

private lemma right_moments (z : ℝ≥0) (s : ℕ) :
    HasSum (fun i => p z (i + s)) (1 - mass z s) ∧
    HasSum (fun i : ℕ => ((i + s : ℕ) : ℝ) * p z (i + s)) (z - first z s) := by
  exact ⟨(hasSum_nat_add_iff' s).mpr (sum_p z), (hasSum_nat_add_iff' s).mpr (mean_sum z)⟩

private lemma right_spread (z : ℝ≥0) (s : ℕ) {M : ℝ} (cap : ∀ i, p z i ≤ M) :
    (1 - mass z s) ^ 2 ≤ M * (2 * (z - first z s) - (2 * s - 1) * (1 - mass z s)) := by
  obtain ⟨prob, moment⟩ := right_moments z s
  have weight := (moment.mul_left 2).sub (prob.mul_left (2 * (s : ℝ) - 1))
  have weight' : HasSum (fun i : ℕ => (2 * (i : ℝ) + 1) * p z (i + s))
      (2 * (z - first z s) - (2 * s - 1) * (1 - mass z s)) := by
    convert weight using 1; funext i; push_cast; ring
  apply le_of_tendsto_of_tendsto' (prob.tendsto_sum_nat.pow 2)
    (weight'.tendsto_sum_nat.const_mul M)
  exact packed _ (fun i => ⟨p_nn .., cap _⟩)

-- The Poisson balance identity gives the exact centered first moment at the cut.
private lemma cut_id (z : ℝ≥0) (k : ℕ) : z * mass z (k + 1) - first z (k + 1) = z * p z k := by
  rw [first_succ, mass_succ]; ring

private lemma coarse (z : ℝ≥0) (k : ℕ) :
    mass z (k + 1) * (1 - mass z (k + 1)) ≤ z * p z k := by
  let F := mass z (k + 1); let A := first z (k + 1)
  have l : A ≤ k * F := by
    dsimp only [A, F, mass, first]; rw [mul_sum]; apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi))
      (p_nn ..)
  obtain ⟨prob, moment⟩ := right_moments z (k + 1)
  have r : ((k : ℝ) + 1) * (1 - F) ≤ z - A := by
    change ((k : ℝ) + 1) * (1 - mass z (k + 1)) ≤ (z : ℝ) - first z (k + 1)
    rw [← (prob.mul_left ((k : ℝ) + 1)).tsum_eq, ← moment.tsum_eq]
    apply (prob.mul_left ((k : ℝ) + 1)).summable.tsum_le_tsum _ moment.summable
    intro i; apply mul_le_mul_of_nonneg_right _ (p_nn ..); push_cast; linarith
  have hf := mass_mem z (k + 1); rw [← cut_id]; change F * (1 - F) ≤ z * F - A
  nlinarith only [mul_le_mul_of_nonneg_right l (sub_nonneg.mpr hf.2),
    mul_le_mul_of_nonneg_right r hf.1]

-- Multiply the lower-tail packing inequality by 1−F and the upper-tail one by F.
-- The weighted moments then combine to the single boundary atom via cut_id.
private lemma fine (z : ℝ≥0) (k : ℕ) {M : ℝ} (cap : ∀ i, p z i ≤ M) :
    mass z (k + 1) * (1 - mass z (k + 1)) ≤ 2 * M * (z * p z k) := by
  have hf := mass_mem z (k + 1)
  have l := mul_le_mul_of_nonneg_right (left_spread z k cap) (sub_nonneg.mpr hf.2)
  have r := mul_le_mul_of_nonneg_right (right_spread z (k + 1) cap) hf.1
  rw [← cut_id]; push_cast at r; nlinarith only [l, r]

-- Below the mode, successive atom masses increase. At and above the mode we can
-- bound the height using the effective lower bound in Stirling's formula.
private lemma peak_compare (z : ℝ≥0) {k m : ℕ} (km : k ≤ m) (mz : (m : ℝ) ≤ z) : p z k ≤ p z m := by
  induction m, km using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    push_cast at mz
    apply (ih (by linarith)).trans
    have inc := mul_le_mul_of_nonneg_right mz (p_nn z m)
    rw [← balance] at inc
    exact le_of_mul_le_mul_left inc (by positivity : 0 < (m : ℝ) + 1)

private lemma height (z : ℝ≥0) (m : ℕ) (hm : 0 < m) :
    p z m * Real.sqrt (2 * Real.pi * m) ≤ 1 := by
  have h : (0 : ℝ) < m := by exact_mod_cast hm
  have basic : (z : ℝ) / m ≤ Real.exp ((z : ℝ) / m - 1) := by
    linarith only [Real.add_one_le_exp ((z : ℝ) / m - 1)]
  have hp := pow_le_pow_left₀ (div_nonneg z.coe_nonneg h.le) basic m
  rw [div_pow, ← Real.exp_nat_mul,
    show (m : ℝ) * ((z : ℝ) / m - 1) = z - m by field_simp] at hp
  have e := mul_le_mul_of_nonneg_left ((div_le_iff₀ (pow_pos h m)).mp hp)
    (Real.exp_pos (-(z : ℝ))).le
  have shift : Real.exp (-(z : ℝ)) * (z : ℝ) ^ m ≤ ((m : ℝ) / Real.exp 1) ^ m := by
    refine e.trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add, show -(z : ℝ) + (z - m) = -(m : ℝ) by ring,
      Real.exp_neg, div_pow, ← Real.exp_nat_mul, mul_one, div_eq_inv_mul]
  have fac := (mul_le_mul_of_nonneg_left shift (Real.sqrt_nonneg _)).trans
    (Stirling.le_factorial_stirling m)
  rw [p, poissonProb, poissonMeasure_real_singleton]
  calc
    _ = (Real.sqrt (2 * Real.pi * m) * (Real.exp (-(z : ℝ)) * z ^ m)) / (m.factorial : ℝ) := by ring
    _ ≤ 1 := (div_le_one (by positivity)).mpr fac

private lemma mass_cap {z : ℝ≥0} (hz : 1 ≤ (z : ℝ)) (k : ℕ) : p z k ≤ 0.7 / Real.sqrt z := by
  let m := max k ⌊(z : ℝ)⌋₊
  have hm : 1 ≤ m := (show 1 ≤ ⌊(z : ℝ)⌋₊ from Nat.floor_pos.mpr hz).trans (le_max_right ..)
  have zpos : (0 : ℝ) < z := by linarith
  have hk : p z k ≤ p z m := by
    rcases le_total k ⌊(z : ℝ)⌋₊ with h | h
    · dsimp [m]; rw [max_eq_right h]; exact peak_compare z h (Nat.floor_le z.coe_nonneg)
    · simp [m, max_eq_left h]
  have zle : (z : ℝ) ≤ 2 * m := by
    have h₁ : (⌊(z : ℝ)⌋₊ : ℝ) ≤ m := by exact_mod_cast (le_max_right k ⌊(z : ℝ)⌋₊)
    have h₂ : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith [Nat.lt_floor_add_one (z : ℝ)]
  have hs : Real.sqrt z ≤ 0.7 * Real.sqrt (2 * Real.pi * m) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt z.coe_nonneg, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith only [zle, mul_le_mul_of_nonneg_right (Real.pi_gt_three.le) (Nat.cast_nonneg m)]
  apply (le_div_iff₀ (Real.sqrt_pos.mpr zpos)).mpr
  calc
    _ ≤ p z m * (0.7 * Real.sqrt (2 * Real.pi * m)) :=
      mul_le_mul hk hs (Real.sqrt_nonneg _) (p_nn ..)
    _ ≤ 0.7 := by linarith only [height z m hm]

private lemma amplitude {z : ℝ≥0} (hz : 0 < z) (h : ℕ → ℝ) (hh : ∀ i, h i ∈ Set.Icc (0 : ℝ) 1)
    (w : ℕ) : |sol z h w| ≤ min 1 (1.4 / Real.sqrt z) := by
  have zpos : (0 : ℝ) < z := hz
  cases w with
  | zero => simp only [sol, steinSol, abs_zero, le_min_iff]; constructor <;> positivity
  | succ k =>
    have pos := mul_pos zpos (p_pos hz k)
    have cov := sol_cov z hz h hh k
    have one : |sol z h (k + 1)| ≤ 1 := by
      apply le_of_mul_le_mul_left _ pos
      rw [mul_one]; exact cov.trans (coarse ..)
    refine le_min one ?_
    by_cases large : 1 ≤ (z : ℝ)
    · have small := cov.trans (fine z k (mass_cap large))
      have := le_of_mul_le_mul_left (small.trans_eq (mul_comm ..)) pos
      calc |sol z h (k + 1)| ≤ 2 * (0.7 / Real.sqrt z) := this
           _ = _ := by ring
    · apply one.trans ((le_div_iff₀ (Real.sqrt_pos.mpr zpos)).mpr ?_)
      have : Real.sqrt z ≤ 1 := by simpa using Real.sqrt_le_sqrt (le_of_not_ge large)
      linarith

private lemma prefix_deficit (z : ℝ≥0) (w : ℕ) :
    z * mass z w ≤ (w : ℝ) * (mass z (w + 1) - p z 0) := by
  rw [← first_succ, mass, first, sum_range_succ', sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero, add_sub_cancel_right, mul_sum]
  apply sum_le_sum; intro i hi
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast mem_range.mp hi : ((i + 1 : ℕ) : ℝ) ≤ w)
    (p_nn ..)

private lemma suffix_deficit (z : ℝ≥0) (w : ℕ) :
    (w : ℝ) * (1 - mass z (w + 1)) ≤ z * (1 - mass z w) := by
  obtain ⟨prob, moment⟩ := right_moments z (w + 1)
  rw [mul_sub (z : ℝ), mul_one, ← first_succ, ← moment.tsum_eq, ← (prob.mul_left (w : ℝ)).tsum_eq]
  apply (prob.mul_left (w : ℝ)).summable.tsum_le_tsum _ moment.summable
  intro i; apply mul_le_mul_of_nonneg_right _ (p_nn ..); push_cast; linarith

-- Expand the reverse difference f(w) − f(w+1), scaled by λ and both adjacent atom masses.
-- Its coefficient of h(w) is nonnegative and both tail coefficients are nonpositive.
private lemma difference {z : ℝ≥0} (hz : 0 < z) (h : ℕ → ℝ) (hh : ∀ i, h i ∈ Set.Icc (0 : ℝ) 1)
    (w : ℕ) : |sol z h (w + 1) - sol z h w| ≤ (1 - Real.exp (-(z : ℝ))) / z := by
  have zpos : 0 < (z : ℝ) := hz
  have atom : p z 0 = Real.exp (-(z : ℝ)) := by simp [p, poissonProb, poissonMeasure_real_singleton]
  rw [← atom]; apply (le_div_iff₀ zpos).mpr
  cases w with
  | zero =>
    have small := sol_cov z hz h hh 0
    rw [mass_succ, show mass z 0 = 0 by simp [mass], zero_add] at small
    change |sol z h 1 - 0| * z ≤ _
    rw [sub_zero]; apply le_of_mul_le_mul_left _ (p_pos hz 0); linarith only [small]
  | succ k =>
    let w := k + 1
    let F := mass z w
    let u := p z k
    let v := p z w
    let T := 1 - (F + v)
    let L := lower z h w
    let H := poissonMean z h
    let R := H - (L + h w * v)
    have bal : (w : ℝ) * v = z * u := by simpa [w, v, u] using balance z k
    have lo := prefix_deficit z w; rw [mass_succ z w] at lo
    have hi := suffix_deficit z w; rw [mass_succ z w] at hi
    change (z : ℝ) * F ≤ w * (F + v - p z 0) at lo
    change (w : ℝ) * T ≤ z * (1 - F) at hi
    have hp : 0 < u := p_pos hz k
    have hq : 0 < v := p_pos hz w
    have wp : (0 : ℝ) < w := by dsimp [w]; positivity
    have cmp : v * F ≤ u * (F + v - p z 0) := by
      apply le_of_mul_le_mul_left _ wp
      linear_combination (norm := ring_nf) u * lo + F * bal
      exact le_rfl
    have d : u * T - v * (1 - F) ≤ 0 := by
      apply sub_nonpos.mpr; apply le_of_mul_le_mul_left _ wp
      linear_combination (norm := ring_nf) u * hi - (1 - F) * bal
      exact le_rfl
    have e : v * F - u * (F + v) ≤ 0 := by
      nlinarith only [cmp, mul_nonneg hp.le (p_nn z 0)]
    let C := u * v * T + v * v * F
    have cap : C ≤ u * v * (1 - p z 0) := by
      have cmp' := mul_le_mul_of_nonneg_left cmp hq.le
      dsimp only [C, T]; linarith only [cmp']
    have hF := mass_mem z w
    have hT : 0 ≤ T := by
      simpa only [T, F, v, mass_succ] using sub_nonneg.mpr (mass_mem z (w + 1)).2
    have cpos : 0 ≤ C := add_nonneg (mul_nonneg (mul_nonneg hp.le hq.le) hT)
      (mul_nonneg (mul_nonneg hq.le hq.le) hF.1)
    have hL : L ∈ Set.Icc (0 : ℝ) F := (cut_bounds z h hh w).1
    have hR : R ∈ Set.Icc (0 : ℝ) T := by
      simpa only [R, H, L, v, T, F, lower_succ, mass_succ] using (cut_bounds z h hh (w + 1)).2
    let D := u * T - v * (1 - F)
    let E := v * F - u * (F + v)
    -- A constant test has zero jump. This also bounds the negative side by C.
    have const : D * F + E * T = -C := by dsimp only [C, D, E, T]; ring
    have eq : (u * v) * ((z : ℝ) * (sol z h w - sol z h (w + 1))) = C * h w + D * L + E * R := by
      have x : (z : ℝ) * u * sol z h w = F * H - L := sol_cut z hz h k
      have y := sol_cut z hz h w; rw [mass_succ z w, lower_succ z h w] at y
      change (z : ℝ) * v * sol z h (w + 1) = (F + v) * H - (L + h w * v) at y
      dsimp only [C, D, E, R, T]
      linear_combination v * x - u * y
    have abs : |C * h w + D * L + E * R| ≤ C := by
      apply abs_le.mpr; constructor
      · linarith only [const, mul_nonneg cpos (hh w).1, mul_le_mul_of_nonpos_left hL.2 d,
          mul_le_mul_of_nonpos_left hR.2 e]
      · nlinarith only [mul_le_mul_of_nonneg_left (hh w).2 cpos,
          mul_nonpos_of_nonpos_of_nonneg d hL.1,
          mul_nonpos_of_nonpos_of_nonneg e hR.1]
    have bound := abs.trans cap
    rw [← eq, abs_mul, abs_of_pos (mul_pos hp hq), abs_mul, abs_of_pos zpos] at bound
    rw [abs_sub_comm, mul_comm]
    exact le_of_mul_le_mul_left bound (mul_pos hp hq)


end SteinFactors

open SteinFactors

/-- **Stein-solution bounds.** For `λ > 0` and `h : ℕ → ℝ` with `0 ≤ h(w) ≤ 1` for every `w`,
the function `f = S(h - E h(Z))` satisfies `|f(w + 1) - f(w)| ≤ (1 - e^{-λ})/λ` and
`|f(w)| ≤ min 1 (1.4 λ^{-1/2})` for every `w ≥ 0`.

Source: Arratia, Goldstein and Gordon (1989), Lemma 1 (not read; unverified); Barbour and
Eagleson (1983), appendix (not read; unverified). Proof derived here. -/
public theorem steinSol_bounds (lam : ℝ≥0) (hlam : 0 < lam) (h : ℕ → ℝ)
    (hh : ∀ w, h w ∈ Set.Icc (0 : ℝ) 1) (w : ℕ) :
    |steinSol lam (fun v => h v - poissonMean lam h) (w + 1) -
        steinSol lam (fun v => h v - poissonMean lam h) w| ≤
          (1 - Real.exp (-(lam : ℝ))) / lam ∧
      |steinSol lam (fun v => h v - poissonMean lam h) w| ≤ min 1 (1.4 / Real.sqrt lam) :=
  ⟨difference hlam h hh w, amplitude hlam h hh w⟩

end WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted
