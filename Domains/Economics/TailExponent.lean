/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The tail exponent equation has a unique positive root

For a finitely supported positive random variable with mean below one and some mass above
one, the moment function `φ(s) = ∑ i, w i * (a i) ^ s` takes the value `1` at exactly one
`μ > 0`, and that `μ` exceeds `1`. The proof evaluates `φ` at `0` and `1`, shows `φ` is
continuous and strictly convex (each summand is convex as an exponential of a linear
function, and a summand with positive weight and value above `1` is strictly so), finds a
point above `1` where `φ` exceeds `1` from the unboundedness of that summand, applies the
intermediate value theorem on `[1, M]`, and locates every positive root by strict convexity
with `0`.

## Main results

* `MathlibExt.Economics.TailExponentWanted.momentFn`: the finite-support moment function.
* `MathlibExt.Economics.TailExponentWanted.tailExponent_unique_positive_root`: the tail
  exponent equation has a unique positive root, above one.

## References

* J. Benhabib, A. Bisin and S. Zhu, "The distribution of wealth and fiscal policy in
  economies with finitely lived agents", Econometrica 79(1):123–157, 2011,
  https://doi.org/10.3982/ECTA8416 (version read: the typeset journal article): Section 3.1,
  the condition `𝔼[α ^ μ] = 1` for the tail exponent in the i.i.d. case after Theorem 1, and
  Appendix B, the proof of Theorem 1, parts (i) and (ii), with footnotes 57 and 58.
-/

namespace MathlibExt.Economics.TailExponentWanted

/-- Finite-support moment function `φ(s) = ∑ i, w i * (a i) ^ s`, with real powers
via `Real.rpow`. -/
noncomputable def momentFn (n : ℕ) (a w : Fin n → ℝ) (s : ℝ) : ℝ :=
  ∑ i, w i * Real.rpow (a i) s

/-- Each summand of `MathlibExt.Economics.TailExponentWanted.momentFn` is nonnegative for
nonnegative weights. -/
private theorem term_nonneg {n : ℕ} (a w : Fin n → ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hpos : ∀ i, 0 < a i) (s : ℝ) (i : Fin n) :
    0 ≤ w i * Real.rpow (a i) s :=
  mul_nonneg (hw_nonneg i) (Real.rpow_pos_of_pos (hpos i) s).le

/-- `φ(0) = 1`: every real power at `0` is `1`, so the sum is the weight sum. -/
private theorem momentFn_zero {n : ℕ} (a w : Fin n → ℝ)
    (hw_sum : ∑ i, w i = 1) : momentFn n a w 0 = 1 := by
  simpa only [momentFn, Real.rpow_eq_pow, Real.rpow_zero, mul_one] using hw_sum

/-- `φ(1)` is the mean `∑ i, w i * a i`. -/
private theorem momentFn_one {n : ℕ} (a w : Fin n → ℝ) :
    momentFn n a w 1 = ∑ i, w i * a i := by
  simp only [momentFn, Real.rpow_eq_pow, Real.rpow_one]

/-- `φ` is continuous: each real power is an exponential of a linear function. -/
private theorem momentFn_continuous {n : ℕ} (a w : Fin n → ℝ)
    (hpos : ∀ i, 0 < a i) : Continuous (momentFn n a w) := by
  have hterm : ∀ i : Fin n, Continuous fun s : ℝ => w i * Real.rpow (a i) s := by
    intro i
    have heq : ∀ s : ℝ, w i * Real.rpow (a i) s
        = w i * Real.exp (Real.log (a i) * s) := by
      intro s
      rw [Real.rpow_eq_pow, Real.rpow_def_of_pos (hpos i)]
    rw [funext heq]
    exact continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id'))
  have hsum := continuous_finsetSum Finset.univ (fun i _ => hterm i)
  exact hsum

/-- `φ` is strictly convex: each summand is convex, a summand with positive weight and value
above `1` is strictly convex, and that strict summand makes the sum strict. -/
private theorem momentFn_strictConvexOn {n : ℕ} (a w : Fin n → ℝ)
    (hpos : ∀ i, 0 < a i) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hgt : ∃ i, 0 < w i ∧ 1 < a i) :
    StrictConvexOn ℝ Set.univ (momentFn n a w) := by
  obtain ⟨i₀, hw₀, ha₀⟩ := hgt
  have hexp : ∀ (i : Fin n) (s : ℝ),
      Real.rpow (a i) s = Real.exp (Real.log (a i) * s) := by
    intro i s
    rw [Real.rpow_eq_pow, Real.rpow_def_of_pos (hpos i)]
  refine ⟨convex_univ, fun x _ y _ hxy u v hu hv huv => ?_⟩
  simp only [smul_eq_mul, momentFn, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have harg : Real.log (a i) * (u * x + v * y)
        = u * (Real.log (a i) * x) + v * (Real.log (a i) * y) := by ring
    have hconv := convexOn_exp.2 (x := Real.log (a i) * x) (y := Real.log (a i) * y)
      (Set.mem_univ _) (Set.mem_univ _) hu.le hv.le huv
    simp only [smul_eq_mul] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (hw_nonneg i)
    rw [mul_add] at hmul
    simp only [hexp, harg, mul_left_comm u (w i), mul_left_comm v (w i)]
    exact hmul
  · have hlog : Real.log (a i₀) ≠ 0 := ne_of_gt (Real.log_pos ha₀)
    have hne : Real.log (a i₀) * x ≠ Real.log (a i₀) * y := by
      intro hcon
      exact hxy (mul_left_cancel₀ hlog hcon)
    have harg : Real.log (a i₀) * (u * x + v * y)
        = u * (Real.log (a i₀) * x) + v * (Real.log (a i₀) * y) := by ring
    have hstrict := strictConvexOn_exp.2 (x := Real.log (a i₀) * x)
      (y := Real.log (a i₀) * y) (Set.mem_univ _) (Set.mem_univ _) hne hu hv huv
    simp only [smul_eq_mul] at hstrict
    have hmul := mul_lt_mul_of_pos_left hstrict hw₀
    rw [mul_add] at hmul
    simp only [hexp, harg, mul_left_comm u (w i₀), mul_left_comm v (w i₀)]
    exact hmul

/-- `φ` exceeds `1` somewhere above `1`: the summand above `1` is unbounded in the
exponent. -/
private theorem exists_gt_one {n : ℕ} (a w : Fin n → ℝ)
    (hpos : ∀ i, 0 < a i) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hgt : ∃ i, 0 < w i ∧ 1 < a i) :
    ∃ M : ℝ, 1 < M ∧ 1 < momentFn n a w M := by
  obtain ⟨i₀, hw₀, ha₀⟩ := hgt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 / w i₀) ha₀
  refine ⟨((N + 2 : ℕ) : ℝ), ?_, ?_⟩
  · have h2 : ((2 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_add_left 2 N)
    rw [Nat.cast_ofNat] at h2
    exact lt_of_lt_of_le one_lt_two h2
  · have hpow : (1 : ℝ) / w i₀ < (a i₀) ^ (N + 2) := by
      rw [pow_add]
      have h2 : (1 : ℝ) ≤ (a i₀) ^ 2 := one_le_pow₀ ha₀.le
      have hN' : (a i₀) ^ N ≤ (a i₀) ^ N * (a i₀) ^ 2 :=
        le_mul_of_one_le_right (pow_nonneg (hpos i₀).le N) h2
      exact lt_of_lt_of_le hN hN'
    have h1 : (1 : ℝ) < w i₀ * (a i₀) ^ (N + 2) := by
      have h := mul_lt_mul_of_pos_left hpow hw₀
      rw [mul_one_div_cancel (ne_of_gt hw₀)] at h
      exact h
    have hle : w i₀ * Real.rpow (a i₀) ((N + 2 : ℕ) : ℝ)
        ≤ momentFn n a w ((N + 2 : ℕ) : ℝ) := by
      have h := Finset.single_le_sum (s := Finset.univ)
        (fun i _ => term_nonneg a w hw_nonneg hpos ((N + 2 : ℕ) : ℝ) i)
        (Finset.mem_univ i₀)
      simpa only [momentFn] using h
    rw [Real.rpow_eq_pow, Real.rpow_natCast] at hle
    exact lt_of_lt_of_le h1 hle

/-- If `φ(0) = 1` and `φ(1) < 1`, then `φ` is below `1` on `(0, 1]`, by strict convexity
between `0` and `1`. -/
private theorem momentFn_lt_one_of_mem_Ioc {n : ℕ} (a w : Fin n → ℝ)
    (hφ : StrictConvexOn ℝ Set.univ (momentFn n a w))
    (h0 : momentFn n a w 0 = 1) (h1 : momentFn n a w 1 < 1)
    {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) : momentFn n a w s < 1 := by
  obtain ⟨hs0, hs1⟩ := hs
  rcases eq_or_lt_of_le hs1 with rfl | hs1'
  · exact h1
  · have hmem : s ∈ openSegment ℝ (0 : ℝ) 1 := by
      rw [openSegment_eq_Ioo zero_lt_one]
      exact ⟨hs0, hs1'⟩
    have hlt := hφ.lt_on_openSegment (Set.mem_univ 0) (Set.mem_univ 1)
      zero_ne_one hmem
    rw [h0, max_eq_left h1.le] at hlt
    exact hlt

/-- Between `0` and a positive root `μ`, that is for `0 < s < μ`, `φ` is below `1`, by
strict convexity with `φ(0) = 1`. -/
private theorem momentFn_lt_one_of_lt_of_root {n : ℕ} (a w : Fin n → ℝ)
    (hφ : StrictConvexOn ℝ Set.univ (momentFn n a w))
    (h0 : momentFn n a w 0 = 1)
    {μ s : ℝ} (hμ0 : 0 < μ) (hμ : momentFn n a w μ = 1)
    (hs0 : 0 < s) (hsμ : s < μ) : momentFn n a w s < 1 := by
  have hmem : s ∈ openSegment ℝ (0 : ℝ) μ := by
    rw [openSegment_eq_Ioo hμ0]
    exact ⟨hs0, hsμ⟩
  have hlt := hφ.lt_on_openSegment (Set.mem_univ 0) (Set.mem_univ μ)
    (ne_of_lt hμ0) hmem
  rw [h0, hμ, max_self] at hlt
  exact hlt

/-- If `φ(0) = 1`, then above a positive root `φ` is above `1`, by strict convexity on the
segment from `0`. -/
private theorem one_lt_momentFn_of_lt_of_root {n : ℕ} (a w : Fin n → ℝ)
    (hφ : StrictConvexOn ℝ Set.univ (momentFn n a w))
    (h0 : momentFn n a w 0 = 1)
    {μ s : ℝ} (hμ0 : 0 < μ) (hμ : momentFn n a w μ = 1)
    (hsμ : μ < s) : 1 < momentFn n a w s := by
  have hs0 : 0 < s := lt_trans hμ0 hsμ
  have hmem : μ ∈ openSegment ℝ (0 : ℝ) s := by
    rw [openSegment_eq_Ioo hs0]
    exact ⟨hμ0, hsμ⟩
  have hlt := hφ.lt_on_openSegment (Set.mem_univ 0) (Set.mem_univ s)
    (ne_of_lt hs0) hmem
  rw [h0, hμ, lt_max_iff] at hlt
  rcases hlt with h | h
  · exact absurd h (lt_irrefl _)
  · exact h

/-- **The tail exponent equation has a unique positive root, above one.**
Let `α` take the finitely many positive values `a i` with weights `w i` summing to one,
with mean below one and some positively weighted value above one. Put
`φ(s) = ∑ i, w i * (a i) ^ s`. Then there is exactly one `μ > 0` with `φ(μ) = 1`;
moreover that `μ` exceeds `1`.

Finite support is modelled by `Fin n`; the weights `w` with `∑ i, w i = 1` give the law
of `α`, so `∑ i, w i * a i` is `𝔼[α]` and `∃ i, 0 < w i ∧ 1 < a i` is `ℙ(α > 1) > 0`
for finite support.

Source: J. Benhabib, A. Bisin and S. Zhu, "The distribution of wealth and fiscal policy
in economies with finitely lived agents", Econometrica 79(1):123–157, 2011,
https://doi.org/10.3982/ECTA8416 (version read: the typeset journal article): Section 3.1,
the condition `𝔼[α ^ μ] = 1` for the tail exponent in the i.i.d. case after Theorem 1, and
Appendix B, the proof of Theorem 1, parts (i) and (ii), with footnotes 57 and 58. -/
public theorem tailExponent_unique_positive_root
    {n : ℕ} (a w : Fin n → ℝ)
    (hpos : ∀ i, 0 < a i)
    (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1)
    (hexp : ∑ i, w i * a i < 1)
    (hgt : ∃ i, 0 < w i ∧ 1 < a i) :
    (∃! μ, 0 < μ ∧ momentFn n a w μ = 1) ∧
    ∀ μ, 0 < μ → momentFn n a w μ = 1 → 1 < μ := by
  have h0 : momentFn n a w 0 = 1 := momentFn_zero a w hw_sum
  have h1 : momentFn n a w 1 < 1 := by
    rw [momentFn_one]
    exact hexp
  have hφ : StrictConvexOn ℝ Set.univ (momentFn n a w) :=
    momentFn_strictConvexOn a w hpos hw_nonneg hgt
  have hcont : Continuous (momentFn n a w) := momentFn_continuous a w hpos
  obtain ⟨M, hM1, hM⟩ := exists_gt_one a w hpos hw_nonneg hgt
  have hsub := intermediate_value_Ioo (le_of_lt hM1) hcont.continuousOn
  have hmem : (1:ℝ) ∈ Set.Ioo (momentFn n a w 1) (momentFn n a w M) := ⟨h1, hM⟩
  obtain ⟨μ, hμmem, hμeq⟩ := hsub hmem
  obtain ⟨hμ1, -⟩ := hμmem
  have hμ0 : 0 < μ := lt_trans zero_lt_one hμ1
  refine ⟨⟨μ, ⟨hμ0, hμeq⟩, fun μ' hμ' => ?_⟩, fun μ' hμ0' hμeq' => ?_⟩
  · obtain ⟨hμ0', hμeq'⟩ := hμ'
    rcases lt_trichotomy μ' μ with hlt | heq | hgt'
    · exfalso
      have hlt1 := momentFn_lt_one_of_lt_of_root a w hφ h0 hμ0 hμeq hμ0' hlt
      rw [hμeq'] at hlt1
      exact lt_irrefl _ hlt1
    · exact heq
    · exfalso
      have hgt1 := one_lt_momentFn_of_lt_of_root a w hφ h0 hμ0 hμeq hgt'
      rw [hμeq'] at hgt1
      exact lt_irrefl _ hgt1
  · rcases lt_or_ge 1 μ' with h | h
    · exact h
    · exfalso
      have hlt1 := momentFn_lt_one_of_mem_Ioc a w hφ h0 h1 ⟨hμ0', h⟩
      rw [hμeq'] at hlt1
      exact lt_irrefl _ hlt1

end MathlibExt.Economics.TailExponentWanted
