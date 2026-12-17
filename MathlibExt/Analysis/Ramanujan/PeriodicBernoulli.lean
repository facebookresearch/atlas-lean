/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.MellinTransform
public import MathlibExt.Analysis.Calculus.EulerMaclaurinFormula
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The periodic Bernoulli function

Facts about the periodic Bernoulli function `bernoulliKernel` shared by the Chapter 6, 7
and 8 entries of Ramanujan's notebooks: its characterization by periodicity and its values
on `[0, 1)`, the Euler–Maclaurin formula with it as the remainder kernel, its vanishing at `1`
for odd index, and the Mellin transform on `[1, ∞)` of its odd members, which gives the
analytic continuation of the power sums `∑ k ≤ n, k ^ r` in `r`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.PeriodicBernoulli

open scoped Nat Real BigOperators Interval Polynomial ContDiff
open Asymptotics Filter Finset Complex Topology MeasureTheory
open MetaMathlibExt (bernoulliKernel bernoulliKernel_continuous bernoulliKernel_norm_le)

noncomputable section

/-- A family `P` of `1`-periodic functions whose `p`-th member agrees on `[0, 1)` with the
Bernoulli polynomial `∑ j ≤ p, (p choose j) * b j * x ^ (p - j)`, where `b 1 = -1 / 2` and
`b j` is the Bernoulli number otherwise, has `p`-th member the periodic Bernoulli function
`bernoulliKernel p`. -/
theorem eq_bernoulliKernel_of_periodic
    (P : ℕ → ℝ → ℝ) (p : ℕ)
    (hper : ∀ (m : ℕ) (x : ℝ), P m (x + 1) = P m x)
    (hunit : ∀ x ∈ Set.Ico (0 : ℝ) 1, P p x =
      ∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℝ) *
        (if j = 1 then (-1 / 2 : ℝ) else (bernoulli j : ℝ)) * x ^ (p - j))
    (x : ℝ) :
    P p x = bernoulliKernel p x := by
  have hp : Function.Periodic (P p) 1 := hper p
  have hfract : P p (Int.fract x) = P p x := by
    rw [Int.fract]
    simpa only [mul_one] using hp.sub_int_mul_eq (Int.floor x)
  rw [← hfract, hunit (Int.fract x) ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩]
  exact (MetaMathlibExt.bernoulliFun_eq_sum p (Int.fract x)).symm

/-- **Euler–Maclaurin formula** with the periodic Bernoulli function: for integers `a < b`,
`1 ≤ p` and a function `f` of class `C^p` on `[a, b]`, the sum of `f` over the integers in
`[a, b]` is `∫ x in a..b, f x + (f a + f b) / 2` plus the Bernoulli corrections
`B_{2k} / (2k)! * (f^{(2k-1)} b - f^{(2k-1)} a)` for `1 ≤ k ≤ p / 2` plus the remainder
`(-1) ^ (p + 1) / p! * ∫ x in a..b, bernoulliKernel p x * f^{(p)} x`, where the derivatives
are taken within `[a, b]`. -/
theorem eulerMaclaurin_bernoulliKernel
    (a b : ℤ) (p : ℕ) (f : ℝ → ℝ) (hab : a < b) (hp : 1 ≤ p)
    (hdf : ContDiffOn ℝ (p : WithTop ℕ∞) f (Set.Icc (a : ℝ) (b : ℝ))) :
    ∑ n ∈ Finset.Icc a b, f (n : ℝ) =
      (∫ x in (a : ℝ)..(b : ℝ), f x) + (f a + f b) / 2 +
        (∑ k ∈ Finset.Icc 1 (p / 2),
          (bernoulli (2 * k) : ℝ) / (Nat.factorial (2 * k) : ℝ) *
            (iteratedDerivWithin (2 * k - 1) f (Set.Icc (a : ℝ) (b : ℝ)) b -
              iteratedDerivWithin (2 * k - 1) f (Set.Icc (a : ℝ) (b : ℝ)) a)) +
        ((-1 : ℝ) ^ (p + 1) / (Nat.factorial p : ℝ) *
          (∫ x in (a : ℝ)..(b : ℝ), bernoulliKernel p x *
            iteratedDerivWithin p f (Set.Icc (a : ℝ) (b : ℝ)) x)) := by
  obtain ⟨P, hper, hunit, hformula⟩ :=
    MetaMathlibExt.eulerMaclaurinFormula a b p f hab hp hdf
  simpa only [eq_bernoulliKernel_of_periodic P p hper hunit] using hformula

/-- The periodic Bernoulli function of odd index `2 * N + 1 ≥ 3` vanishes at `1`. -/
theorem bernoulliKernel_odd_one (N : ℕ) (hN : 0 < N) :
    bernoulliKernel (2 * N + 1) 1 = 0 := by
  have hodd : Odd (2 * N + 1) := ⟨N, by omega⟩
  have hgt : 1 < 2 * N + 1 := by omega
  simp [bernoulliKernel, bernoulliFun_eval_zero,
    bernoulli_eq_zero_of_odd hodd hgt]

/-- The periodic Bernoulli function of index `2 * N + 1` on `[1, ∞)`, extended by `0` below
`1`, as a complex-valued function. -/
noncomputable def mellinBase (N : ℕ) (x : ℝ) : ℂ :=
  if 1 ≤ x then (bernoulliKernel (2 * N + 1) x : ℂ) else 0

/-- For `0 < N`, `mellinBase N` is continuous. -/
theorem mellinBase_continuous (N : ℕ) (hN : 0 < N) :
    Continuous (mellinBase N) := by
  have hp : 2 * N + 1 ≠ 1 := by omega
  have hk : Continuous (fun x => (bernoulliKernel (2 * N + 1) x : ℂ)) :=
    Complex.continuous_ofReal.comp (bernoulliKernel_continuous hp)
  change Continuous (fun x : ℝ => if 1 ≤ x then
    (bernoulliKernel (2 * N + 1) x : ℂ) else 0)
  refine hk.if_le continuous_const continuous_const continuous_id ?_
  intro x hx
  have : x = 1 := by linarith
  subst x
  simp [bernoulliKernel_odd_one N hN]

/-- For `0 < N`, `mellinBase N` is locally integrable on `(0, ∞)`. -/
theorem mellinBase_locallyIntegrable (N : ℕ) (hN : 0 < N) :
    LocallyIntegrableOn (mellinBase N) (Set.Ioi 0) :=
  (mellinBase_continuous N hN).continuousOn.locallyIntegrableOn measurableSet_Ioi

/-- For `0 < N`, `mellinBase N` is bounded at infinity. -/
theorem mellinBase_isBigO_atTop (N : ℕ) (hN : 0 < N) :
    mellinBase N =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  obtain ⟨C, hC⟩ := bernoulliKernel_norm_le N hN
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simpa [mellinBase, hx] using hC x

/-- `mellinBase N` vanishes near `0`, so it is `O(x ^ (-b))` there for every `b`. -/
theorem mellinBase_isBigO_zero (N : ℕ) (b : ℝ) :
    mellinBase N =O[𝓝[>] 0] (fun x : ℝ => x ^ (-b)) := by
  refine isBigO_iff.mpr ⟨0, ?_⟩
  have he : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 :=
    Filter.Eventually.filter_mono inf_le_left (Iio_mem_nhds zero_lt_one)
  filter_upwards [he] with x hx
  simp [mellinBase, not_le.mpr hx]

/-- The Mellin transform of `mellinBase N` at `r - (2 * N + 1) + 1`, which is
`∫ x in (1, ∞), x ^ (r - (2 * N + 1)) * bernoulliKernel (2 * N + 1) x` for `0 < N`
(`mellinIntegral_eq_integral`). -/
noncomputable def mellinIntegral (N : ℕ) (r : ℂ) : ℂ :=
  mellin (mellinBase N) (r - (2 * N + 1 : ℕ) + 1)

/-- For `0 < N`, `mellinIntegral N` is complex differentiable at every `r` with
`re r < 2 * N`. -/
theorem mellinIntegral_differentiableAt
    (N : ℕ) (hN : 0 < N) (r : ℂ) (hu : r.re < 2 * N) :
    DifferentiableAt ℂ (mellinIntegral N) r := by
  let s : ℂ := r - (2 * N + 1 : ℕ) + 1
  have hs : s.re < 0 := by
    dsimp [s]
    norm_num [Nat.cast_add, Nat.cast_mul] at ⊢
    linarith
  have hm : DifferentiableAt ℂ (mellin (mellinBase N)) s :=
    mellin_differentiableAt_of_isBigO_rpow
      (mellinBase_locallyIntegrable N hN)
      (by simpa using mellinBase_isBigO_atTop N hN)
      hs
      (mellinBase_isBigO_zero N (s.re - 1))
      (by linarith)
  have hg : DifferentiableAt ℂ (fun z : ℂ => z - (2 * N + 1 : ℕ) + 1) r := by
    fun_prop
  unfold mellinIntegral
  convert hm.comp r hg using 1
  rfl

/-- For `0 < N`, `mellinIntegral N r` is
`∫ x in (1, ∞), x ^ (r - (2 * N + 1)) * bernoulliKernel (2 * N + 1) x`. -/
theorem mellinIntegral_eq_integral
    (N : ℕ) (hN : 0 < N) (r : ℂ) :
    mellinIntegral N r =
      ∫ x : ℝ in Set.Ioi 1,
        (x : ℂ) ^ (r - (2 * N + 1 : ℕ)) * (bernoulliKernel (2 * N + 1) x : ℂ) := by
  unfold mellinIntegral mellin
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Set.Ioi_subset_Ioi zero_le_one)]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    rw [show r - (2 * N + 1 : ℕ) + 1 - 1 = r - (2 * N + 1 : ℕ) by ring]
    simp [mellinBase, hx.le, smul_eq_mul]
  · intro x hx
    rcases lt_or_eq_of_le (le_of_not_gt hx.2) with hlt | rfl
    · simp [mellinBase, not_le.mpr hlt]
    · simp [mellinBase, bernoulliKernel_odd_one N hN]

/-- For `0 < N` and `re r < 2 * N`, the function
`x ↦ x ^ (r - (2 * N + 1)) * bernoulliKernel (2 * N + 1) x` is integrable on `(1, ∞)`. -/
theorem integrableOn_tail
    (N : ℕ) (hN : 0 < N) (r : ℂ) (hu : r.re < 2 * N) :
    IntegrableOn
      (fun x : ℝ => (x : ℂ) ^ (r - (2 * N + 1 : ℕ)) *
        (bernoulliKernel (2 * N + 1) x : ℂ)) (Set.Ioi 1) := by
  let s : ℂ := r - (2 * N + 1 : ℕ) + 1
  have hs : s.re < 0 := by
    dsimp [s]
    norm_num [Nat.cast_add, Nat.cast_mul] at ⊢
    linarith
  have hconv : MellinConvergent (mellinBase N) s :=
    mellinConvergent_of_isBigO_rpow
      (mellinBase_locallyIntegrable N hN)
      (by simpa using mellinBase_isBigO_atTop N hN) hs
      (mellinBase_isBigO_zero N (s.re - 1)) (by linarith)
  rw [MellinConvergent] at hconv
  refine (hconv.mono_set (Set.Ioi_subset_Ioi zero_le_one)).congr_fun ?_ measurableSet_Ioi
  intro x hx
  have hsr : s - 1 = r - (2 * N + 1 : ℕ) := by simp [s]
  rw [hsr]
  simp [mellinBase, hx.le, smul_eq_mul]

/-- `∑ k ∈ Icc 1 N, f k = ∑ j ∈ range N, f (j + 1)`. -/
theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M]
    (N : ℕ) (f : ℕ → M) :
    (∑ k ∈ Finset.Icc 1 N, f k) = ∑ j ∈ Finset.range N, f (j + 1) := by
  rw [eq_comm]
  apply Finset.sum_bij (fun j _ => j + 1)
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨k - 1, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro j hj
    rfl

end

end MathlibExt.Analysis.Ramanujan.PeriodicBernoulli
