/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Seasonal growth and dispersal in the Klausmeier model

A jump of size `s * z` contributes the value at `x - s * z` to the density at `x`.
The measures below are the laws of `z`: taking `s = 1` gives the usual convolution;
using fixed laws and `s = √T` expresses the change of variables in equations (10a,b).
We absorb the constant factors in the kernel widths into these laws. Consequently their
second raw moments are `2` and `2d`, rather than `1` and `1`.
-/

@[expose] public section

namespace Klausmeier

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- The local plant and water reaction rates at densities `u,w` are `u²w − Bu` and
`A − u²w − w`, for rainfall `A` and mortality `B`. The polynomial is defined on all reals.

Sources:
- L. Eigentler and J. A. Sherratt, DOI: 10.1007/s00285-020-01530-w, equations (1), (7). -/
def reaction (A B u w : ℝ) : ℝ × ℝ := (u ^ 2 * w - B * u, A - u ^ 2 * w - w)

/-- One seasonal step convolves `u + C (u²w − Bu)` and `w + D (A − u²w − w)`
with the laws of the jumps `s z` for `z` distributed according to `μ` and `κ`, respectively.
Here `u,w` are spatial profiles and `x` is the receiving site. In the model `C,D > 0`, the
laws are probabilities, the plant law is even, and the water jump has nonpositive mean.
The integral formula itself also applies without those restrictions and uses the Lebesgue
integral convention (zero for a nonintegrable integrand).

Sources:
- L. Eigentler and J. A. Sherratt, DOI: 10.1007/s00285-020-01530-w, equations (5), (10). -/
def seasonStep (A B C D s : ℝ) (μ κ : Measure ℝ) (u w : ℝ → ℝ) (x : ℝ) : ℝ × ℝ :=
  (∫ z, u (x - s * z) + C * (reaction A B (u (x - s * z)) (w (x - s * z))).1 ∂μ,
   ∫ z, w (x - s * z) + D * (reaction A B (u (x - s * z)) (w (x - s * z))).2 ∂κ)

/-- The PDE residual at time `t` and position `x` subtracts the local reactions and the
transport terms `uₓₓ` and `ν wₓ + d wₓₓ` from the right time derivatives. Space increases
uphill. Fields are written time first; the right derivative includes the initial time.
Each `deriv` or right `derivWithin` is zero when its first derivative does not exist.
In `iteratedDeriv 2 f`, the second `deriv` differentiates the total function `deriv f`;
the result need not be zero where a classical second derivative of `f` does not exist.

Sources:
- L. Eigentler and J. A. Sherratt, DOI: 10.1007/s00285-020-01530-w, equations (1), (7). -/
def pdeResidual (A B ν d : ℝ) (u w : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ × ℝ :=
  (derivWithin (fun τ => u τ x) (Ici t) t - iteratedDeriv 2 (u t) x -
      (reaction A B (u t x) (w t x)).1,
   derivWithin (fun τ => w τ x) (Ici t) t - (ν * deriv (w t) x + d * iteratedDeriv 2 (w t) x) -
      (reaction A B (u t x) (w t x)).2)

/-- The difference residual is the future density minus the output of one growth/dispersal
step, divided by the step length `T` in each component. Both growth scales are `T` and the
jump scale is `√T`. At `T > 0` its zeros give precisely the seasonal recursion; division is
Lean's total real division. The sign between future value and update is that of (10a,b).

Sources:
- L. Eigentler and J. A. Sherratt, DOI: 10.1007/s00285-020-01530-w, equations (5), (8), (10). -/
def seasonResidual (A B T : ℝ) (μ κ : Measure ℝ) (u w : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ × ℝ :=
  let next := seasonStep A B T T (√T) μ κ (u t) (w t) x
  ((u (t + T) x - next.1) / T, (w (t + T) x - next.2) / T)

/-- For positive `T`, vanishing of the difference residual at `(t,x)` is equivalent to the
next pair of field values being exactly the seasonal update there, for any fields and laws.

Sources:
- L. Eigentler and J. A. Sherratt, DOI: 10.1007/s00285-020-01530-w, equations (5), (10). -/
theorem seasonResidual_eq_zero_iff {T : ℝ} (hT : 0 < T) (A B : ℝ) (μ κ : Measure ℝ)
    (u w : ℝ → ℝ → ℝ) (t x : ℝ) : seasonResidual A B T μ κ u w t x = 0 ↔
      (u (t + T) x, w (t + T) x) = seasonStep A B T T (√T) μ κ (u t) (w t) x := by
  simp [seasonResidual, Prod.ext_iff, div_eq_zero_iff, hT.ne', sub_eq_zero]

/-- A constant pair `(u,w)` is a fixed point of one season exactly when both reactions vanish.

The growth scales `C,D` are positive.
Both jump laws `μ,κ` are probabilities; the jump scale `s` and the site `x` are arbitrary.

Sources:
- L. Eigentler and J. A. Sherratt, DOI: 10.1007/s00285-020-01530-w, start of Section 3. -/
theorem uniform_fixed_iff_reaction {C D : ℝ} (hC : 0 < C) (hD : 0 < D) (A B s : ℝ)
    (μ κ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure κ] (u w x : ℝ) :
    seasonStep A B C D s μ κ (fun _ => u) (fun _ => w) x = (u, w) ↔ reaction A B u w = 0 := by
  simp [seasonStep, Prod.ext_iff, hC.ne', hD.ne']

/-- For probability jump laws, positive growth scales `C,D`, and any spatial scale and site,
a constant pair is fixed by one season exactly when the constant fields have zero PDE residual.
Neither dispersal widths nor flow and diffusion coefficients affect this equivalence.

Sources:
- L. Eigentler and J. A. Sherratt, DOI: 10.1007/s00285-020-01530-w, start of Section 3. -/
theorem uniform_fixed_iff_pde {C D : ℝ} (hC : 0 < C) (hD : 0 < D) (A B ν d s : ℝ)
    (μ κ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure κ] (u w t x : ℝ) :
    seasonStep A B C D s μ κ (fun _ => u) (fun _ => w) x = (u, w) ↔
      pdeResidual A B ν d (fun _ _ => u) (fun _ _ => w) t x = 0 := by
  simp [seasonStep, pdeResidual, Prod.ext_iff, hC.ne', hD.ne', iteratedDeriv_succ]

/-- For positive rainfall `A` and mortality `B`, the two local reactions vanish exactly at
the desert `(0, A)` and, when `2B ≤ A`, the following vegetated equilibria. With
`q = √(A² - 4B²)`, the pairs `(u, w)` are `((A + q)/(2B), (A - q)/2)` and
`((A - q)/(2B), (A + q)/2)`. They coincide at `A = 2B`. No restriction on `u,w` is needed.

Sources:
- L. Eigentler and J. A. Sherratt, DOI: 10.1007/s00285-020-01530-w, start of Section 3;
  the coincident root at equality follows from the same quadratic. -/
theorem reaction_eq_zero_iff {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (u w : ℝ) :
    reaction A B u w = 0 ↔ (u = 0 ∧ w = A) ∨ (2 * B ≤ A ∧
      ((u = (A + √(A ^ 2 - 4 * B ^ 2)) / (2 * B) ∧ w = (A - √(A ^ 2 - 4 * B ^ 2)) / 2) ∨
       (u = (A - √(A ^ 2 - 4 * B ^ 2)) / (2 * B) ∧ w = (A + √(A ^ 2 - 4 * B ^ 2)) / 2))) := by
  let q := √(A ^ 2 - 4 * B ^ 2)
  have roots (h : 2 * B ≤ A) : B * (u * u) + (-A) * u + B = 0 ↔
      u = (A + q) / (2 * B) ∨ u = (A - q) / (2 * B) := by
    have hd : 0 ≤ A ^ 2 - 4 * B ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ A + 2 * B)]
    have hs : discrim B (-A) B = q * q := by
      dsimp [q, discrim]
      nlinarith [Real.sq_sqrt hd]
    simpa only [neg_neg] using quadratic_eq_zero_iff hB.ne' hs u
  change _ ↔ (u = 0 ∧ w = A) ∨ 2 * B ≤ A ∧
    ((u = (A + q) / (2 * B) ∧ w = (A - q) / 2) ∨ (u = (A - q) / (2 * B) ∧ w = (A + q) / 2))
  simp only [reaction, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  constructor
  · rintro ⟨hu, hw⟩
    have hf : u * (u * w - B) = 0 := by nlinarith only [hu]
    rcases mul_eq_zero.mp hf with h | h
    · exact Or.inl ⟨h, by rw [h] at hw; nlinarith⟩
    · have hw' : w = A - B * u := by linarith
      have he : B * (u * u) + -A * u + B = 0 := by rw [hw'] at h; nlinarith
      have hd := discrim_eq_sq_of_quadratic_eq_zero he
      have hh : 2 * B ≤ A := by
        by_contra! hn
        dsimp [discrim] at hd
        nlinarith [sq_nonneg (2 * B * u + -A),
          mul_pos (sub_pos.mpr hn) (by linarith : 0 < 2 * B + A)]
      refine Or.inr ⟨hh, ?_⟩
      rcases (roots hh).mp he with h | h
      · left
        exact ⟨h, by have := (eq_div_iff (by positivity : 2 * B ≠ 0)).mp h; linarith⟩
      · right
        exact ⟨h, by have := (eq_div_iff (by positivity : 2 * B ≠ 0)).mp h; linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hh, hr⟩)
    · simp
    · have he := (roots hh).mpr (hr.imp And.left And.left)
      have hw' : w = A - B * u := by
        rcases hr with ⟨hu, hw⟩ | ⟨hu, hw⟩ <;> rw [hu, hw] <;> field_simp <;> ring
      have hp : u * w = B := by rw [hw']; nlinarith
      constructor <;> nlinarith [congrArg (u * ·) hp]

private def quadraticPart (f : ℝ → ℝ) (x s z : ℝ) : ℝ :=
  f x + (-s * deriv f x) * z + (s ^ 2 * iteratedDeriv 2 f x / 2) * z ^ 2

private theorem taylor_bound {f : ℝ → ℝ} (hf : f.HasTemperateGrowth) (x : ℝ) :
    ∃ (k : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℝ,
      |f (x - s * z) - quadraticPart f x s z| ≤
        s ^ 3 * K * (1 + |z|) ^ k := by
  obtain ⟨k, C, hC, hder⟩ := hf.norm_iteratedFDeriv_le_uniform 3
  refine ⟨k + 3, C * (1 + |x|) ^ k, by positivity, ?_⟩
  intro s hs z
  have hs0 := hs.1
  have hs1 := hs.2
  by_cases he : x = x - s * z
  · have hz : s * z = 0 := by linarith
    rcases mul_eq_zero.mp hz with rfl | rfl
    · simp [quadraticPart]
    · have hz₀ : f (x - s * 0) - quadraticPart f x s 0 = 0 := by simp [quadraticPart]
      rw [hz₀, abs_zero]
      positivity
  obtain ⟨y, hy, ht⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) he
    (hf.1.of_le (by norm_num) |>.contDiffOn)
  let I := uIcc x (x - s * z)
  have hdiff (i : ℕ) : iteratedDerivWithin i f I x = iteratedDeriv i f x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc he)
      (hf.1.of_le (by exact_mod_cast (show (i : ℕ∞) ≤ ⊤ from le_top)) |>.contDiffAt) left_mem_uIcc
  have hpoly : taylorWithinEval f 2 I x (x - s * z) = quadraticPart f x s z := by
    rw [show 2 = 1 + 1 by rfl, taylorWithinEval_succ, show 1 = 0 + 1 by rfl, taylorWithinEval_succ]
    simp [hdiff, quadraticPart, smul_eq_mul, iteratedDeriv_one]
    ring
  rw [hpoly] at ht
  have hz : |x - s * z| ≤ |x| + |z| := calc
    _ ≤ |x| + |s * z| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg hs0]
      exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg z) hs1)
  have hxy : |y| ≤ |x| + |z| := abs_le.mpr ⟨
    (le_min (by linarith [neg_abs_le x, abs_nonneg z]) (abs_le.mp hz).1).trans hy.1.le,
    hy.2.le.trans (max_le (by linarith [le_abs_self x, abs_nonneg z]) (abs_le.mp hz).2)⟩
  have hbase : 1 + |y| ≤ (1 + |x|) * (1 + |z|) := by
    nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg z)]
  have hh : |iteratedDeriv 3 f y| ≤ C * ((1 + |x|) * (1 + |z|)) ^ k := calc
    _ ≤ C * (1 + |y|) ^ k := by
      simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using hder 3 le_rfl y
    _ ≤ _ := by gcongr
  rw [ht]
  have harg : x - s * z - x = -(s * z) := by ring
  rw [harg]
  norm_num [abs_div, abs_mul, abs_pow, abs_of_nonneg hs0, Nat.factorial]
  calc
    _ ≤ C * ((1 + |x|) * (1 + |z|)) ^ k * (s * |z|) ^ 3 := by
      have hpos : 0 ≤ |iteratedDeriv 3 f y| * (s * |z|) ^ 3 := by positivity
      calc
        _ ≤ |iteratedDeriv 3 f y| * (s * |z|) ^ 3 := by linarith
        _ ≤ _ := by gcongr
    _ ≤ C * ((1 + |x|) * (1 + |z|)) ^ k * (s * (1 + |z|)) ^ 3 := by gcongr; linarith
    _ = _ := by rw [pow_add, mul_pow, mul_pow]; ring

private def avg (μ : Measure ℝ) (s : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ z, f (x - s * z) ∂μ

private def approx (μ : Measure ℝ) (s : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  f x + (-s * deriv f x) * (∫ z, z ∂μ) + (s ^ 2 * iteratedDeriv 2 f x / 2) * (∫ z, z ^ 2 ∂μ)

private theorem avg_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hm : ∀ k : ℕ, Integrable (fun z : ℝ => (1 + |z|) ^ k) μ)
    {f : ℝ → ℝ} (hf : f.HasTemperateGrowth) (x : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      Integrable (fun z => f (x - s * z)) μ ∧ |avg μ s f x - approx μ s f x| ≤ s ^ 3 * K := by
  obtain ⟨k, C, hC, hb⟩ := taylor_bound hf x
  refine ⟨C * ∫ z : ℝ, (1 + |z|) ^ k ∂μ, mul_nonneg hC (integral_nonneg fun _ => by positivity), ?_⟩
  intro s hs
  have hs0 := hs.1
  have hz (n : ℕ) : Integrable (fun z : ℝ => z ^ n) μ := (hm n).mono' (by fun_prop)
    (ae_of_all _ fun z => by rw [norm_pow, Real.norm_eq_abs]; gcongr; linarith)
  have h1 : Integrable (fun z : ℝ => z) μ := by simpa using hz 1
  let q := quadraticPart f x s
  have hl : Integrable (fun z : ℝ => (-s * deriv f x) * z) μ := h1.const_mul _
  have hq₂ : Integrable (fun z : ℝ => (s ^ 2 * iteratedDeriv 2 f x / 2) * z ^ 2) μ :=
    (hz 2).const_mul _
  have hl₀ : Integrable (fun z : ℝ => f x + (-s * deriv f x) * z) μ :=
    (integrable_const _).add hl
  have hq : Integrable q μ := hl₀.add hq₂
  have hIq : ∫ z, q z ∂μ = approx μ s f x := by
    dsimp [q, quadraticPart, approx]
    rw [integral_add hl₀ hq₂, integral_add (integrable_const _) hl,
      integral_const_mul (-s * deriv f x) (fun z : ℝ => z),
      integral_const_mul (s ^ 2 * iteratedDeriv 2 f x / 2) (fun z : ℝ => z ^ 2)]
    simp
  let e := fun z => f (x - s * z) - q z
  have hmeas : AEStronglyMeasurable e μ := by
    have hc := hf.1.continuous
    dsimp [e, q, quadraticPart]; fun_prop
  have hbound : ∀ᵐ z ∂μ, ‖e z‖ ≤ s ^ 3 * C * (1 + |z|) ^ k := ae_of_all _ (hb s hs)
  have he := ((hm k).const_mul (s ^ 3 * C)).mono' hmeas hbound
  have hfi : Integrable (fun z => f (x - s * z)) μ := by
    have hsum : Integrable (fun z => (f (x - s * z) - q z) + q z) μ := he.add hq
    simpa only [sub_add_cancel] using hsum
  refine ⟨hfi, ?_⟩
  have h := norm_integral_le_of_norm_le ((hm k).const_mul (s ^ 3 * C)) hbound
  dsimp [e] at h
  rw [integral_sub hfi hq, hIq, integral_const_mul] at h
  simpa only [avg, mul_assoc] using h

private theorem small_step : ∀ᶠ T : ℝ in 𝓝[>] 0, T < 1 :=
  mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)

private theorem avg_asymptotic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hm : ∀ k : ℕ, Integrable (fun z : ℝ => (1 + |z|) ^ k) μ)
    {f : ℝ → ℝ} (hf : f.HasTemperateGrowth) (x : ℝ) :
    Tendsto (fun T => (avg μ (√T) f x - approx μ (√T) f x) / T) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := avg_bound μ hm hf x
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hlim : Tendsto (fun T : ℝ => √T * K) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using hsqrt.mul_const K
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin, small_step] with T hT hT1
  have ht : 0 < T := hT
  have hs : √T ∈ Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, by
    simpa using Real.sqrt_le_sqrt (le_of_lt (show T < 1 from hT1))⟩
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
  calc
    _ ≤ _ := (hK (√T) hs).2
    _ = √T * K * (√T) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt ht.le]

private theorem avg_tendsto (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hm : ∀ k : ℕ, Integrable (fun z : ℝ => (1 + |z|) ^ k) μ)
    {f : ℝ → ℝ} (hf : f.HasTemperateGrowth) (x : ℝ) :
    Tendsto (fun T => avg μ (√T) f x) (𝓝[>] 0) (𝓝 (f x)) := by
  have hA : Continuous (fun T => approx μ (√T) f x) := by unfold approx; fun_prop
  have h0 : approx μ (√0) f x = f x := by simp [approx]
  have h := ((avg_asymptotic μ hm hf x).mul (tendsto_id.mono_left nhdsWithin_le_nhds)).add
    (hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [zero_mul, zero_add, h0] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with T hT
  exact div_mul_cancel₀ _ (ne_of_gt (show 0 < T from hT)) ▸ sub_add_cancel _ _

private theorem time_slope {v : ℝ → ℝ} {t : ℝ} (hv : DifferentiableWithinAt ℝ v (Ici t) t) :
    Tendsto (fun T => (v (t + T) - v t) / T) (𝓝[>] 0) (𝓝 (derivWithin v (Ici t) t)) := by
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t by simp)).mp
    (hv.hasDerivWithinAt.mono Ioi_subset_Ici_self)
  have ha : Tendsto (fun T : ℝ => t + T) (𝓝[>] 0) (𝓝[>] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun T : ℝ => t + T) := by fun_prop
      simpa only [add_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with T hT using lt_add_of_pos_right _ hT
  simpa [Function.comp_def, slope_def_module, smul_eq_mul, div_eq_inv_mul] using hs.comp ha

private theorem component_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hm : ∀ k : ℕ, Integrable (fun z : ℝ => (1 + |z|) ^ k) μ)
    (b : ℝ → ℝ) (d : ℝ) (h₁ : ∀ᶠ T : ℝ in 𝓝[>] 0, √T * (∫ z, z ∂μ) = -b T * T)
    (h₂ : (∫ z, z ^ 2 ∂μ) = 2 * d) {f r v : ℝ → ℝ} (hf : f.HasTemperateGrowth)
    (hr : r.HasTemperateGrowth) (x t : ℝ) (hv : DifferentiableWithinAt ℝ v (Ici t) t)
    (hx : v t = f x) : Tendsto (fun T : ℝ =>
      derivWithin v (Ici t) t - (b T * deriv f x + d * iteratedDeriv 2 f x) - r x -
      (v (t + T) - ∫ z, f (x - √T * z) + T * r (x - √T * z) ∂μ) / T) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_, _, hi⟩ := avg_bound μ hm hf x
  obtain ⟨_, _, hj⟩ := avg_bound μ hm hr x
  have hh := ((tendsto_const_nhds (x := derivWithin v (Ici t) t)).sub (time_slope hv)).add
    (avg_asymptotic μ hm hf x) |>.add ((avg_tendsto μ hm hr x).sub_const (r x))
  simp only [sub_self, add_zero] at hh
  apply hh.congr'
  filter_upwards [h₁, self_mem_nhdsWithin, small_step] with T hmean hT hsmall
  have ht : 0 < T := hT
  have hs : √T ∈ Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, by
    simpa using Real.sqrt_le_sqrt (le_of_lt (show T < 1 from hsmall))⟩
  have he : approx μ (√T) f x = f x + T * (b T * deriv f x + d * iteratedDeriv 2 f x) := by
    unfold approx
    rw [Real.sq_sqrt ht.le, h₂]
    linear_combination -(deriv f x) * hmean
  rw [integral_add (hi _ hs).1 ((hj _ hs).1.const_mul T), integral_const_mul, hx, he]
  unfold avg
  field_simp [ht.ne']
  ring

/-- Equation-level consistency: at a site `x` and time `t`, the PDE residual minus the
seasonal residual tends to zero as `T → 0⁺` (not a convergence theorem for solutions).

The jump laws `μ` (plants) and `κ` (water) are fixed probabilities, rescaled by `√T`.
Every polynomial absolute moment of each law is finite.
The unscaled plant mean is zero and its second raw moment is `2`.
The unscaled water second raw moment is `2d`.
The rescaled water mean is `−ν(T) T` for all sufficiently small positive `T`.
The spatial slices of both fields at `t` are smooth with polynomially bounded derivatives.
The time traces of both fields at `x` are differentiable from the right at `t`.

Only these moments, not symmetry or exponential tails, are needed. Allowing the slope to
vary retains the signed drift in the residual comparison; the test fields need not be positive.
Fixed profiles and polynomial growth control the integrated Taylor remainder.

Sources:
- L. Eigentler and J. A. Sherratt, DOI: 10.1007/s00285-020-01530-w, Proposition 1 and
  equations (6), (7), (10)–(12). The fixed-profile, polynomial-growth formulation is derived here.
-/
theorem residual_consistency (A B d : ℝ) (ν : ℝ → ℝ) (μ κ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]
    (hμ : ∀ k : ℕ, Integrable (fun z : ℝ => (1 + |z|) ^ k) μ)
    (hκ : ∀ k : ℕ, Integrable (fun z : ℝ => (1 + |z|) ^ k) κ)
    (hp : (∫ z, z ∂μ) = 0) (hp₂ : (∫ z, z ^ 2 ∂μ) = 2)
    (hw : ∀ᶠ T : ℝ in 𝓝[>] 0, √T * (∫ z, z ∂κ) = -ν T * T)
    (hw₂ : (∫ z, z ^ 2 ∂κ) = 2 * d) (u w : ℝ → ℝ → ℝ) (t x : ℝ)
    (hu : (u t).HasTemperateGrowth) (hv : (w t).HasTemperateGrowth)
    (htu : DifferentiableWithinAt ℝ (fun τ => u τ x) (Ici t) t)
    (htw : DifferentiableWithinAt ℝ (fun τ => w τ x) (Ici t) t) :
    Tendsto (fun T => pdeResidual A B (ν T) d u w t x - seasonResidual A B T μ κ u w t x)
      (𝓝[>] 0) (𝓝 0) := by
  have hr₁ : (fun y => (reaction A B (u t y) (w t y)).1).HasTemperateGrowth := by
    unfold reaction; dsimp only; fun_prop
  have hr₂ : (fun y => (reaction A B (u t y) (w t y)).2).HasTemperateGrowth := by
    unfold reaction; dsimp only; fun_prop
  have h₁ := component_limit μ hμ (fun _ => 0) 1 (by simp [hp]) (by simpa using hp₂)
    hu hr₁ x t htu rfl
  have h₂ := component_limit κ hκ ν d hw hw₂ hv hr₂ x t htw rfl
  change Tendsto _ _ (𝓝 ((0 : ℝ), (0 : ℝ)))
  simpa [pdeResidual, seasonResidual, seasonStep] using h₁.prodMk_nhds h₂

end

end Klausmeier
