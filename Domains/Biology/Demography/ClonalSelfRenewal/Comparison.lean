/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Demography.ClonalSelfRenewal.Model
public import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exponential separation and finite-clone concentration -/

open Filter MeasureTheory Set
open scoped Topology

@[expose] public section

namespace Domains.Biology.Demography.ClonalSelfRenewal

private theorem signal_bounds {R : Rates} (hR : R.Valid) {m M : ℝ} (hm : 0 ≤ m)
    (hM : m ≤ M) : signal R M ≤ signal R m ∧ signal R m ≤ 1 := by
  have hden : 0 < 1 + R.K * m := by linarith [mul_nonneg hR.2.2.le hm]
  have hle : 1 + R.K * m ≤ 1 + R.K * M :=
    add_le_add_right (mul_le_mul_of_nonneg_left hM hR.2.2.le) 1
  unfold signal
  exact ⟨div_le_div_of_nonneg_left zero_le_one hden hle,
    (div_le_iff₀ hden).2 (by linarith [mul_nonneg hR.2.2.le hm])⟩

/-- Uniform control of the mature population bounds the common clock between two positive
linear clocks. The upper bound uses only nonnegativity of the mature-cell mass.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, equation (13), bound (12) and Lemma 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

These inequalities follow by integrating the pointwise reciprocal bounds. -/
theorem clock_bounds {R : Rates} (hR : R.Valid) (m : ℝ → ℝ) (M : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn m (Icc 0 t)) (hm : ∀ s ∈ Icc 0 t, 0 ≤ m s ∧ m s ≤ M) :
    2 * R.p * signal R M * t ≤ clock R m t ∧ clock R m t ≤ 2 * R.p * t := by
  have hp : 0 ≤ 2 * R.p := mul_nonneg (by norm_num) hR.1.le
  have hd : ∀ s ∈ Icc 0 t, 1 + R.K * m s ≠ 0 := by
    intro s hs
    exact (show 0 < 1 + R.K * m s by linarith [mul_nonneg hR.2.2.le (hm s hs).1]).ne'
  have hf : ContinuousOn (fun s => 2 * R.p * signal R (m s)) (Icc 0 t) := by
    unfold signal
    exact continuousOn_const.mul (continuousOn_const.div
      (continuousOn_const.add (continuousOn_const.mul hc)) hd)
  have hi : IntervalIntegrable (fun s => 2 * R.p * signal R (m s)) volume 0 t :=
    hf.intervalIntegrable_of_Icc ht
  have h₁ := intervalIntegral.integral_mono_on ht (intervalIntegrable_const) hi
    (fun s hs => mul_le_mul_of_nonneg_left (signal_bounds hR (hm s hs).1 (hm s hs).2).1 hp)
  have h₂ := intervalIntegral.integral_mono_on ht hi (intervalIntegrable_const)
    (fun s hs => mul_le_of_le_one_right hp (signal_bounds hR (hm s hs).1 (hm s hs).2).2)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- A uniformly bounded mature-cell mass cannot stop the common clock: it tends to
infinity in physical time. Thus a finite-clone clock-time limit also holds in real time.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, bound (12) and Lemma 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

This is derived from the positive linear lower bound on the clock. -/
theorem clock_tendsto_atTop {R : Rates} (hR : R.Valid) (m : ℝ → ℝ) (M : ℝ)
    (hc : ContinuousOn m (Ici 0)) (hm : ∀ t ≥ 0, 0 ≤ m t ∧ m t ≤ M) :
    Tendsto (clock R m) atTop atTop := by
  have hM : 0 ≤ M := (hm 0 le_rfl).1.trans (hm 0 le_rfl).2
  have hd : 0 < 1 + R.K * M := by linarith [mul_nonneg hR.2.2.le hM]
  let c := 2 * R.p * signal R M
  have hp : 0 < c := mul_pos (mul_pos (by norm_num) hR.1) (div_pos one_pos hd)
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (max 0 (b / c))] with t ht
  have ht₀ : 0 ≤ t := (le_max_left _ _).trans ht
  have hbt : b ≤ c * t := by
    have h := (div_le_iff₀ hp).mp ((le_max_right 0 (b / c)).trans ht)
    simpa [mul_comm] using h
  exact hbt.trans (clock_bounds hR m M ht₀ (hc.mono fun _ hs => hs.1)
    (fun s hs => hm s hs.1)).1

/-- The clone ratio cancels the common `-p*t` contribution. The only elapsed time that
appears in the ratio is the accumulated common clock.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, Lemma 2 and Corollary 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

The identity follows by division of the two solutions in equation (13). -/
theorem dividing_ratio (R : Rates) (a b f g A t : ℝ) :
    dividing R a f A t / dividing R b g A t = f / g * Real.exp ((a - b) * A) := by
  unfold dividing
  rw [mul_div_mul_comm, ← Real.exp_sub]
  congr 2
  ring

/-- Clones with equal self-renewal preserve their initial dividing-cell ratio exactly.
The denominator remains positive if its initial value is positive. The numerator is
positive only if its own initial value is positive; an absent clone stays absent.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, Corollary 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

This specializes the two-clone exponential ratio to a zero trait gap. -/
theorem dividing_ratio_tied (R : Rates) (a f g A t : ℝ) :
    dividing R a f A t / dividing R a g A t = f / g := by
  simp [dividing_ratio]

/-- A lower renewal fraction gives a quantitative exponential disadvantage relative to a
higher one. This is a comparative bound, not an assertion that the faster clone grows.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, Lemma 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

The estimate uses the clock's lower bound; because the trait gap is negative, the
inequality reverses when multiplying by the gap. -/
theorem dividing_ratio_bound (R : Rates) {a b f g A c t : ℝ} (hab : a ≤ b) (hf : 0 ≤ f)
    (hg : 0 < g) (hA : c * t ≤ A) :
    dividing R a f A t / dividing R b g A t ≤ f / g * Real.exp ((a - b) * (c * t)) := by
  rw [dividing_ratio]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hA (sub_nonpos.mpr hab))) (div_nonneg hf hg.le)

/-- The relative exponential bound holds for almost every pair of traits in an actual
density solution, with the exact time scale fixed by a uniform upper bound on mature mass.
The initial denominator is nonzero almost everywhere.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, bound (12) and Lemma 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

This combines the integral formula and clock bound before comparing the two traits. -/
theorem solution_ratio_bound {R : Rates} (hR : R.Valid) {H : Habitat} {a f g : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (hf : InitialDensity H f) (huv : IsSolution R H a f g u v)
    {M : ℝ} (hM : ∀ t ≥ 0, mass H (v t) ≤ M) :
    ∀ᵐ x ∂volume.restrict H.region, ∀ᵐ y ∂volume.restrict H.region,
      a x ≤ a y → ∀ t ≥ 0,
        u t x / u t y ≤ f x / f y * Real.exp ((a x - a y) * (2 * R.p * signal R M * t)) := by
  filter_upwards [huv.integral_equations, hf.2] with x hx hfx
  filter_upwards [huv.integral_equations, hf.2] with y hy hfy
  intro hxy t ht
  rw [(hx t ht).1, (hy t ht).1]
  apply dividing_ratio_bound R hxy hfx.le hfy
  have hsub : Icc (0 : ℝ) t ⊆ Ici 0 := fun _ hs => hs.1
  apply (clock_bounds hR _ M ht (huv.continuous_mass.mono hsub) ?_).1
  intro s hs
  refine ⟨?_, hM s hs.1⟩
  apply integral_nonneg_of_ae
  filter_upwards [(huv.profiles s hs.1).2] with z hz
  exact hz.2

/-- At a strictly subcritical renewal fraction, the dividing density has an absolute
exponential upper bound. At the critical fraction `1/2` the exponent from this bound is
zero; it does not supply the erroneous uniform exponential extinction at equality.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, Theorem 1(iii) and equation (13)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

The bound drops the inhibition from the clock using nonnegative mature mass. -/
theorem dividing_subcritical_bound (R : Rates) {a f A t : ℝ} (ha : 0 ≤ a) (hf : 0 ≤ f)
    (hA : A ≤ 2 * R.p * t) : dividing R a f A t ≤ f * Real.exp ((2 * a - 1) * R.p * t) := by
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hf
  have h := mul_le_mul_of_nonneg_left hA ha
  nlinarith

/-- A finite clone's initial mass multiplied by its selection factor, after removing the
same exponential from every clone, using a reference trait `A`.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, equation (13) and Corollary 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

This is the finite-atomic version of dividing-cell selection. -/
noncomputable def relativeWeight (a f A τ : ℝ) : ℝ := f * Real.exp ((a - A) * τ)

/-- Removing the shared exponential with the chosen reference trait leaves exactly
`relativeWeight`. This keeps the normalization independent of any common growth term.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, equation (13) and Corollary 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

The factorization is derived using addition of exponential arguments. -/
theorem dividing_factor (R : Rates) (a f A τ t : ℝ) :
    dividing R a f τ t = Real.exp (A * τ - R.p * t) * relativeWeight a f A τ := by
  unfold dividing relativeWeight
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- Normalized finite-clone weight at elapsed clock `τ`. The probability interpretation
requires nonnegative initial weights and a positive total. The normalization is only
over the given finite population.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, equation (13) and section on Radon measures](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

The finite-clone normalization is derived from the common factorization. -/
noncomputable def cloneShare {ι : Type*} [Fintype ι] (a f : ι → ℝ) (A τ : ℝ) (i : ι) : ℝ :=
  relativeWeight (a i) (f i) A τ / ∑ j, relativeWeight (a j) (f j) A τ

private theorem tendsto_weight {a f A : ℝ} (h : a ≤ A) :
    Tendsto (fun τ => relativeWeight a f A τ) atTop (𝓝 (if a = A then f else 0)) := by
  by_cases he : a = A
  · simp [he, relativeWeight]
  · have hn : a - A < 0 := sub_neg.mpr (lt_of_le_of_ne h he)
    have ht := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hn)
    simpa [Function.comp_def, relativeWeight, he] using ht.const_mul f

/-- Finite-clone concentration of normalized real weights: submaximal weights vanish,
and the maximal weights are normalized by their positive combined initial weight.
For biological shares, the initial weights must also be nonnegative and the total
positive. A maximal clone with zero initial weight contributes no limiting mass.
With signed weights the algebra still applies, but does not give probabilities:
two tied maxima with weights `-1` and `2` have limits `-1` and `2`.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, equation (13), Corollary 1 and section on Radon measures](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

This finite-atomic limit is derived by taking limits of the exponential weights. -/
theorem cloneShare_tendsto {ι : Type*} [Fintype ι] (a f : ι → ℝ) (A : ℝ)
    (ha : ∀ i, a i ≤ A) (hmax : 0 < ∑ j, if a j = A then f j else 0) (i : ι) :
    Tendsto (fun τ => cloneShare a f A τ i) atTop
      (𝓝 ((if a i = A then f i else 0) / ∑ j, if a j = A then f j else 0)) := by
  have ht (j : ι) := tendsto_weight (f := f j) (ha j)
  have hsum (s : Finset ι) :
      Tendsto (fun τ => ∑ j ∈ s, relativeWeight (a j) (f j) A τ) atTop
        (𝓝 (∑ j ∈ s, if a j = A then f j else 0)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => simpa [Finset.sum_insert hj] using (ht j).add ih
  exact (ht i).div (hsum Finset.univ) hmax.ne'

end Domains.Biology.Demography.ClonalSelfRenewal
