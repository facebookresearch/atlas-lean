/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two-compartment clonal self-renewal with common feedback -/

open MeasureTheory Set
open scoped Topology

@[expose] public section

namespace Domains.Biology.Demography.ClonalSelfRenewal

/-- The constant proliferation and mature-cell death rates, and the strength of feedback from
mature-cell mass.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, equation (3) and Assumption 1(ii)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
structure Rates where
  /-- Division rate of proliferating cells. -/
  p : ℝ
  /-- Loss rate of mature cells. -/
  d : ℝ
  /-- Strength of feedback. -/
  K : ℝ

/-- All three rates in (3) are strictly positive.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, Assumption 1(ii)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
def Rates.Valid (R : Rates) : Prop := 0 < R.p ∧ 0 < R.d ∧ 0 < R.K

/-- A nonempty, bounded, open set of real-valued traits. Nonemptiness is implicit in the
paper's maximum and strictly positive initial masses. No boundary regularity is required.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, equation (3) and Assumption 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
structure Habitat where
  /-- Trait domain. -/
  region : Set ℝ
  /-- The trait domain is open. -/
  isOpen : IsOpen region
  /-- The trait domain is bounded. -/
  bounded : Bornology.IsBounded region
  /-- There is at least one trait. -/
  nonempty : region.Nonempty

/-- The self-renewal trait is continuous on the closure and has values in `(0,1)` there.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, Assumption 1(i)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
def RenewalProfile (H : Habitat) (a : ℝ → ℝ) : Prop :=
  ContinuousOn a (closure H.region) ∧ ∀ x ∈ closure H.region, 0 < a x ∧ a x < 1

/-- A Lebesgue-integrable initial density that is strictly positive almost everywhere in the
trait domain. The positivity condition is relative to the restricted measure.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, Assumption 1(iii)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
def InitialDensity (H : Habitat) (f : ℝ → ℝ) : Prop :=
  IntegrableOn f H.region ∧ ∀ᵐ x ∂volume.restrict H.region, 0 < f x

/-- The feedback signal decreases from one as the mature population increases.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, equation (3)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
noncomputable def signal (R : Rates) (m : ℝ) : ℝ := 1 / (1 + R.K * m)

/-- Per-capita net growth of the dividing population at self-renewal fraction `a`.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, first equation of (3)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
noncomputable def growth (R : Rates) (a m : ℝ) : ℝ := (2 * a * signal R m - 1) * R.p

/-- Production of mature cells per dividing cell, before mature-cell loss.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, second equation of (3)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
noncomputable def production (R : Rates) (a m : ℝ) : ℝ := 2 * (1 - a * signal R m) * R.p

/-- The instantaneous growth-rate gap is the difference in renewal fractions times the
same positive feedback factor for all traits in the habitat.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, equation (3) and Lemma 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

The gap identity follows by cancelling the shared loss from division. -/
theorem growth_sub (R : Rates) (a b m : ℝ) :
    growth R a m - growth R b m = 2 * R.p * signal R m * (a - b) := by
  unfold growth
  ring

/-- With nonnegative mature mass and positive model rates, the growth ordering is exactly
that of the self-renewal fractions, irrespective of the feedback strength.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, equation (3) and Lemma 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

This is derived from the explicit positive factor in the growth-rate gap. -/
theorem growth_lt_growth_iff {R : Rates} (hR : R.Valid) {m : ℝ} (hm : 0 ≤ m) (a b : ℝ) :
    growth R a m < growth R b m ↔ a < b := by
  have hf : 0 < 2 * R.p * signal R m := by
    have hd : 0 < 1 + R.K * m := by linarith [mul_nonneg hR.2.2.le hm]
    exact mul_pos (mul_pos (by norm_num) hR.1) (div_pos one_pos hd)
  rw [← sub_neg, growth_sub, mul_neg_iff]
  simp [not_lt.mpr hf.le, hf, sub_neg]

/-- A division adds one cell in total before mature-cell death. The two local coefficients
therefore sum to the division rate, even though the compartments respond differently.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, equation (3)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

This conservation identity is derived here by cancellation of the feedback terms. -/
theorem growth_add_production (R : Rates) (a m : ℝ) :
    growth R a m + production R a m = R.p := by
  unfold growth production
  ring

/-- Lebesgue mass of a population density on the trait domain.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, below equation (3)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
noncomputable def mass (H : Habitat) (f : ℝ → ℝ) : ℝ := ∫ x in H.region, f x

/-- The common accumulated selection factor `∫₀ᵗ 2 p/(1+Kρ₂)`. The exponential profile
has a separate common time term `-p*t`.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, equation (13)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
noncomputable def clock (R : Rates) (m : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in 0..t, 2 * R.p * signal R (m s)

/-- The dividing-cell density at one fixed trait, as a function of the common clock.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, equation (13)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
noncomputable def dividing (R : Rates) (a initial A t : ℝ) : ℝ :=
  initial * Real.exp (a * A - R.p * t)

private theorem continuousOn_clockIntegrand {R : Rates} (hR : R.Valid) {m : ℝ → ℝ}
    (hm : ∀ s ≥ 0, 0 ≤ m s) (hc : ContinuousOn m (Ici 0)) :
    ContinuousOn (fun s => 2 * R.p * signal R (m s)) (Ici 0) := by
  unfold signal
  refine continuousOn_const.mul (continuousOn_const.div
    (continuousOn_const.add (continuousOn_const.mul hc)) ?_)
  intro s hs
  have hp := mul_nonneg hR.2.2.le (hm s hs)
  linarith

private theorem forward_primitive_deriv {F : ℝ → ℝ} (hF : ContinuousOn F (Ici 0))
    {t : ℝ} (ht : 0 < t) : HasDerivAt (fun s => ∫ y in 0..s, F y) (F t) t := by
  have hsub : Icc (0 : ℝ) t ⊆ Ici 0 := fun _ hs => hs.1
  have hint : IntervalIntegrable F volume 0 t := (hF.mono hsub).intervalIntegrable_of_Icc ht.le
  have hFo := hF.mono (show Ioi (0 : ℝ) ⊆ Ici 0 from Ioi_subset_Ici_self)
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hFo.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hFo.continuousAt (isOpen_Ioi.mem_nhds ht))

private theorem forward_primitive_continuous {F : ℝ → ℝ} (hF : ContinuousOn F (Ici 0)) :
    ContinuousOn (fun s => ∫ y in 0..s, F y) (Ici 0) := by
  intro t ht
  have hb : 0 ≤ t + 1 := by linarith [show 0 ≤ t from ht]
  have hs : Icc (0 : ℝ) (t + 1) ⊆ Ici 0 := fun _ h => h.1
  have hi := (hF.mono hs).intervalIntegrable_of_Icc (μ := volume) hb
  have hcont := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le hb] at hcont
  have hmem : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici 0] t := by
    rw [← Ici_inter_Iic]
    refine Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ?_)
    exact Iic_mem_nhds (by linarith)
  exact (hcont t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- The explicit dividing profile solves the first differential equation at every positive
time when the prescribed mature-mass path is nonnegative and continuous on forward time.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, equations (3) and (13)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

The derivative is derived by the fundamental theorem of calculus and the exponential rule. -/
theorem hasDerivAt_dividing {R : Rates} (hR : R.Valid) {m : ℝ → ℝ}
    (hm : ∀ s ≥ 0, 0 ≤ m s) (hc : ContinuousOn m (Ici 0)) (a f : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => dividing R a f (clock R m s) s)
      (growth R a (m t) * dividing R a f (clock R m t) t) t := by
  let F := fun s => 2 * R.p * signal R (m s)
  have hF : ContinuousOn F (Ici 0) := continuousOn_clockIntegrand hR hm hc
  have hD : HasDerivAt (clock R m) (F t) t := forward_primitive_deriv hF ht
  have hE := (hD.const_mul a).sub ((hasDerivAt_id t).const_mul R.p)
  convert hE.exp.const_mul f using 1
  · rfl
  · simp only [dividing, growth, F, id_eq, Pi.sub_apply]
    ring

/-- Variation of constants for the second equation of (3). Initial mature cells contribute
only the homogeneous death term; new mature cells are supplied by the dividing density.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, second equation of (3) and equation (13)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

The integral form is obtained by the integrating factor `exp(d*t)`. -/
noncomputable def mature (R : Rates) (m : ℝ → ℝ) (a f g t : ℝ) : ℝ :=
  Real.exp (-R.d * t) * (g + ∫ s in 0..t,
    Real.exp (R.d * s) * production R a (m s) * dividing R a f (clock R m s) s)

/-- The explicit mature profile solves the second differential equation at positive time,
with the current dividing-cell population as its source and independent mature-cell death.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, second equation of (3)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

The derivative is derived using the integrating factor and the fundamental theorem. -/
theorem hasDerivAt_mature {R : Rates} (hR : R.Valid) {m : ℝ → ℝ}
    (hm : ∀ s ≥ 0, 0 ≤ m s) (hc : ContinuousOn m (Ici 0)) (a f g : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (mature R m a f g)
      (production R a (m t) * dividing R a f (clock R m t) t - R.d * mature R m a f g t) t := by
  have hs : ContinuousOn (fun s => signal R (m s)) (Ici 0) := by
    unfold signal
    refine continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul hc)) ?_
    intro s hs
    linarith [mul_nonneg hR.2.2.le (hm s hs)]
  have hP : ContinuousOn (fun s => production R a (m s)) (Ici 0) := by
    unfold production
    exact (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul hs))).mul
      continuousOn_const
  have hC : ContinuousOn (clock R m) (Ici 0) :=
    forward_primitive_continuous (continuousOn_clockIntegrand hR hm hc)
  have hU : ContinuousOn (fun s => dividing R a f (clock R m s) s) (Ici 0) := by
    unfold dividing
    exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul hC).sub (continuousOn_const.mul continuousOn_id)))
  let F := fun s => Real.exp (R.d * s) * production R a (m s) * dividing R a f (clock R m s) s
  have hF : ContinuousOn F (Ici 0) :=
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul hP).mul hU
  have hD := (forward_primitive_deriv hF ht).const_add g
  have hE := ((hasDerivAt_id t).const_mul (-R.d)).exp
  convert hE.mul hD using 1
  · rfl
  · simp only [mature, id_eq, mul_one, F]
    have hcancel : Real.exp (-R.d * t) * Real.exp (R.d * t) = 1 := by
      rw [← Real.exp_add]
      simp [neg_mul]
    have he : Real.exp (-R.d * t) *
        (Real.exp (R.d * t) * production R a (m t) * dividing R a f (clock R m t) t) =
        production R a (m t) * dividing R a f (clock R m t) t := by
      calc
        _ = (Real.exp (-R.d * t) * Real.exp (R.d * t)) *
            (production R a (m t) * dividing R a f (clock R m t) t) := by ring
        _ = _ := by rw [hcancel, one_mul]
    rw [he]
    ring

/-- Nonnegative forward density solution, in the pointwise integral form of (3). The
prescribed mature-cell mass in both integral formulas is the mass of the second profile
itself. Equalities are imposed on a common full-measure set of traits, so pointwise
formulas do not depend on a choice of representatives on null sets.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, equation (3), Assumption 1 and equation (13)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
structure IsSolution (R : Rates) (H : Habitat) (a f g : ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ) : Prop where
  /-- Both profiles stay nonnegative and integrable at each nonnegative time. -/
  profiles : ∀ t ≥ 0, (IntegrableOn (u t) H.region ∧ IntegrableOn (v t) H.region) ∧
    ∀ᵐ x ∂volume.restrict H.region, 0 ≤ u t x ∧ 0 ≤ v t x
  /-- The feedback path is continuous on the forward time domain. -/
  continuous_mass : ContinuousOn (fun t => mass H (v t)) (Ici 0)
  /-- Both integral equations, including at time zero. -/
  integral_equations : ∀ᵐ x ∂volume.restrict H.region, ∀ t ≥ 0,
    u t x = dividing R (a x) (f x) (clock R (fun s => mass H (v s)) t) t ∧
      v t x = mature R (fun s => mass H (v s)) (a x) (f x) (g x) t

/-- The parameter is the greatest value of the renewal fraction on the *closed* habitat;
this includes a peak at a boundary trait that carries no Lebesgue mass in the open habitat.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, Assumption 1(iv) and equation (4)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
def MaxRenewal (H : Habitat) (a : ℝ → ℝ) (A : ℝ) : Prop :=
  IsGreatest (a '' closure H.region) A

/-- All maximizing traits in the closure, not a choice of one representative from a tie.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, equation (4)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
def peaks (H : Habitat) (a : ℝ → ℝ) (A : ℝ) : Set ℝ :=
  {x ∈ closure H.region | a x = A}

/-- Mature mass at a positive stationary equilibrium with common renewal fraction `A`.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, equation (5) and Corollary 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
noncomputable def matureEq (R : Rates) (A : ℝ) : ℝ := (2 * A - 1) / R.K

/-- Dividing mass at the positive stationary equilibrium. The multiplier `d/p`, not
`p/d`, converts mature mass into dividing mass at equilibrium.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, equation (5) and Corollary 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
noncomputable def dividingEq (R : Rates) (A : ℝ) : ℝ := R.d / R.p * matureEq R A

/-- Zero per-capita dividing-cell growth fixes mature mass, assuming a nonvanishing
feedback denominator. If cells are still dividing, production then equals `p`.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, equation (5)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

Both identities follow by clearing the feedback denominator and using total production. -/
theorem growth_eq_zero_iff {R : Rates} (hR : R.Valid) {m A : ℝ} (hm : 0 ≤ m) :
    growth R A m = 0 ↔ m = matureEq R A := by
  have hd : 0 < 1 + R.K * m := by linarith [mul_nonneg hR.2.2.le hm]
  unfold growth signal matureEq
  rw [mul_eq_zero, or_iff_left hR.1.ne']
  constructor
  · intro h
    apply (eq_div_iff hR.2.2.ne').2
    field_simp [hd.ne'] at h
    nlinarith
  · intro h
    have he := (eq_div_iff hR.2.2.ne').1 h
    field_simp [hd.ne']
    nlinarith

/-- Any stationary two-compartment state with positive dividing mass and nonnegative
mature mass has exactly the masses in Corollary 2. This also implies `A > 1/2` when
the dividing mass is positive.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, equation (5) and Corollary 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

The uniqueness assertion follows by solving the two scalar stationarity equations. -/
theorem positive_stationary_masses {R : Rates} (hR : R.Valid) {A u v : ℝ} (hu : 0 < u)
    (hv : 0 ≤ v) (hg : growth R A v * u = 0)
    (hp : production R A v * u - R.d * v = 0) :
    u = dividingEq R A ∧ v = matureEq R A ∧ 1 / 2 < A := by
  have hz : growth R A v = 0 := (mul_eq_zero.mp hg).resolve_right hu.ne'
  have he := (growth_eq_zero_iff hR hv).mp hz
  have hprod := growth_add_production R A v
  rw [hz, zero_add] at hprod
  rw [hprod] at hp
  have hrel : u = R.d / R.p * v := by
    field_simp [hR.1.ne']
    nlinarith
  have hv' : 0 < v := by
    by_contra! h
    have : v = 0 := le_antisymm h hv
    simp [this, hu.ne'] at hrel
  rw [he] at hv'
  have hn := (lt_div_iff₀ hR.2.2).mp (show (0 : ℝ) < (2 * A - 1) / R.K from hv')
  exact ⟨by simpa [he, dividingEq] using hrel, he, by linarith⟩

/-- The explicit positive masses do solve both stationary equations whenever maximal
renewal exceeds one half.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, equation (5) and Corollary 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

Existence is checked by substitution and positivity of the rates. -/
theorem stationary_masses_of_supercritical {R : Rates} (hR : R.Valid) {A : ℝ} (hA : 1 / 2 < A) :
    0 < dividingEq R A ∧ 0 < matureEq R A ∧
      growth R A (matureEq R A) * dividingEq R A = 0 ∧
      production R A (matureEq R A) * dividingEq R A - R.d * matureEq R A = 0 := by
  have hv : 0 < matureEq R A := div_pos (by linarith) hR.2.2
  have hu : 0 < dividingEq R A := mul_pos (div_pos hR.2.1 hR.1) hv
  have hz := (growth_eq_zero_iff hR hv.le).mpr rfl
  have hp := growth_add_production R A (matureEq R A)
  rw [hz, zero_add] at hp
  refine ⟨hu, hv, by rw [hz, zero_mul], ?_⟩
  rw [hp, dividingEq]
  field_simp [hR.1.ne']
  ring

end Domains.Biology.Demography.ClonalSelfRenewal
