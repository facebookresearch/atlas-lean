/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.EarthScience.EventSedimentLoad
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Sediment load from sampled runoff

The event is divided at the times `t 0, …, t n`. Row `i` covers the interval between
`t i` and `t (i + 1)`. For integration, shared boundaries do not matter: the intervals can
be taken right-closed and left-open up to the initial point. Only indices below `n` are
used for the readings. The estimate need not equal the time integral.
-/

namespace Domains.EarthScience

open MeasureTheory Set WantedExt.EarthScience

/-- Estimate the sediment mass in kilograms at one outlet over `[t 0, t n]`. The `n` consecutive
intervals have strictly increasing boundaries in seconds. Each has a nonnegative discharge
`q i` in m³/s and a nonnegative suspended-sediment concentration `c i` in kg/m³. The estimate
is the nonnegative sum of `c i * q i * (t (i + 1) - t i)` over `0 ≤ i < n`. The requirement
`_hn` excludes empty events even though the finite sum itself would allow zero rows.

Source: [Y. Liu et al., *Effect of Urban Stormwater Road Runoff of Different Land Use Types
on an Urban River in Shenzhen, China* (Water 11, 2019, 2545, §2.3, eq. (1),
p. 4)][liu2019stormwater]
for the discrete numerator, here in seconds and kilograms instead of
minutes and grams. The partition and sign conditions specify the model here; nonnegativity
is derived here. -/
@[expose] public noncomputable def sampledEventSedimentLoad (n : ℕ) (_hn : 0 < n)
    (t : ℕ → ℝ) (ht : StrictMonoOn t (Iic n)) (q c : ℕ → ℝ)
    (hq : ∀ i < n, 0 ≤ q i) (hc : ∀ i < n, 0 ≤ c i) :
    {m : ℝ // m = ∑ i ∈ Finset.range n, c i * q i * (t (i + 1) - t i) ∧ 0 ≤ m} := by
  refine ⟨_, rfl, Finset.sum_nonneg fun i hi => ?_⟩
  have h := Finset.mem_range.mp hi
  exact mul_nonneg (mul_nonneg (hc i h) (hq i h))
    (sub_nonneg.mpr (ht.monotoneOn h.le h (Nat.le_succ i)))

/-- Extend a single outlet's sampled load to optional concentration readings. Boundaries `t`
are in seconds and strictly increase through index `n`; discharges `q` in m³/s and supplied
concentrations `c` in kg/m³ are nonnegative. Volume is the sum of discharge times duration.
A missing concentration at positive discharge makes the result unavailable: filling all
missing readings with one gives strictly more mass than filling them with zero. Otherwise
every completion of the missing entries gives the same mass. Return volume (m³), mass (kg)
and, only for positive volume, mass divided by volume (kg/m³). A zero used to evaluate
a dry row is not an observation: any finite replacement there gives zero row mass.
With zero intervals the period has coincident endpoints, both sums vanish and there is no
concentration. The sign condition `_hc` restricts the observations, but the comparison
and independence arguments do not require it.

Source: [Y. Liu et al., *Effect of Urban Stormwater Road Runoff of Different Land Use Types
on an Urban River in Shenzhen, China* (Water 11, 2019, 2545, §2.3, eq. (1),
p. 4)][liu2019stormwater]
for the complete-record ratio. The missing-data and empty-period conventions are introduced
here and the claims about completions are derived here. -/
@[expose] public noncomputable def sampledRunoffRecord (n : ℕ) (t : ℕ → ℝ)
    (ht : StrictMonoOn t (Iic n)) (q : ℕ → ℝ) (c : ℕ → Option ℝ)
    (hq : ∀ i < n, 0 ≤ q i) (_hc : ∀ i < n, ∀ x, c i = some x → 0 ≤ x) :
    let h := fun i => t (i + 1) - t i
    let V := ∑ i ∈ Finset.range n, q i * h i
    let mass := fun d : ℕ → ℝ => ∑ i ∈ Finset.range n, (c i).getD (d i) * q i * h i
    {result : Option (ℝ × ℝ × Option ℝ) //
      if ∃ i ∈ Finset.range n, 0 < q i ∧ c i = none then
        result = none ∧ mass (fun _ => 0) < mass (fun _ => 1)
      else ∀ d, result = some (V, mass d, if 0 < V then some (mass d / V) else none)} := by
  intro h V mass
  have hpos (i) (hi : i < n) : 0 < h i :=
    sub_pos.mpr (ht hi.le hi (Nat.lt_succ_self i))
  by_cases missing : ∃ i ∈ Finset.range n, 0 < q i ∧ c i = none
  · refine ⟨none, ?_⟩
    rw [ite_eq_left missing]
    refine ⟨rfl, Finset.sum_lt_sum ?_ ?_⟩
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      apply mul_le_mul_of_nonneg_right _ (hpos i hi').le
      apply mul_le_mul_of_nonneg_right _ (hq i hi')
      cases c i <;> simp
    · obtain ⟨i, hi, hq', hc'⟩ := missing
      refine ⟨i, hi, ?_⟩
      simpa [hc'] using mul_pos hq' (hpos i (Finset.mem_range.mp hi))
  · let M := mass (fun _ => 0)
    refine ⟨some (V, M, if 0 < V then some (M / V) else none), ?_⟩
    rw [ite_eq_right missing]
    intro d
    have eq : M = mass d := by
      refine Finset.sum_congr rfl fun i hi => ?_
      cases e : c i with
      | some x => rfl
      | none =>
        have hz := (hq i (Finset.mem_range.mp hi)).eq_or_lt.resolve_right
          (fun hp => missing ⟨i, hi, hp, e⟩)
        simp [← hz]
    rw [eq]

/-- At one outlet let `Q` (m³/s) and `C` (kg/m³) be Lebesgue measurable (`AEMeasurable`)
and pointwise nonnegative on `[t 0, t n]`, with `Q` and `C * Q` integrable there.
Take `n > 0` consecutive intervals with
strictly increasing boundaries in seconds and nonnegative readings `q` and `c` in the same
units. The sample sum equals the event integral in either of these models, chosen per row:

* `Q = q i` almost everywhere on the interval, and if `q i > 0` also `C = c i` almost everywhere;
* `q i` times duration equals the interval's integrated discharge, and if `q i > 0` then `c i`
  is the integral of `C * Q` divided by that of `Q` on the interval.

Source: [Y. Liu et al., *Effect of Urban Stormwater Road Runoff of Different Land Use Types
on an Urban River in Shenzhen, China* (Water 11, 2019, 2545, §2.3, eq. (1),
p. 4)][liu2019stormwater]
for the two numerators. The sufficient conditions for equality are derived here. -/
public theorem sampledEventSedimentLoad_eq_event (n : ℕ) (hn : 0 < n)
    (t : ℕ → ℝ) (ht : StrictMonoOn t (Iic n)) (q c : ℕ → ℝ)
    (hq : ∀ i < n, 0 ≤ q i) (hc : ∀ i < n, 0 ≤ c i) (Q C : ℝ → ℝ)
    (hQm : AEMeasurable Q (volume.restrict (Icc (t 0) (t n))))
    (hCm : AEMeasurable C (volume.restrict (Icc (t 0) (t n))))
    (hQ : ∀ x ∈ Icc (t 0) (t n), 0 ≤ Q x) (hC : ∀ x ∈ Icc (t 0) (t n), 0 ≤ C x)
    (hQi : IntegrableOn Q (Icc (t 0) (t n)) volume)
    (hCQi : IntegrableOn (fun x => C x * Q x) (Icc (t 0) (t n)) volume)
    (hmodel : ∀ i < n, let I := Icc (t i) (t (i + 1))
      ((∀ᵐ x ∂volume.restrict I, Q x = q i) ∧ (0 < q i → ∀ᵐ x ∂volume.restrict I, C x = c i)) ∨
      ((∫ x in I, Q x) = q i * (t (i + 1) - t i) ∧
        (0 < q i → c i = (∫ x in I, C x * Q x) / (∫ x in I, Q x)))) :
    (sampledEventSedimentLoad n hn t ht q c hq hc).val =
      (event_sediment_load (t 0) (t n) (ht hn.le (mem_Iic.mpr le_rfl) hn)
        Q C hQm hCm hQ hC hQi hCQi).val := by
  have hend : n ∈ Iic n := mem_Iic.mpr le_rfl
  have sub (i) (hi : i < n) : Icc (t i) (t (i + 1)) ⊆ Icc (t 0) (t n) :=
    Icc_subset_Icc (ht.monotoneOn hn.le hi.le (Nat.zero_le _)) (ht.monotoneOn hi hend hi)
  have step (i) (hi : i < n) : t i < t (i + 1) := ht hi.le hi (Nat.lt_succ_self i)
  have hint (i) (hi : i < n) : IntervalIntegrable (fun x => C x * Q x) volume (t i) (t (i + 1)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (step i hi).le).mpr
      (hCQi.mono_set (sub i hi))
  rw [(sampledEventSedimentLoad n hn t ht q c hq hc).property.1,
    (event_sediment_load _ _ _ Q C hQm hCm hQ hC hQi hCQi).property,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (ht hn.le hend hn).le,
    ← intervalIntegral.sum_integral_adjacent_intervals hint]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hlt := step i hi'
  rw [intervalIntegral.integral_of_le hlt.le, ← integral_Icc_eq_integral_Ioc]
  let I := Icc (t i) (t (i + 1))
  have constantMass (he : ∀ᵐ x ∂volume.restrict I, C x * Q x = c i * q i) :
      c i * q i * (t (i + 1) - t i) = ∫ x in I, C x * Q x := by
    rw [integral_congr_ae (g := fun _ => c i * q i) he, setIntegral_const,
      Real.volume_real_Icc_of_le hlt.le, smul_eq_mul, mul_comm]
  rcases hmodel i hi' with ⟨hQ', hC'⟩ | ⟨hv, hm⟩
  · apply constantMass
    rcases (hq i hi').eq_or_lt with hz | hp
    · filter_upwards [hQ'] with x hx
      simp [hx, ← hz]
    · filter_upwards [hQ', hC' hp] with x hx hy
      rw [hx, hy]
  · rcases (hq i hi').eq_or_lt with hz | hp
    · apply constantMass
      have hnonneg : 0 ≤ᵐ[volume.restrict I] Q := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact hQ x (sub i hi' hx)
      have hzero := (setIntegral_eq_zero_iff_of_nonneg_ae hnonneg (hQi.mono_set (sub i hi'))).mp
        (by simpa [← hz] using hv)
      filter_upwards [hzero] with x hx
      simp [hx, ← hz]
    · rw [mul_assoc, hm hp, hv, div_mul_cancel₀ _ (mul_pos hp (sub_pos.mpr hlt)).ne']

end Domains.EarthScience
