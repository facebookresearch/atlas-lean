/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.Adsorption.LangmuirIsotherm

/-!
# Deliverable adsorption capacity

Let `q p T` be the equilibrium uptake at pressure `p` and temperature `T`. A store charged at
`(p_max, T₁)` and discharged to `(p_min, T₂)` delivers `q p_max T₁ - q p_min T₂`. Physical
operation has `0 ≤ p_min < p_max` and positive absolute temperatures; `q` must denote total
uptake at both endpoints or excess uptake at both. The same-temperature difference is the
isothermal capacity. Both formulas are defined on all reals.

At fixed `T`, if the isotherm `p ↦ q p T` is nondecreasing on `[0, ∞)`, isothermal capacity is
nonnegative for `0 ≤ p_min ≤ p_max`. Under that same hypothesis, raising the charging pressure
cannot decrease capacity, and raising the discharge pressure cannot increase it, when the varied
pressure is nonnegative and the other endpoint is held fixed. If instead the isotherm is strictly
increasing on `[0, ∞)` and `0 ≤ p_min < p_max`, isothermal capacity is strictly positive.
Nonnegative residual uptake bounds capacity by charged uptake, strictly for a positive residual.
Swing differences add across any intermediate state. If heating at discharge reduces the residual
uptake, the heated swing delivers at least as much as the isothermal one.

For single-site Langmuir uptake with site capacity `qₘ > 0` and `0 < p_min < p_max`, the
unique maximizing affinity among `b > 0` is `1 / √(p_max * p_min)`. The maximum delivered is
`qₘ * (√p_max - √p_min) / (√p_max + √p_min)`, not the site capacity `qₘ`.

Source:
* L. Zhang et al., [*Fundamentals of hydrogen storage in nanoporous materials*](https://doi.org/10.1088/2516-1083/ac8d44),
  *Progress in Energy* 4 (2022), 042013, §3.1.2 (usable capacity).
* S. K. Bhatia and A. L. Myers, [*Optimum conditions for adsorptive storage*](https://doi.org/10.1021/la0523816),
  *Langmuir* 22 (2006), 1688–1700 (optimal Langmuir affinity).
-/

@[expose] public section

namespace Domains.Chemistry.Adsorption.DeliverableAdsorptionCapacity

open LangmuirIsotherm (langmuirLoading langmuirCoverage)

/-- The temperature-pressure swing delivers `q p_max T₁ - q p_min T₂`. This difference is defined
for all real inputs. In a physical swing, `q p T` is the equilibrium uptake at pressure `p` and
absolute temperature `T`, with `0 ≤ p_min < p_max`, `0 < T₁`, and `0 < T₂`. Both endpoints use
the same uptake convention: total at both or excess at both. -/
noncomputable def swingDeliverableCapacity (q : ℝ → ℝ → ℝ) (p_max T₁ p_min T₂ : ℝ) : ℝ :=
  q p_max T₁ - q p_min T₂

/-- At a common temperature `T`, isothermal capacity is `q p_max T - q p_min T` for all real
inputs. In a physical discharge, `q p T` is the equilibrium uptake at pressure `p` and absolute
temperature `T`, with `0 ≤ p_min < p_max` and `0 < T`. Both pressure readings must use total
uptake or both must use excess uptake. -/
noncomputable def isothermalDeliverableCapacity (q : ℝ → ℝ → ℝ) (p_max p_min T : ℝ) : ℝ :=
  swingDeliverableCapacity q p_max T p_min T

/-- If `p ↦ q p T` is nondecreasing on `[0, ∞)` and `0 ≤ p_min ≤ p_max`, then the isothermal
difference is nonnegative. The algebra allows equal pressures and any real `T`; a physical swing
has `p_min < p_max` and `0 < T`, with one uptake convention throughout. -/
theorem isothermalDeliverableCapacity_nonneg {q : ℝ → ℝ → ℝ} {p_max p_min T : ℝ}
    (hq : MonotoneOn (fun p => q p T) (Set.Ici 0)) (hmin : 0 ≤ p_min) (hp : p_min ≤ p_max) :
    0 ≤ isothermalDeliverableCapacity q p_max p_min T :=
  sub_nonneg.mpr (hq hmin (hmin.trans hp) hp)

/-- If `p ↦ q p T` is strictly increasing on `[0, ∞)` and `0 ≤ p_min < p_max`, then the
isothermal capacity is positive. This holds for every real `T`; only `T > 0` describes an
absolute temperature, with total or excess uptake fixed at both endpoints. -/
theorem isothermalDeliverableCapacity_pos {q : ℝ → ℝ → ℝ} {p_max p_min T : ℝ}
    (hq : StrictMonoOn (fun p => q p T) (Set.Ici 0)) (hmin : 0 ≤ p_min) (hp : p_min < p_max) :
    0 < isothermalDeliverableCapacity q p_max p_min T :=
  sub_pos.mpr (hq hmin (hmin.trans hp.le) hp)

/-- If the residual `q p_min T` is nonnegative, isothermal capacity is at most `q p_max T`.
This bound on a real difference needs no pressure or temperature ordering. For a physical cycle
(`0 ≤ p_min < p_max`, `0 < T`), the residual is unavailable on the chosen uptake basis. -/
theorem isothermalDeliverableCapacity_le_uptake {q : ℝ → ℝ → ℝ} {p_max p_min T : ℝ}
    (hres : 0 ≤ q p_min T) : isothermalDeliverableCapacity q p_max p_min T ≤ q p_max T :=
  sub_le_self _ hres

/-- If the residual `q p_min T` is positive, isothermal capacity is strictly less than `q p_max T`.
No further sign assumptions enter the inequality. Physically `0 ≤ p_min < p_max` and `0 < T`;
the unrecovered residual and charged uptake are measured on the same basis. -/
theorem isothermalDeliverableCapacity_lt_uptake {q : ℝ → ℝ → ℝ} {p_max p_min T : ℝ}
    (hres : 0 < q p_min T) : isothermalDeliverableCapacity q p_max p_min T < q p_max T :=
  sub_lt_self _ hres

/-- If `p ↦ q p T` is nondecreasing on `[0, ∞)`, capacity at fixed `p_min` is nondecreasing in
charging pressure on `[0, ∞)`. The formula allows arbitrary real `p_min, T`; in a physical
comparison, `0 ≤ p_min` lies below both charging pressures, `0 < T`, and the uptake basis is
fixed. -/
theorem isothermalDeliverableCapacity_monotoneOn_charge {q : ℝ → ℝ → ℝ} {T : ℝ} (p_min : ℝ)
    (hq : MonotoneOn (fun p => q p T) (Set.Ici 0)) :
    MonotoneOn (fun p => isothermalDeliverableCapacity q p p_min T) (Set.Ici 0) :=
  fun _ ha _ hb hab => sub_le_sub_right (hq ha hb hab) _

/-- If `p ↦ q p T` is nondecreasing on `[0, ∞)`, capacity at fixed `p_max` is nonincreasing in
discharge pressure on `[0, ∞)`. The formula allows arbitrary real `p_max, T`; physical discharge
pressures are below `p_max`, with `0 < T` and the same uptake basis throughout. -/
theorem isothermalDeliverableCapacity_antitoneOn_discharge {q : ℝ → ℝ → ℝ} {T : ℝ} (p_max : ℝ)
    (hq : MonotoneOn (fun p => q p T) (Set.Ici 0)) :
    AntitoneOn (fun p => isothermalDeliverableCapacity q p_max p T) (Set.Ici 0) :=
  fun _ ha _ hb hab => sub_le_sub_left (hq ha hb hab) _

/-- For any three real states and any single uptake function, capacity from `(p₃,T₃)` to `(p₁,T₁)`
is the sum of the swings through `(p₂,T₂)`. The intermediate uptake cancels without assumptions;
a physical staged discharge has `0 ≤ p₁ < p₂ < p₃`, positive temperatures and one uptake basis. -/
theorem swingDeliverableCapacity_add_stages (q : ℝ → ℝ → ℝ) (p₃ T₃ p₂ T₂ p₁ T₁ : ℝ) :
    swingDeliverableCapacity q p₃ T₃ p₁ T₁ =
      swingDeliverableCapacity q p₃ T₃ p₂ T₂ + swingDeliverableCapacity q p₂ T₂ p₁ T₁ :=
  (sub_add_sub_cancel _ _ _).symm

/-- At any real `T` and any real pressures, capacity from `p₃` to `p₁` is the sum of capacities
from `p₃` to `p₂` and from `p₂` to `p₁`. A physical staged discharge uses `0 ≤ p₁ < p₂ < p₃`,
`0 < T` and a fixed total or excess uptake basis; the identity does not require these signs. -/
theorem isothermalDeliverableCapacity_add_stages (q : ℝ → ℝ → ℝ) (p₃ p₂ p₁ T : ℝ) :
    isothermalDeliverableCapacity q p₃ p₁ T =
      isothermalDeliverableCapacity q p₃ p₂ T + isothermalDeliverableCapacity q p₂ p₁ T :=
  swingDeliverableCapacity_add_stages q p₃ T p₂ T p₁ T

/-- If `q p_min T₂ ≤ q p_min T₁`, discharge at `T₂` delivers at least the isothermal capacity at
`T₁`, with charge at `(p_max,T₁)` in both cases. The inequality of real differences only needs
this endpoint comparison. For heating on discharge, `0 ≤ p_min < p_max`, `0 < T₁ ≤ T₂`, and
uptake on the same basis decreases weakly with temperature at `p_min`. -/
theorem isothermalDeliverableCapacity_le_swing {q : ℝ → ℝ → ℝ} {p_max p_min T₁ T₂ : ℝ}
    (hres : q p_min T₂ ≤ q p_min T₁) :
    isothermalDeliverableCapacity q p_max p_min T₁ ≤ swingDeliverableCapacity q p_max T₁ p_min T₂ :=
  sub_le_sub_left hres _

/-- At fixed temperature, the single-site Langmuir model delivers the loading at `p_max` minus
that at `p_min`. Its adsorption interpretation assumes `0 < qₘ`, `0 < b`, `0 ≤ p_min < p_max`,
and one fixed positive temperature and uptake basis; the difference is defined for all reals. -/
noncomputable def langmuirDeliverableCapacity (qₘ b p_max p_min : ℝ) : ℝ :=
  langmuirLoading qₘ b p_max - langmuirLoading qₘ b p_min

/-- For every real `qₘ, b, p_max, p_min, T`, the isothermal difference for `langmuirLoading`
is exactly `langmuirDeliverableCapacity`.
The physical specialization has `0 < qₘ`, `0 < b`, `0 ≤ p_min < p_max`, and a common `0 < T`
at which the affinity is held fixed. -/
theorem isothermalDeliverableCapacity_langmuir (qₘ b p_max p_min T : ℝ) :
    isothermalDeliverableCapacity (fun p _ => langmuirLoading qₘ b p) p_max p_min T =
      langmuirDeliverableCapacity qₘ b p_max p_min :=
  rfl

-- Write the pressures as x² and y². The square is the remainder in the AM–GM bound;
-- keeping it instead of just its sign also identifies the equality case.
private theorem langmuir_gap_sq (qₘ : ℝ) {x y b : ℝ} (hx : 0 < x) (hy : 0 < y) (hb : 0 < b) :
    qₘ * (x - y) / (x + y) - langmuirDeliverableCapacity qₘ b (x ^ 2) (y ^ 2) =
      qₘ * (x - y) / ((x + y) * (1 + b * x ^ 2) * (1 + b * y ^ 2)) * (b * (x * y) - 1) ^ 2 := by
  unfold langmuirDeliverableCapacity langmuirLoading langmuirCoverage
  field_simp
  ring

/-- For fixed site capacity `0 < qₘ` and pressures `0 < p_min < p_max`, every positive affinity
`b` gives Langmuir capacity at most `qₘ * (√p_max - √p_min) / (√p_max + √p_min)`. Equality holds
if and only if `b = 1 / √(p_max * p_min)`. This is a sharp bound in the positive-pressure,
fixed-temperature model, not a bound on the total real formula outside this domain. -/
theorem langmuirDeliverableCapacity_sharp_bound {qₘ p_max p_min b : ℝ} (hm : 0 < qₘ)
    (hmin : 0 < p_min) (hp : p_min < p_max) (hb : 0 < b) :
    langmuirDeliverableCapacity qₘ b p_max p_min ≤
        qₘ * (√p_max - √p_min) / (√p_max + √p_min) ∧
      (langmuirDeliverableCapacity qₘ b p_max p_min =
        qₘ * (√p_max - √p_min) / (√p_max + √p_min) ↔ b = 1 / √(p_max * p_min)) := by
  have hmax := hmin.trans hp
  have hgap := langmuir_gap_sq qₘ (Real.sqrt_pos_of_pos hmax) (Real.sqrt_pos_of_pos hmin) hb
  rw [Real.sq_sqrt hmax.le, Real.sq_sqrt hmin.le, ← Real.sqrt_mul hmax.le] at hgap
  have hc : 0 < qₘ * (√p_max - √p_min) /
      ((√p_max + √p_min) * (1 + b * p_max) * (1 + b * p_min)) :=
    div_pos (mul_pos hm (sub_pos.mpr (Real.sqrt_lt_sqrt hmin.le hp))) (by positivity)
  constructor
  · apply sub_nonneg.mp
    rw [hgap]
    exact mul_nonneg hc.le (sq_nonneg _)
  · calc
      _ ↔ qₘ * (√p_max - √p_min) / (√p_max + √p_min) -
            langmuirDeliverableCapacity qₘ b p_max p_min = 0 := (sub_eq_zero.trans eq_comm).symm
      _ ↔ _ := by
        rw [hgap, mul_eq_zero, or_iff_right hc.ne', sq_eq_zero_iff, sub_eq_zero,
          eq_div_iff (Real.sqrt_pos_of_pos (mul_pos hmax hmin)).ne']

/-- If `0 < qₘ` and `0 < p_min < p_max`, the positive affinity `1 / √(p_max * p_min)` attains
capacity `qₘ * (√p_max - √p_min) / (√p_max + √p_min)`. The uptake is evaluated at one fixed
positive temperature; although the capacity formula is total, attainment is asserted only for
these physical parameters. -/
theorem langmuirDeliverableCapacity_at_optimalAffinity {qₘ p_max p_min : ℝ} (hm : 0 < qₘ)
    (hmin : 0 < p_min) (hp : p_min < p_max) :
    langmuirDeliverableCapacity qₘ (1 / √(p_max * p_min)) p_max p_min =
      qₘ * (√p_max - √p_min) / (√p_max + √p_min) := by
  have hopt := one_div_pos.mpr (Real.sqrt_pos_of_pos (mul_pos (hmin.trans hp) hmin))
  exact ((langmuirDeliverableCapacity_sharp_bound hm hmin hp hopt).2).mpr rfl

end Domains.Chemistry.Adsorption.DeliverableAdsorptionCapacity
