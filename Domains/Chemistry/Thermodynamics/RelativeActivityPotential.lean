/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.MembraneCable

/-!
# Electrochemical potential and relative activity

At fixed temperature and for a chosen standard state, a species of integer charge number `z`
and dimensionless activity `a` in a phase of inner potential `φ` has molar electrochemical
potential `μ = μ₀ + R T log a + z F φ`. The species potential `μ` (its partial molar Gibbs
energy) is taken as given when inferring activity. The standard chemical potential `μ₀` is
fixed by the temperature and standard-state convention. Physically the gas constant `R`, absolute
temperature `T`, Faraday constant `F` and activity `a` are positive. The two formulas are
total real functions: `Real.log 0 = 0`, `Real.log (-a) = Real.log a`, and division by zero
is zero. Uniqueness is therefore asserted only among positive activities and for `R, T > 0`.

Both states in the two-state balance have the same temperature and standard chemical potential.
The voltage is phase 2 minus phase 1 and the activity ratio is `a₂ / a₁`. That ratio is unchanged
when the same standard-state shift is applied to both states.

Source: H. DeVoe, *Thermodynamics and Chemistry*, 2nd ed., §11.8.1, Eq. (11.8.1), and
§14.4 (molality-basis activity and the pressure-factor approximation).
-/

@[expose] public section

namespace Domains.Chemistry.Thermodynamics.RelativeActivityPotential

open MathlibExt.Biology.Biophysics

/-- The molar electrochemical potential `μ₀ + R T log a + z F φ` of a species with integer
charge `z` and dimensionless activity `a` in a phase at `φ`. DeVoe Eq. (10.1.9) gives the
electrical term `z F φ`. Physically `R, T, F, a > 0`; the definition uses `Real.log 0 = 0`
and, for `a < 0`, `Real.log a = Real.log |a|`. -/
noncomputable def electrochemicalPotential (μ₀ R T F : ℝ) (z : ℤ) (φ a : ℝ) : ℝ :=
  MembraneCable.electrochemicalPotential R T z F μ₀ a φ

/-- The dimensionless relative activity `exp ((μ - μ₀ - z F φ) / (R T))` at a prescribed molar
potential `μ`. For a neutral species (`z = 0`), the electrical term vanishes for every phase
potential `φ`. When `R * T = 0`, division by zero gives an exponent of zero, so the value is `1`. -/
noncomputable def relativeActivity (μ μ₀ R T F : ℝ) (z : ℤ) (φ : ℝ) : ℝ :=
  Real.exp ((μ - μ₀ - (z : ℝ) * F * φ) / (R * T))

/-- Relative activity is strictly positive for all parameter values, even when `R T = 0`. -/
theorem relativeActivity_pos (μ μ₀ R T F : ℝ) (z : ℤ) (φ : ℝ) :
    0 < relativeActivity μ μ₀ R T F z φ :=
  Real.exp_pos _

/-- For positive `R`, `T` and `a`, the potential has value `μ` exactly when `a` is its
relative activity. No sign condition on `F` or restriction on `φ` is needed. -/
theorem electrochemicalPotential_eq_iff {μ μ₀ R T F φ a : ℝ} {z : ℤ}
    (hR : 0 < R) (hT : 0 < T) (ha : 0 < a) :
    electrochemicalPotential μ₀ R T F z φ a = μ ↔ a = relativeActivity μ μ₀ R T F z φ := by
  rw [← Real.log_injOn_pos.eq_iff ha (relativeActivity_pos ..)]
  unfold electrochemicalPotential MembraneCable.electrochemicalPotential relativeActivity
  rw [Real.log_exp, eq_div_iff (mul_pos hR hT).ne']
  constructor <;> intro h <;> linear_combination h

/-- For `R, T > 0`, every real `μ` is attained at exactly one positive activity, for any
standard state, charge, Faraday parameter and phase potential. -/
theorem existsUnique_activity (μ μ₀ : ℝ) {R T : ℝ} (F : ℝ) (z : ℤ) (φ : ℝ)
    (hR : 0 < R) (hT : 0 < T) :
    ∃! a : ℝ, 0 < a ∧ electrochemicalPotential μ₀ R T F z φ a = μ := by
  have hp := relativeActivity_pos μ μ₀ R T F z φ
  exact ⟨_, ⟨hp, (electrochemicalPotential_eq_iff hR hT hp).2 rfl⟩,
    fun _ ha ↦ (electrochemicalPotential_eq_iff hR hT ha.1).1 ha.2⟩

/-- At unit activity the potential is `μ₀ + z F φ`, for all parameter values. In particular
it is `μ₀` when either `φ = 0` or the species is neutral. -/
@[simp] theorem electrochemicalPotential_one (μ₀ R T F : ℝ) (z : ℤ) (φ : ℝ) :
    electrochemicalPotential μ₀ R T F z φ 1 = μ₀ + (z : ℝ) * F * φ := by
  simp [electrochemicalPotential, MembraneCable.electrochemicalPotential]

/-- For `R, T > 0`, the inferred activity is one exactly when the given `μ` equals
`μ₀ + z F φ`; the electrical offset need not vanish. -/
theorem relativeActivity_eq_one_iff {μ μ₀ R T F φ : ℝ} {z : ℤ} (hR : 0 < R) (hT : 0 < T) :
    relativeActivity μ μ₀ R T F z φ = 1 ↔ μ = μ₀ + (z : ℝ) * F * φ := by
  simpa only [electrochemicalPotential_one, eq_comm (a := (1 : ℝ)), eq_comm (b := μ)] using
    (electrochemicalPotential_eq_iff (μ := μ) (μ₀ := μ₀) (F := F) (z := z) (φ := φ)
      hR hT one_pos).symm

/-- For a positive activity attaining `μ` with positive `R`, `T`, activity is one if and only
if `μ` equals the standard potential plus the electrical offset. No sign on `F` is needed. -/
theorem activity_eq_one_iff {μ μ₀ R T F φ a : ℝ} {z : ℤ}
    (hR : 0 < R) (hT : 0 < T) (ha : 0 < a) (hμ : electrochemicalPotential μ₀ R T F z φ a = μ) :
    a = 1 ↔ μ = μ₀ + (z : ℝ) * F * φ := by
  rw [(electrochemicalPotential_eq_iff hR hT ha).1 hμ]
  exact relativeActivity_eq_one_iff hR hT

/-- At zero inner potential, the given standard chemical potential has unit relative activity.
This substitution holds even if `R T = 0`, when it is no longer an inverse law. -/
@[simp] theorem relativeActivity_standard (μ₀ R T F : ℝ) (z : ℤ) :
    relativeActivity μ₀ μ₀ R T F z 0 = 1 := by
  simp [relativeActivity]

/-- At charge zero the potential is `μ₀ + R T log a`, independent of `φ` for every real
input, and in particular for physical positive activities. -/
@[simp] theorem electrochemicalPotential_neutral (μ₀ R T F φ a : ℝ) :
    electrochemicalPotential μ₀ R T F 0 φ a = μ₀ + R * T * Real.log a := by
  simp [electrochemicalPotential, MembraneCable.electrochemicalPotential]

/-- At fixed standard state, charge and phase potential, the potential is strictly increasing
on positive activities when `R, T > 0`, with no sign assumption on `F`. -/
theorem strictMonoOn_electrochemicalPotential (μ₀ : ℝ) {R T : ℝ} (F : ℝ) (z : ℤ) (φ : ℝ)
    (hR : 0 < R) (hT : 0 < T) :
    StrictMonoOn (electrochemicalPotential μ₀ R T F z φ) (Set.Ioi 0) := by
  intro a ha b _ hab
  exact add_lt_add_left (add_lt_add_right
    (mul_lt_mul_of_pos_left (Real.log_lt_log ha hab) (mul_pos hR hT)) _) _

/-- For two positive activities of one species with the same standard state and constants,
phase 2 minus phase 1 has a chemical term `R T log (a₂ / a₁)` and an electrical term
`z F (φ₂ - φ₁)`. No sign restriction on `R`, `T` or `F` is needed for the identity. -/
theorem electrochemicalPotential_sub (μ₀ R T F : ℝ) (z : ℤ) (φ₁ φ₂ : ℝ) {a₁ a₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    electrochemicalPotential μ₀ R T F z φ₂ a₂ - electrochemicalPotential μ₀ R T F z φ₁ a₁ =
      R * T * Real.log (a₂ / a₁) + (z : ℝ) * F * (φ₂ - φ₁) := by
  rw [Real.log_div ha₂.ne' ha₁.ne']
  unfold electrochemicalPotential MembraneCable.electrochemicalPotential
  ring

/-- With a common temperature, standard potential `μ₀` and phase potential `φ`, the difference
for two positive activities of the same species is `R T log (a₂ / a₁)`, independent of `μ₀`, `φ`
and `z`. This identity holds for arbitrary real constants. -/
theorem electrochemicalPotential_sub_samePhase (μ₀ R T F : ℝ) (z : ℤ) (φ : ℝ) {a₁ a₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    electrochemicalPotential μ₀ R T F z φ a₂ - electrochemicalPotential μ₀ R T F z φ a₁ =
      R * T * Real.log (a₂ / a₁) := by
  simp [electrochemicalPotential_sub μ₀ R T F z φ φ ha₁ ha₂]

/-- Write `μ(φ, a)` for the electrochemical potential at a common temperature and standard
chemical potential. If `z ≠ 0`, `F ≠ 0`, `a₁ > 0` and `a₂ > 0`, the Galvani balance is
`μ(φ₁, a₁) = μ(φ₂, a₂) ↔ φ₂ - φ₁ = -(R * T / ((z : ℝ) * F)) * Real.log (a₂ / a₁)`.
There is no sign restriction on `R` or `T`. This characterizes equilibrium with respect to
transfer of this species, not equilibrium of the phases in all respects. -/
theorem equilibrium_iff_galvani {μ₀ R T F φ₁ φ₂ a₁ a₂ : ℝ} {z : ℤ}
    (hz : z ≠ 0) (hF : F ≠ 0) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    electrochemicalPotential μ₀ R T F z φ₁ a₁ = electrochemicalPotential μ₀ R T F z φ₂ a₂ ↔
      φ₂ - φ₁ = -(R * T / ((z : ℝ) * F)) * Real.log (a₂ / a₁) := by
  rw [electrochemicalPotential, electrochemicalPotential,
    MembraneCable.electrochemicalPotential_eq_iff (mul_ne_zero (Int.cast_ne_zero.mpr hz) hF)
      ha₁ ha₂, MembraneCable.nernstPotential, neg_mul, ← neg_sub φ₁ φ₂, neg_inj]

/-- Replacing `μ₀` by `μ₀'` multiplies the inferred activity by `exp ((μ₀ - μ₀') / (R T))`,
a positive factor independent of `μ`, `φ` and `z`. The identity holds for all inputs. -/
theorem relativeActivity_changeStandard (μ μ₀ μ₀' R T F : ℝ) (z : ℤ) (φ : ℝ) :
    relativeActivity μ μ₀' R T F z φ =
      Real.exp ((μ₀ - μ₀') / (R * T)) * relativeActivity μ μ₀ R T F z φ := by
  unfold relativeActivity
  rw [← Real.exp_add, ← add_div]
  congr 2
  ring

/-- At fixed `R` and `T`, changing the common standard potential of two states of one species
preserves the ratio of their activities. The given `μ` and `φ` may differ between states;
no sign restrictions on the parameters are required. -/
theorem relativeActivity_ratio_changeStandard (μ₁ μ₂ μ₀ μ₀' R T F : ℝ) (z : ℤ) (φ₁ φ₂ : ℝ) :
    relativeActivity μ₂ μ₀' R T F z φ₂ / relativeActivity μ₁ μ₀' R T F z φ₁ =
      relativeActivity μ₂ μ₀ R T F z φ₂ / relativeActivity μ₁ μ₀ R T F z φ₁ := by
  rw [relativeActivity_changeStandard μ₂ μ₀ μ₀', relativeActivity_changeStandard μ₁ μ₀ μ₀']
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

/-- For positive concentration `c` and reference concentration `c₀`, evaluating the potential
at the dimensionless ideal-dilute activity `c / c₀` absorbs `-R T log c₀` into the standard
value of the concentration formula. The algebra does not require positive `R`, `T` or `F`. -/
theorem electrochemicalPotential_concentration_ratio (μ₀ R T F : ℝ) (z : ℤ) (φ : ℝ)
    {c c₀ : ℝ} (hc : 0 < c) (hc₀ : 0 < c₀) :
    electrochemicalPotential μ₀ R T F z φ (c / c₀) =
      electrochemicalPotential (μ₀ - R * T * Real.log c₀) R T F z φ c := by
  unfold electrochemicalPotential MembraneCable.electrochemicalPotential
  rw [Real.log_div hc.ne' hc₀.ne']
  ring

/-- On the molality scale at standard pressure, with positive activity `a`, molality `m` and
reference molality `m₀` (one mole per kilogram), the coefficient is `γ = a m₀ / m`.
The formula is total on reals, returning zero at `m = 0`, not a physical coefficient there. -/
noncomputable def molalityActivityCoefficient (a m m₀ : ℝ) : ℝ := a * m₀ / m

/-- Positive activity, molality and reference molality give a positive molality coefficient. -/
theorem molalityActivityCoefficient_pos {a m m₀ : ℝ} (ha : 0 < a) (hm : 0 < m) (hm₀ : 0 < m₀) :
    0 < molalityActivityCoefficient a m m₀ := div_pos (mul_pos ha hm₀) hm

/-- For positive `m` and `m₀`, the standard-pressure relation `a = γ m / m₀` determines `γ`
exactly as the molality coefficient. The equivalence holds for arbitrary real `a` and `γ`. -/
theorem activity_eq_iff_molalityActivityCoefficient {a γ m m₀ : ℝ} (hm : 0 < m) (hm₀ : 0 < m₀) :
    a = γ * m / m₀ ↔ γ = molalityActivityCoefficient a m m₀ := by
  rw [molalityActivityCoefficient, eq_div_iff hm₀.ne', eq_div_iff hm.ne', eq_comm]

/-- Multiplying a positive activity by a positive factor `k` adds `R T log k` to its potential,
for any real constants. In particular a supplied pressure factor gives this exact correction;
setting it to one away from standard pressure is an approximation, not an identity. -/
theorem electrochemicalPotential_mul_activity (μ₀ R T F : ℝ) (z : ℤ) (φ : ℝ) {k a : ℝ}
    (hk : 0 < k) (ha : 0 < a) :
    electrochemicalPotential μ₀ R T F z φ (k * a) - electrochemicalPotential μ₀ R T F z φ a =
      R * T * Real.log k := by
  rw [electrochemicalPotential_sub_samePhase μ₀ R T F z φ ha (mul_pos hk ha),
    mul_div_cancel_right₀ _ ha.ne']

open Filter Topology

/-- At standard pressure, solute `i` is *ideal-dilute* on the molality scale when
`lim_{m → 0} (a m * m₀ / (m i)) = 1`, where the limit is taken with `m i > 0` and
`m j ≥ 0` for every `j`. The physical reference molality `m₀` is positive; the predicate
is defined for any real `m₀` and does not assert that every solution has this limit. -/
def IsIdealDilute {ι : Type*} (i : ι) (a : (ι → ℝ) → ℝ) (m₀ : ℝ) : Prop :=
  Tendsto (fun m ↦ molalityActivityCoefficient (a m) (m i) m₀)
    (𝓝[{m | 0 < m i ∧ ∀ j, 0 ≤ m j}] (0 : ι → ℝ)) (𝓝 1)

/-- At standard pressure with `m₀ > 0`, suppose solute `i` is ideal-dilute and `a` is positive
whenever `m i > 0` and all molalities are nonnegative. As those compositions tend to zero, the
potential error from replacing `a` by `m i / m₀` tends to zero, even along a face where a
co-solute is absent. The standard state and `φ` are fixed; `R`, `T`, `F` are arbitrary. -/
theorem IsIdealDilute.tendsto_potential_sub {ι : Type*} {i : ι} {a : (ι → ℝ) → ℝ} {m₀ : ℝ}
    (h : IsIdealDilute i a m₀) (hm₀ : 0 < m₀) (ha : ∀ m, 0 < m i → (∀ j, 0 ≤ m j) → 0 < a m)
    (μ₀ R T F : ℝ) (z : ℤ) (φ : ℝ) :
    Tendsto (fun m ↦ electrochemicalPotential μ₀ R T F z φ (a m) -
      electrochemicalPotential μ₀ R T F z φ (m i / m₀))
      (𝓝[{m | 0 < m i ∧ ∀ j, 0 ≤ m j}] (0 : ι → ℝ)) (𝓝 0) := by
  have hlog := (Filter.Tendsto.log h one_ne_zero).const_mul (R * T)
  simp only [Real.log_one, mul_zero] at hlog
  apply hlog.congr'
  filter_upwards [self_mem_nhdsWithin] with m hm
  rw [electrochemicalPotential_sub_samePhase μ₀ R T F z φ (div_pos hm.1 hm₀) (ha m hm.1 hm.2),
    div_div_eq_mul_div]
  rfl

end Domains.Chemistry.Thermodynamics.RelativeActivityPotential
