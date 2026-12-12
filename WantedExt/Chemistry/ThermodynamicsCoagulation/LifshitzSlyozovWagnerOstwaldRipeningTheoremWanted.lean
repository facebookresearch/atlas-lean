/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # The Lifshitz–Slyozov–Wagner Ostwald ripening coarsening theorem -/

@[expose] public section

namespace WantedExt.Chemistry.ThermodynamicsCoagulation

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- The mean radius `R̄ = ∫ R dμ / ∫ dμ` of a finite measure `μ` of particle radii. -/
noncomputable def lswMeanRadius (μ : Measure ℝ) : ℝ :=
  (∫ R, R ∂μ) / (μ univ).toReal

/-- The largest particle radius `R_max = inf {R | μ((R, ∞)) = 0}` of a radius distribution. -/
noncomputable def lswMaxRadius (μ : Measure ℝ) : ℝ :=
  sInf {R : ℝ | μ (Ioi R) = 0}

/-- The LSW growth velocity `v(R) = (α / R) (1 / R̄ - 1 / R)` of a particle of radius `R` when the
mean radius is `R̄`. -/
noncomputable def lswVelocity (α Rbar R : ℝ) : ℝ :=
  α / R * (1 / Rbar - 1 / R)

/-- `μ : [0, ∞) → Measure ℝ` is a measure-valued weak solution of the LSW equations
`∂_t f + ∂_R (v(t, R) f) = 0`, `v(t, R) = (α / R) (1 / R̄(t) - 1 / R)`, with particles removed when
they reach `R = 0`: for `t ≥ 0`, `μ t` is a finite measure on `(0, ∞)` with positive total number
and finite first and third moments (`R̄(t)` is its mean radius), and for every `C¹` test function
`φ` with compact support in `(0, ∞)` the map `s ↦ ∫ φ' v(s, ·) dμ_s` is integrable on `[0, t]`
and `∫ φ dμ_t = ∫ φ dμ_0 + ∫_0^t ∫ φ'(R) v(s, R) dμ_s(R) ds`. Test functions vanishing near
`R = 0` encode the removal of particles at `R = 0`. -/
structure IsLSWWeakSolution (α : ℝ) (μ : ℝ → Measure ℝ) : Prop where
  /-- Each `μ t` is a finite measure. -/
  finite : ∀ t, 0 ≤ t → IsFiniteMeasure (μ t)
  /-- Radii are positive. -/
  nonpos_null : ∀ t, 0 ≤ t → μ t (Iic 0) = 0
  /-- The number of particles is positive. -/
  pos : ∀ t, 0 ≤ t → 0 < μ t univ
  /-- The mean radius is defined. -/
  first_moment : ∀ t, 0 ≤ t → Integrable (fun R => R) (μ t)
  /-- The total volume `∫ R³ dμ_t` is finite. -/
  third_moment : ∀ t, 0 ≤ t → Integrable (fun R => R ^ 3) (μ t)
  /-- The weak form of the transport equation. -/
  weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
    ∀ t, 0 ≤ t →
      IntegrableOn (fun s => ∫ R, deriv φ R * lswVelocity α (lswMeanRadius (μ s)) R ∂(μ s))
        (Icc 0 t) ∧
      ∫ R, φ R ∂(μ t) = ∫ R, φ R ∂(μ 0) + ∫ s in (0 : ℝ)..t,
        ∫ R, deriv φ R * lswVelocity α (lswMeanRadius (μ s)) R ∂(μ s)

/-- The self-similar radius distribution `f(R) dR` with `f(R) = R̄^{-4} F(R / R̄)` for a profile
`F` and mean-radius scale `R̄`; the exponent `4` keeps `∫ R³ f dR = ∫ z³ F(z) dz` independent of
`R̄`. -/
noncomputable def lswSelfSimilarMeasure (F : ℝ → ℝ) (Rbar : ℝ) : Measure ℝ :=
  volume.withDensity fun R => ENNReal.ofReal (Rbar⁻¹ ^ 4 * F (R / Rbar))

/-- The coarsening law `R̄(t) = (R̄(0)³ + κ t)^{1/3}`. -/
noncomputable def lswCoarseningLaw (R₀ κ t : ℝ) : ℝ :=
  (R₀ ^ 3 + κ * t) ^ ((1 : ℝ) / 3)

/-- `F` is a self-similar LSW profile with coarsening rate `κ > 0`: `F ≥ 0` is not identically
zero, vanishes outside a bounded interval `(0, z_max)`, is measurable and continuous on
`(0, z_max)` (so `F` is determined pointwise by the density `F(z) dz`, not only almost
everywhere), and for every `R̄(0) > 0` the family
`f(t, R) = R̄(t)^{-4} F(R / R̄(t))` with `R̄(t)³ = R̄(0)³ + κ t` is a weak LSW solution whose mean
radius is `R̄(t)`. -/
def IsLSWSelfSimilarProfile (α κ : ℝ) (F : ℝ → ℝ) : Prop :=
  0 < κ ∧ (∀ z, 0 ≤ F z) ∧ (∃ z, F z ≠ 0) ∧
  (∃ zmax : ℝ, 0 < zmax ∧ (∀ z, F z ≠ 0 → z ∈ Ioo 0 zmax) ∧ Measurable F ∧
    ContinuousOn F (Ioo 0 zmax)) ∧
  ∀ R₀ : ℝ, 0 < R₀ →
    IsLSWWeakSolution α (fun t => lswSelfSimilarMeasure F (lswCoarseningLaw R₀ κ t)) ∧
    ∀ t, 0 ≤ t →
      lswMeanRadius (lswSelfSimilarMeasure F (lswCoarseningLaw R₀ κ t)) = lswCoarseningLaw R₀ κ t

/-- The rescaled distribution at time `t`: the image of `μ_t` under `R ↦ R / R̄(t)`, multiplied
by `R̄(t)³`, i.e. the measure with density `z ↦ R̄(t)⁴ f(t, z R̄(t))` when `μ_t = f(t, R) dR`. It
has total volume `∫ z³ = ∫ R³ dμ_t`, and equals `F(z) dz` along a self-similar solution. -/
noncomputable def lswRescaled (μ : ℝ → Measure ℝ) (t : ℝ) : Measure ℝ :=
  ENNReal.ofReal (lswMeanRadius (μ t) ^ 3) • (μ t).map (fun R => R / lswMeanRadius (μ t))

/-- The rescaled distributions converge (vaguely, against continuous compactly supported test
functions) to the profile `F`, i.e. to the measure `F(z) dz`. -/
def LSWRescaledConvergesTo (μ : ℝ → Measure ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g →
    Tendsto (fun t => ∫ z, g z ∂(lswRescaled μ t)) atTop (𝓝 (∫ z, g z * F z))

/-- The number `ψ(s) = μ((R_max - s, R_max])` of particles within distance `s` of the largest
radius `R_max`. -/
noncomputable def lswTipMass (μ : Measure ℝ) (Rmax s : ℝ) : ℝ :=
  (μ (Ioc (Rmax - s) Rmax)).toReal

/-- `ψ` is regularly varying at `0⁺` with exponent `p`: `ψ(λ s) / ψ(s) → λ^p` as `s → 0⁺` for
every `λ > 0`. -/
def IsRegularlyVaryingAtZero (ψ : ℝ → ℝ) (p : ℝ) : Prop :=
  ∀ lam : ℝ, 0 < lam → Tendsto (fun s => ψ (lam * s) / ψ s) (𝓝[>] 0) (𝓝 (lam ^ p))

/-- The initial radius distribution `μ₀` has compact support with largest radius `R_max > 0`:
`μ₀((R_max, ∞)) = 0` and `μ₀((R_max - s, R_max]) > 0` for every `s > 0`. -/
def HasMaxRadius (μ₀ : Measure ℝ) (Rmax : ℝ) : Prop :=
  0 < Rmax ∧ μ₀ (Ioi Rmax) = 0 ∧ ∀ s, 0 < s → 0 < μ₀ (Ioc (Rmax - s) Rmax)

/-- **The Lifshitz–Slyozov–Wagner theorem (self-similar solutions).** Let `α > 0`. There is a
distinguished self-similar profile `F_*` with coarsening law `R̄(t)³ = R̄(0)³ + (4/9) α t`, whose
profile is positive and smooth on `(0, 3/2)`, vanishes on `[3/2, ∞)` (so the largest particle has
radius `(3/2) R̄(t)`), and decays to `0` faster than any power of `3/2 - z` as `z ↑ 3/2`. Every
self-similar profile with bounded support is either a positive multiple of `F_*` (with the rate
`(4/9) α`), or has a coarsening rate `κ ≠ (4/9) α` (so `R̄(t) ∼ t^{1/3}` with a different
constant), is positive on `(0, z_max)`, vanishes on `[z_max, ∞)`, and behaves like a power of the
distance to the edge: `F(z) / (z_max - z)^q → A > 0` as `z ↑ z_max` for some real `q`.

Sources: I. M. Lifshitz and V. V. Slyozov, *The kinetics of precipitation from supersaturated
solid solutions*, Journal of Physics and Chemistry of Solids 19 (1961), no. 1–2, 35–50,
https://doi.org/10.1016/0022-3697(61)90054-3; C. Wagner, *Theorie der Alterung von
Niederschlägen durch Umlösen (Ostwald-Reifung)*, Zeitschrift für Elektrochemie, Berichte der
Bunsengesellschaft für physikalische Chemie 65 (1961), no. 7–8, 581–591,
https://doi.org/10.1002/bbpc.19610650704; B. Niethammer and R. L. Pego, *Non-self-similar
behavior in the LSW theory of Ostwald ripening*, Journal of Statistical Physics 95 (1999),
no. 5–6, 867–902, https://doi.org/10.1023/a:1004546215920. -/
public theorem_wanted lsw_self_similar_solutions (α : ℝ) (hα : 0 < α) :
    ∃ Fstar : ℝ → ℝ, IsLSWSelfSimilarProfile α (4 / 9 * α) Fstar ∧
      (∀ z ∈ Ioo (0 : ℝ) (3 / 2), 0 < Fstar z) ∧ ContDiffOn ℝ ∞ Fstar (Ioo 0 (3 / 2)) ∧
      (∀ z : ℝ, 3 / 2 ≤ z → Fstar z = 0) ∧
      (∀ k : ℕ, Tendsto (fun z => Fstar z / (3 / 2 - z) ^ k) (𝓝[<] (3 / 2)) (𝓝 0)) ∧
      ∀ (κ : ℝ) (F : ℝ → ℝ), IsLSWSelfSimilarProfile α κ F →
        (κ = 4 / 9 * α ∧ ∃ c : ℝ, 0 < c ∧ ∀ z, F z = c * Fstar z) ∨
        (κ ≠ 4 / 9 * α ∧ ∃ zmax q A : ℝ, 0 < zmax ∧ 0 < A ∧ (∀ z, zmax ≤ z → F z = 0) ∧
          (∀ z ∈ Ioo 0 zmax, 0 < F z) ∧
          Tendsto (fun z => F z / (zmax - z) ^ q) (𝓝[<] zmax) (𝓝 A))

/-- **Niethammer–Pego (a): no convergence to the classical profile.** Let `α > 0` and let `μ` be
a weak LSW solution whose initial distribution has compact support with largest radius `R_max`
and whose number of particles near `R_max` is comparable to a finite power of the distance to
`R_max`: `μ₀((R_max - s, R_max]) ≥ a s^p` for `0 < s ≤ R_max`, some `a > 0`, `p ∈ [0, ∞)`. Then
the rescaled distributions do not converge to any self-similar profile with the classical rate
`(4/9) α` (that is, to any positive multiple of the classical profile `F_*`). In particular this
holds when the initial density behaves like a finite power of `R_max - R` near `R_max`.

Source: B. Niethammer and R. L. Pego, *Non-self-similar behavior in the LSW theory of Ostwald
ripening*, Journal of Statistical Physics 95 (1999), no. 5–6, 867–902,
https://doi.org/10.1023/a:1004546215920. -/
public theorem_wanted niethammerPego_no_classical_limit (α : ℝ) (hα : 0 < α)
    (μ : ℝ → Measure ℝ) (hμ : IsLSWWeakSolution α μ) (Rmax : ℝ) (hR : HasMaxRadius (μ 0) Rmax)
    (a p : ℝ) (ha : 0 < a) (hp : 0 ≤ p)
    (htip : ∀ s ∈ Ioc 0 Rmax, a * s ^ p ≤ lswTipMass (μ 0) Rmax s)
    (F : ℝ → ℝ) (hF : IsLSWSelfSimilarProfile α (4 / 9 * α) F) :
    ¬ LSWRescaledConvergesTo μ F

/-- **Niethammer–Pego (b): power-law self-similar profiles.** Let `α > 0` and let `F` be a
self-similar profile with rate `κ ≠ (4/9) α`, positive on `(0, z_max)` and vanishing on
`[z_max, ∞)`, whose tip mass is a power: `(∫_{z_max - s}^{z_max} F) / s^p → A > 0` as `s → 0⁺`,
for some exponent `p > 0`.
For every weak LSW solution `μ` whose initial distribution has compact support with largest
radius `R_max`:

1. (necessary condition) if the rescaled distributions converge to a positive multiple of `F`,
   then the initial tip mass `s ↦ μ₀((R_max - s, R_max])` is regularly varying at `0⁺` with
   exponent `p`;
2. (convergence criterion) if the initial tip mass is regularly varying at `0⁺` with exponent `p`
   and the ratio `R_max(t) / R̄(t)` of the largest to the mean radius converges as `t → ∞`, then
   the rescaled distributions converge to a positive multiple of `F`.

Regular variation is invariant under the smooth change from radius to volume near `R_max > 0`, so
the condition is the same in the volume variable used by the source.

Source: B. Niethammer and R. L. Pego, *Non-self-similar behavior in the LSW theory of Ostwald
ripening*, Journal of Statistical Physics 95 (1999), no. 5–6, 867–902,
https://doi.org/10.1023/a:1004546215920. -/
public theorem_wanted niethammerPego_power_law_profiles (α : ℝ) (hα : 0 < α) (κ : ℝ)
    (hκ : κ ≠ 4 / 9 * α) (F : ℝ → ℝ) (hF : IsLSWSelfSimilarProfile α κ F) (zmax p A : ℝ)
    (hzmax : 0 < zmax) (hFz : ∀ z, zmax ≤ z → F z = 0) (hFpos : ∀ z ∈ Ioo 0 zmax, 0 < F z)
    (hp : 0 < p) (hA : 0 < A)
    (hFtip : Tendsto (fun s => (∫ z in (zmax - s)..zmax, F z) / s ^ p) (𝓝[>] 0) (𝓝 A))
    (μ : ℝ → Measure ℝ) (hμ : IsLSWWeakSolution α μ) (Rmax : ℝ)
    (hR : HasMaxRadius (μ 0) Rmax) :
    ((∃ c : ℝ, 0 < c ∧ LSWRescaledConvergesTo μ (fun z => c * F z)) →
      IsRegularlyVaryingAtZero (lswTipMass (μ 0) Rmax) p) ∧
    (IsRegularlyVaryingAtZero (lswTipMass (μ 0) Rmax) p →
      (∃ L : ℝ, Tendsto (fun t => lswMaxRadius (μ t) / lswMeanRadius (μ t)) atTop (𝓝 L)) →
      ∃ c : ℝ, 0 < c ∧ LSWRescaledConvergesTo μ (fun z => c * F z))

/-- **Niethammer–Pego (c): non-self-similar behavior.** For `α > 0` there is a compactly supported
initial radius distribution `μ₀` (a finite measure on `(0, ∞)` with positive mass, finite first
and third moments and a largest radius) from which a weak LSW solution starts, and such that for
every weak LSW solution starting from `μ₀` the rescaled distributions converge to no self-similar
profile.

Source: B. Niethammer and R. L. Pego, *Non-self-similar behavior in the LSW theory of Ostwald
ripening*, Journal of Statistical Physics 95 (1999), no. 5–6, 867–902,
https://doi.org/10.1023/a:1004546215920. -/
public theorem_wanted niethammerPego_non_self_similar (α : ℝ) (hα : 0 < α) :
    ∃ μ₀ : Measure ℝ, IsFiniteMeasure μ₀ ∧ μ₀ (Iic 0) = 0 ∧ 0 < μ₀ univ ∧
      Integrable (fun R => R) μ₀ ∧ Integrable (fun R => R ^ 3) μ₀ ∧
      (∃ Rmax : ℝ, HasMaxRadius μ₀ Rmax) ∧
      (∃ μ : ℝ → Measure ℝ, IsLSWWeakSolution α μ ∧ μ 0 = μ₀) ∧
      ∀ μ : ℝ → Measure ℝ, IsLSWWeakSolution α μ → μ 0 = μ₀ →
        ∀ (κ : ℝ) (F : ℝ → ℝ), IsLSWSelfSimilarProfile α κ F → ¬ LSWRescaledConvergesTo μ F

end WantedExt.Chemistry.ThermodynamicsCoagulation
