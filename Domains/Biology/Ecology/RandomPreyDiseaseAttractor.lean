/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.RandomPreyDiseaseBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith

/-! # Driving flow, pullback attraction, and the prey-only section

Attraction is pullback attraction of tempered families. It is not pathwise
forward convergence to a fixed state when recruitment continues to vary.

Source: de Jesus, Silva and Vilarinho, <https://arxiv.org/abs/2007.10188v1>,
§2, Definitions 1–4 and §4.2.1.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace Domains.Biology.Ecology.RandomPreyDisease

/-- A metric dynamical system: a jointly measurable real-time flow preserving
a probability measure. Negative times are required for pullback attraction.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, §2. -/
structure NoiseFlow (Ω : Type*) [MeasurableSpace Ω] where
  law : Measure Ω
  probability : IsProbabilityMeasure law
  shift : ℝ → Ω → Ω
  measurable_shift : Measurable (Function.uncurry shift)
  shift_zero : ∀ ω, shift 0 ω = ω
  shift_add : ∀ t s ω, shift (t + s) ω = shift t (shift s ω)
  preserving : ∀ t, MeasurePreserving (shift t) law law

/-- The bounded recruitment observable and its continuous sample paths (H3).
The same deterministic bounds apply to all realizations and times.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, (H3) and Eq. (6). -/
structure BoundedRecruitment {Ω : Type*} [MeasurableSpace Ω] (θ : NoiseFlow Ω) where
  band : RecruitmentRange
  recruitment : Ω → ℝ
  measurable_recruitment : Measurable recruitment
  range : ∀ ω, lower band ≤ recruitment ω ∧ recruitment ω ≤ upper band
  continuous_path : ∀ ω, Continuous fun t : ℝ => recruitment (θ.shift t ω)

/-- A trajectory solves the ordinary differential equation on the forward ray.
The derivative at time zero is from the right.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Theorems 1 and 3. -/
def Solves {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : Set E)
    (F : ℝ → E → E) (x : E) (u : ℝ → E) : Prop :=
  u 0 = x ∧ ∀ t ≥ 0, u t ∈ D ∧ HasDerivWithinAt u (F t (u t)) (Ici 0) t

/-- A measurable continuous-in-state forward cocycle satisfying its indicated
pathwise equation from every point of the phase space. The state domain, not
all of the surrounding Euclidean space, is the phase space.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, §2 and Theorems 1 and 3. -/
structure SolutionCocycle {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (θ : NoiseFlow Ω) (D : Set E)
    (F : Ω → ℝ → E → E) where
  evolve : ℝ≥0 → Ω → E → E
  measurable_evolve : Measurable (fun z : ℝ≥0 × Ω × ↥D => evolve z.1 z.2.1 z.2.2.val)
  continuous_state : ∀ t ω, ContinuousOn (evolve t ω) D
  cocycle : ∀ t s ω x, x ∈ D →
    evolve (t + s) ω x = evolve t (θ.shift s ω) (evolve s ω x)
  equation : ∀ ω x, x ∈ D → Solves D (F ω) x (fun t => evolve t.toNNReal ω x)

/-- The graph of the sections is a measurable random set.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Definition 1. -/
def IsRandomSet {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (A : Ω → Set E) : Prop :=
  MeasurableSet {z : Ω × E | z.2 ∈ A z.1}

/-- An admissible family of initial sets is a measurable random family in the
phase space, bounded sectionwise, and subexponential along past shifts. The
smallness is uniform over each past section. Empty sections satisfy it vacuously.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Definitions 1–2. -/
def Tempered {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [NormedAddCommGroup E]
    (θ : NoiseFlow Ω) (D : Set E) (A : Ω → Set E) : Prop :=
  IsRandomSet A ∧ (∀ ω, A ω ⊆ D ∧ Bornology.IsBounded (A ω)) ∧
    ∀ᵐ ω ∂θ.law, ∀ a > (0 : ℝ), ∀ ε > (0 : ℝ),
      ∀ᶠ t : ℝ≥0 in atTop, ∀ x ∈ A (θ.shift (-(t : ℝ)) ω), Real.exp (-a * t) * ‖x‖ < ε

/-- A fixed set absorbs tempered families in pullback time, for almost every
realization. It need not contain arbitrary initial states at time zero.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Definition 3 and Proposition 3. -/
def PullbackAbsorbs {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [NormedAddCommGroup E]
    (θ : NoiseFlow Ω) (D K : Set E) (φ : ℝ≥0 → Ω → E → E) : Prop :=
  ∀ B : Ω → Set E, Tempered θ D B → ∀ᵐ ω ∂θ.law,
    ∀ᶠ t : ℝ≥0 in atTop, ∀ x ∈ B (θ.shift (-(t : ℝ)) ω), φ t (θ.shift (-(t : ℝ)) ω) x ∈ K

/-- A compact, invariant, tempered random family that pullback attracts every
other tempered family. The distance comparison is one-sided: all pulled-back
points approach the section, not conversely.

Derived here expressing the uniform Hausdorff semidistance condition via epsilon
neighborhoods, avoiding empty-set or unbounded real infimum conventions.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Definition 4 and Theorem 2. -/
def IsGlobalAttractor {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [NormedAddCommGroup E]
    (θ : NoiseFlow Ω) (D : Set E) (φ : ℝ≥0 → Ω → E → E) (A : Ω → Set E) : Prop :=
  Tempered θ D A ∧ (∀ ω, (A ω).Nonempty ∧ IsCompact (A ω)) ∧
    (∀ᵐ ω ∂θ.law, ∀ t : ℝ≥0, φ t ω '' A ω = A (θ.shift t ω)) ∧
    ∀ B : Ω → Set E, Tempered θ D B → ∀ᵐ ω ∂θ.law, ∀ ε > (0 : ℝ),
      ∀ᶠ t : ℝ≥0 in atTop, ∀ x ∈ B (θ.shift (-(t : ℝ)) ω),
        ∃ y ∈ A ω, dist (φ t (θ.shift (-(t : ℝ)) ω) x) y < ε

/-- The predator-free state space and the total-population band of Proposition 6.
The band is used with strictly positive slack no larger than `Λˡ/c`.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Propositions 6–7. -/
def siRegion (p : Rates) (q : RecruitmentRange) (δ : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ lower q / p.c - δ ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ upper q / p.mu + δ}

/-- The prey-only pullback equilibrium uses the integrable kernel `exp(μ s)`
on negative times. The source prints the opposite sign in Eq. (23).

Derived here by shifting the usual forward variation-of-constants formula.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Eqs. (8), (22)–(23). -/
noncomputable def susceptibleEquilibrium {Ω : Type*} [MeasurableSpace Ω] {θ : NoiseFlow Ω}
    (q : BoundedRecruitment θ) (p : Rates) (ω : Ω) : ℝ :=
  ∫ s in Iic (0 : ℝ), q.recruitment (θ.shift s ω) * Real.exp (p.mu * s)

/-- The equilibrium integral exists for every realization and is between the
two constant-recruitment equilibria. No positivity of the noise variation
itself is needed; constant sample paths satisfy the same result.

Derived here by comparison with the integrable positive exponential kernel.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, §4.2.1 and Eq. (23)
with the exponential sign corrected.
-/
theorem susceptibleEquilibrium_bounds {Ω : Type*} [MeasurableSpace Ω] {θ : NoiseFlow Ω}
    (q : BoundedRecruitment θ) (p : Rates) (ω : Ω) :
    IntegrableOn (fun s : ℝ => q.recruitment (θ.shift s ω) * Real.exp (p.mu * s)) (Iic 0) ∧
      susceptibleEquilibrium q p ω ∈ Icc (lower q.band / p.mu) (upper q.band / p.mu) := by
  let k : ℝ → ℝ := fun s => Real.exp (p.mu * s)
  let a : ℝ → ℝ := fun s => q.recruitment (θ.shift s ω) * k s
  have hlo : 0 < lower q.band := mul_pos q.band.center_pos (sub_pos.mpr q.band.amplitude_lt_one)
  have hk : IntegrableOn k (Iic 0) := integrableOn_exp_mul_Iic p.mu_pos 0
  have hh : ∀ s : ℝ, lower q.band * k s ≤ a s ∧ a s ≤ upper q.band * k s := fun s =>
    ⟨mul_le_mul_of_nonneg_right (q.range (θ.shift s ω)).1 (Real.exp_pos _).le,
      mul_le_mul_of_nonneg_right (q.range (θ.shift s ω)).2 (Real.exp_pos _).le⟩
  have ha : IntegrableOn a (Iic 0) := by
    apply (hk.const_mul (upper q.band)).mono'
    · exact ((q.continuous_path ω).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · exact ae_of_all _ fun s => by
        have hp := (mul_nonneg hlo.le (Real.exp_pos _).le).trans (hh s).1
        rw [Real.norm_eq_abs, abs_of_nonneg hp]
        exact (hh s).2
  have hi : (∫ s in Iic (0 : ℝ), k s) = 1 / p.mu := by
    simp [k, integral_exp_mul_Iic p.mu_pos]
  change IntegrableOn a (Iic 0) ∧ (∫ s in Iic (0 : ℝ), a s) ∈ _
  refine ⟨ha, ?_, ?_⟩
  · have h := setIntegral_mono_on (hk.const_mul (lower q.band)) ha measurableSet_Iic
      (fun s _ => (hh s).1)
    rw [integral_const_mul, hi] at h
    simpa [div_eq_mul_inv] using h
  · have h := setIntegral_mono_on ha (hk.const_mul (upper q.band)) measurableSet_Iic
      (fun s _ => (hh s).2)
    rw [integral_const_mul, hi] at h
    simpa [div_eq_mul_inv] using h

/-- With constant recruitment along a realization, the equilibrium is the ordinary
constant-input equilibrium `load/μ`. This includes the zero-variation case.

Derived here by evaluating the corrected exponential integral.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Eqs. (22)–(23).
-/
theorem susceptibleEquilibrium_constant {Ω : Type*} [MeasurableSpace Ω] {θ : NoiseFlow Ω}
    (q : BoundedRecruitment θ) (p : Rates) (ω : Ω) (load : ℝ)
    (h : ∀ s, q.recruitment (θ.shift s ω) = load) : susceptibleEquilibrium q p ω = load / p.mu := by
  unfold susceptibleEquilibrium
  simp_rw [h]
  rw [integral_const_mul, integral_exp_mul_Iic p.mu_pos 0]
  simp [div_eq_mul_inv]

end Domains.Biology.Ecology.RandomPreyDisease
