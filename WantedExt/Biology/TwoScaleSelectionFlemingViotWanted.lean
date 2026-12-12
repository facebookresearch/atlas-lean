/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Diffusion.WrightFisher
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Order.Cadlag

@[expose] public section

namespace WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology unitInterval NNReal ENNReal

/-- Probability measures on `[0,1]`, with the Lévy–Prokhorov metric, which metrizes
weak convergence on this compact interval. -/
abbrev State := LevyProkhorov (ProbabilityMeasure unitInterval)

noncomputable instance : MeasurableSpace State := borel State
instance : BorelSpace State := ⟨rfl⟩

/-- A configuration of `m` groups of `n` individuals: a map assigning to each group `i < m` the
number `x i ∈ {0, …, n}` of its type-G individuals. -/
abbrev Configuration (m n : ℕ+) := Fin (m : ℕ) → Fin ((n : ℕ) + 1)

/-- Type-G fraction in a group with `k` type-G individuals. -/
noncomputable def position (n : ℕ+) (k : Fin ((n : ℕ) + 1)) : unitInterval :=
  ⟨(k.val : ℝ) / (n : ℝ), by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · apply (div_le_one₀ (by exact_mod_cast n.pos)).2
      exact_mod_cast Nat.le_of_lt_succ k.isLt⟩

/-- The empirical probability measure of the group fractions. -/
noncomputable def empirical (m n : ℕ+) (x : Configuration m n) : State :=
  LevyProkhorov.ofMeasure
    ⟨(m : ℝ≥0∞)⁻¹ • ∑ i : Fin (m : ℕ), Measure.dirac (position n (x i)), by
      constructor
      simp [ENNReal.inv_mul_cancel, PNat.ne_zero]⟩

/-- Continuous-time jump generator before accelerating time: within-group upward
rate `k(n-k)/n`, downward rate `(1+s)k(n-k)/n`, and donor-to-recipient group replacement
rate `w(1+r*k/n)/m`. Boundary transitions have rate zero. -/
noncomputable def particleGenerator (m n : ℕ+) (w s r : ℝ)
    (F : Configuration m n → ℝ) (x : Configuration m n) : ℝ :=
  (∑ i : Fin (m : ℕ),
    let k := (x i).val
    let a := (k : ℝ) * ((n : ℝ) - k) / (n : ℝ)
    a * (F (Function.update x i (Fin.ofNat ((n : ℕ) + 1) (k + 1))) - F x) +
      (1 + s) * a *
        (F (Function.update x i (Fin.ofNat ((n : ℕ) + 1) (k - 1))) - F x)) +
  ∑ i : Fin (m : ℕ), ∑ j : Fin (m : ℕ),
    w * (1 + r * (position n (x i) : ℝ)) / (m : ℝ) *
      (F (Function.update x j (x i)) - F x)

/-- Measure-valued càdlàg paths on a finite time interval. -/
def DPath (T : ℝ≥0) :=
  {p : Set.Icc (0 : ℝ≥0) T → State // IsCadlag p}

/-- J1 distance: optimize uniform time and state distances over increasing bijections. -/
noncomputable def j1EDist (T : ℝ≥0) (p q : DPath T) : ℝ≥0∞ :=
  ⨅ φ : Set.Icc (0 : ℝ≥0) T ≃o Set.Icc (0 : ℝ≥0) T,
    max (⨆ t, edist (φ t) t) (⨆ t, edist (p.val t) (q.val (φ t)))

noncomputable instance (T : ℝ≥0) : TopologicalSpace (DPath T) :=
  TopologicalSpace.generateFrom
    {B | ∃ p : DPath T, ∃ ε : ℝ≥0∞, 0 < ε ∧ B = {q | j1EDist T p q < ε}}

noncomputable instance (T : ℝ≥0) : MeasurableSpace (DPath T) := borel (DPath T)
instance (T : ℝ≥0) : BorelSpace (DPath T) := ⟨rfl⟩

/-- Continuous measure-valued paths on nonnegative time. -/
abbrev CPath := C(ℝ≥0, State)

/-- Restrict a continuous path to a càdlàg path on `[0,T]`. -/
noncomputable def restrictPath (T : ℝ≥0) (p : CPath) : DPath T :=
  ⟨fun t => p (t : ℝ≥0), (p.continuous.comp continuous_subtype_val).isCadlag⟩

/-- Pairing of a real test function with a probability measure. -/
noncomputable def pairing (f : ℝ → ℝ) (ν : State) : ℝ :=
  ∫ x : unitInterval, f (x : ℝ) ∂(ν.toMeasure : Measure unitInterval)

/-- The operator `A f(x) = x(1 - x)(f''(x) - σ f'(x))` on `[0, 1]`, that is `2 L_{-σ/2}` for the
Wright–Fisher generator `L_s f(x) = x(1 - x)/2 · f''(x) + s x(1 - x) f'(x)`. -/
noncomputable def mutation (sigma : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * MathlibExt.Biology.PopulationGenetics.Diffusion.generator (-sigma / 2) f x

/-- `∬ f(x)g(y) Q(ν;dx,dy)`, where `Q = ν(dx)(δ_x(dy) - ν(dy))`. -/
noncomputable def covariance (ν : State) (f g : ℝ → ℝ) : ℝ :=
  pairing (fun x => f x * g x) ν - pairing f ν * pairing g ν

/-- Group fitness `V(x)=x`. -/
def groupFitness (x : ℝ) : ℝ := x

/-- For a path `p` of probability measures on `[0, 1]`, an initial measure `ν₀` and a test function
`f`, the real process
`M_t(f) = ⟨f, p_t⟩ - ⟨f, ν₀⟩ - ∫_0^t ⟨A f, p_z⟩ dz - w θ ρ ∫_0^t (⟨f V, p_z⟩ - ⟨f, p_z⟩⟨V, p_z⟩) dz`,
where `⟨g, ν⟩ = ∫ g dν`, `A` is the mutation operator and `V(x) = x`. -/
noncomputable def compensated (w θ sigma ρ : ℝ) (ν₀ : State) (f : ℝ → ℝ)
    (t : ℝ≥0) (p : CPath) : ℝ :=
  pairing f (p t) - pairing f ν₀ -
    (∫ z in (0 : ℝ)..(t : ℝ), pairing (mutation sigma f) (p (Real.toNNReal z))) -
    w * θ * ρ *
      ∫ z in (0 : ℝ)..(t : ℝ), covariance (p (Real.toNNReal z)) f groupFitness

/-- For a path `p` of probability measures on `[0, 1]` and a test function `f`, the real process
`2 w θ ∫_0^t (⟨f², p_z⟩ - ⟨f, p_z⟩²) dz`, where `⟨g, ν⟩ = ∫ g dν` (the bracket the Fleming–Viot
martingale problem prescribes, resampling rate `2wθ`). -/
noncomputable def bracket (w θ : ℝ) (f : ℝ → ℝ) (t : ℝ≥0) (p : CPath) : ℝ :=
  2 * w * θ * ∫ z in (0 : ℝ)..(t : ℝ), covariance (p (Real.toNNReal z)) f f

/-- A law `μ` on continuous paths `p : [0, ∞) → P([0, 1])` solves the continuous Fleming–Viot
martingale problem with parameters `w, θ, σ, ρ` and initial measure `ν₀` when `p_0 = ν₀` for
`μ`-almost every `p` and, for some filtration to which the coordinate process is adapted, for every
`f` that is `C²` on `[0, 1]`: the compensated process `N = M(f)` has continuous paths, is square
integrable and is a martingale, and `N² - B` is a martingale, where `B` is the bracket (adapted,
continuous, nondecreasing, `B_0 = 0`). Solutions are laws, so uniqueness means uniqueness in law. -/
def IsFlemingViotLaw (w θ sigma ρ : ℝ) (ν₀ : State) (μ : ProbabilityMeasure CPath) : Prop :=
  (∀ᵐ p ∂(μ : Measure CPath), p 0 = ν₀) ∧
  ∃ ℱ : Filtration ℝ≥0 (borel CPath),
    StronglyAdapted ℱ (fun t p => p t) ∧
    ∀ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Set.Icc 0 1) →
      Martingale (compensated w θ sigma ρ ν₀ f) ℱ (μ : Measure CPath) ∧
      (∀ t, Integrable (fun p => compensated w θ sigma ρ ν₀ f t p ^ 2)
        (μ : Measure CPath)) ∧
      Martingale (fun t p => compensated w θ sigma ρ ν₀ f t p ^ 2 - bracket w θ f t p)
        ℱ (μ : Measure CPath) ∧
      StronglyAdapted ℱ (bracket w θ f) ∧
      (∀ p, Continuous (fun t => compensated w θ sigma ρ ν₀ f t p) ∧
        Continuous (fun t => bracket w θ f t p) ∧
        Monotone (fun t => bracket w θ f t p) ∧ bracket w θ f 0 p = 0)

/-- **Luo–Mattingly, weak-selection scaling limit (Theorem 4, Lemmas 12–13).**
For positive group and individual counts tending to infinity with `n/m → θ > 0`,
fixed `w > 0` (hence `w = O(1)`), nonnegative selection parameters, `s = sigma/n`,
`r = ρ/m`, and i.i.d. initial group fractions whose common laws converge weakly to `ν₀`,
the empirical process observed at time `n*t` converges weakly in J1 on every `[0,T]`
to the unique continuous Fleming–Viot law. That the limit law is carried by continuous paths is not
stated in the source. Its mutation operator is `x(1-x)(f''-sigma*f')`, its group fitness is `V(x)=x`
with strength `w*θ*ρ`, and its resampling rate is `2*w*θ`. The two `Q` integrals are written exactly
as covariances.

Finite dynamics are characterized by the full jump-generator martingale problem;
measurability, adaptation, and càdlàg paths are explicit standard process hypotheses.
`E` bundles the rescaled empirical paths and does not assume any limiting law.
Tests use `C²` on the closed interval; the generator's vanishing endpoint coefficient
makes the choice of extension outside the interval immaterial.

Source: Shishi Luo and Jonathan C. Mattingly, "Scaling limits of a model for selection
at two scales", arXiv:1507.00397 (2015), Theorem 4 and Lemmas 12–13,
https://doi.org/10.48550/arXiv.1507.00397. Published in Nonlinearity 30(4) (2017),
1682–1707, https://doi.org/10.1088/1361-6544/aa5499; locators refer to the preprint. -/
public theorem_wanted empiricalMeasure_flemingViot_limit
    (w θ sigma ρ : ℝ) (hw : 0 < w) (hθ : 0 < θ) (hσ : 0 ≤ sigma) (hρ : 0 ≤ ρ)
    (m n : ℕ → ℕ+)
    (hm : Tendsto (fun k => (m k : ℕ)) atTop atTop)
    (hn : Tendsto (fun k => (n k : ℕ)) atTop atTop)
    (hratio : Tendsto (fun k => (n k : ℝ) / (m k : ℝ)) atTop (𝓝 θ))
    (νinit : ℕ → State) (ν₀ : State) (hinit : Tendsto νinit atTop (𝓝 ν₀))
    (Ω : ℕ → Type*) [∀ k, MeasurableSpace (Ω k)]
    (P : (k : ℕ) → ProbabilityMeasure (Ω k))
    (ℱ : (k : ℕ) → Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω k)))
    (X : (k : ℕ) → ℝ≥0 → Ω k → Configuration (m k) (n k))
    (hadapted : ∀ k, StronglyAdapted (ℱ k) (X k))
    (hcadlag : ∀ k ω, IsCadlag (fun t => X k t ω))
    (hiid : ∀ k, iIndepFun (fun i ω => position (n k) (X k 0 ω i)) (P k : Measure (Ω k)))
    (hlaw : ∀ k i, HasLaw (fun ω => position (n k) (X k 0 ω i))
      (νinit k).toMeasure (P k : Measure (Ω k)))
    (hdynamics : ∀ k (F : Configuration (m k) (n k) → ℝ),
      Martingale (fun t ω => F (X k t ω) - F (X k 0 ω) -
        ∫ z in (0 : ℝ)..(t : ℝ),
          particleGenerator (m k) (n k) w (sigma / (n k : ℝ)) (ρ / (m k : ℝ)) F
            (X k (Real.toNNReal z) ω)) (ℱ k) (P k : Measure (Ω k)))
    (E : (k : ℕ) → (T : ℝ≥0) → Ω k → DPath T)
    (hE : ∀ k T ω (t : Set.Icc (0 : ℝ≥0) T),
      (E k T ω).val t =
        empirical (m k) (n k) (X k ((n k : ℝ≥0) * (t : ℝ≥0)) ω))
    (hEmeas : ∀ k T, AEMeasurable (E k T) (P k : Measure (Ω k))) :
    (∀ f x, mutation sigma f x =
      x * (1 - x) * (deriv (deriv f) x - sigma * deriv f x)) ∧
    ∃ μ : ProbabilityMeasure CPath,
      IsFlemingViotLaw w θ sigma ρ ν₀ μ ∧
      (∀ μ' : ProbabilityMeasure CPath, IsFlemingViotLaw w θ sigma ρ ν₀ μ' → μ' = μ) ∧
      ∀ T : ℝ≥0, AEMeasurable (restrictPath T) (μ : Measure CPath) ∧
        Tendsto (fun k => (P k).map (E k T)) atTop (𝓝 (μ.map (restrictPath T)))

end WantedExt.Biology.TwoScaleSelectionFlemingViotWanted
