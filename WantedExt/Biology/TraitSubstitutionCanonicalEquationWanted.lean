/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.OneStepCanonicalEquationWanted

/-!
# Wanted: the trait substitution sequence and the canonical equation of adaptive dynamics

An asexual logistic population with traits in a compact interval `[lo, hi]` gives birth at rate
`b(x)`, dies at rate `d(x) + ∑_j α(x, x_j) / K`, and produces a mutant `x + h`, with `h` drawn
from a density `m(x, ·)`, with probability `u_K μ(x)` per birth (`logisticGenerator`,
`IsIndividualBasedModel`). In the joint limit of large populations and rare mutations, on the
mutation time scale `t / (K u_K)`, the population is monomorphic at its equilibrium density and
its trait follows the trait substitution sequence (`tssGenerator`,
`IsTraitSubstitutionSequence`). With small mutation steps, on the time scale `t / ε²`, the trait
substitution sequence follows the canonical equation of adaptive dynamics (`canonicalDrift`).
The statement is `trait_substitution_and_canonical_equation`.

## References

* N. Champagnat, *A microscopic interpretation for adaptive dynamics trait substitution sequence
  models*, Stochastic Processes and their Applications 116 (2006), 1127–1160, Assumptions (A)
  and (B), generators (5) and (8), and Theorem 1, https://doi.org/10.1016/j.spa.2006.01.004
  (preprint arXiv:math/0512063v1).
* N. Champagnat, R. Ferrière and S. Méléard, *Unifying evolutionary dynamics: From individual
  stochastic processes to macroscopic models*, Theoretical Population Biology 69 (2006),
  297–321, Sections 5.1–5.2, https://doi.org/10.1016/j.tpb.2005.10.004.
* U. Dieckmann and R. Law, *The dynamical theory of coevolution: a derivation from stochastic
  ecological processes*, Journal of Mathematical Biology 34 (1996), 579–612,
  https://doi.org/10.1007/BF02409751.
-/

@[expose] public section

namespace WantedExt.Biology.TraitSubstitutionCanonicalEquationWanted

open MeasureTheory Filter
open scoped Topology NNReal ENNReal BoundedContinuousFunction ContDiff
open WantedExt.Biology.OneStepCanonicalEquationWanted
  (equilibrium invasionFitness monomorphic empirical removeIndividual)
open WantedExt.Biology.Ecology.SingularStrategyClassificationWanted (fitnessGradient)

/-- **Generator of the logistic birth–death–mutation process.** For the rescaled population
measure `ν` (mass `1/K` per individual), `L F(ν) = K ∫ [(1 - u μ(x)) b(x) (F(ν + K⁻¹δ_x) - F(ν))
+ u μ(x) b(x) ∫ (F(ν + K⁻¹δ_{x+h}) - F(ν)) m(x, h) dh + (d(x) + ∫ α(x, y) ν(dy))
(F(ν - K⁻¹δ_x) - F(ν))] ν(dx)`: clone births, mutant births with mutation density `m(x, ·)`,
and deaths. Here `μm` is the trait-dependent mutation factor `μ`, and `ν - K⁻¹δ_x` is
`removeIndividual K ν x`.

Source: N. Champagnat, Stochastic Processes and their Applications 116 (2006), 1127–1160,
generator (5). -/
noncomputable def logisticGenerator (K : ℕ) (u : ℝ) (b d μm : ℝ → ℝ) (α m : ℝ → ℝ → ℝ)
    (F : FiniteMeasure ℝ →ᵇ ℝ) (ν : FiniteMeasure ℝ) : ℝ :=
  (K : ℝ) * ∫ x,
    (1 - u * μm x) * b x * (F (ν + monomorphic (K : ℝ)⁻¹ x) - F ν) +
    u * μm x * b x * (∫ h, (F (ν + monomorphic (K : ℝ)⁻¹ (x + h)) - F ν) * m x h) +
    (d x + ∫ y, α x y ∂ν.toMeasure) * (F (removeIndividual K ν x) - F ν)
    ∂ν.toMeasure

/-- **The logistic birth–death–mutation process.** `ν` solves the localized martingale problem
of `logisticGenerator K u b d μm α m`: it is adapted to `ℱ`; almost surely its paths are càdlàg
and at every time equal to `empirical K xs` for a list `xs` of traits in `[lo, hi]`; for every
bounded continuous `F` on finite measures, almost surely `s ↦ L F(ν_s)` is integrable on every
`[0, t]`; and there are stopping times `τ n` tending to infinity almost surely such that
`F(ν_{t ∧ τ n}) - F(ν_0) - ∫_0^{t ∧ τ n} L F(ν_s) ds` is a martingale for every such `F` and `n`.

Source: N. Champagnat, Stochastic Processes and their Applications 116 (2006), 1127–1160,
Section 2 (the process with generator (5), whose law is determined by its initial law). -/
def IsIndividualBasedModel (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (ν : ℝ≥0 → Ω → FiniteMeasure ℝ) (K : ℕ)
    (u lo hi : ℝ) (b d μm : ℝ → ℝ) (α m : ℝ → ℝ → ℝ) : Prop :=
  Adapted ℱ ν ∧
  (∀ᵐ w ∂P, IsCadlag (fun t => ν t w) ∧
    ∀ t, ∃ xs : List ℝ, (∀ x ∈ xs, x ∈ Set.Icc lo hi) ∧ ν t w = empirical K xs) ∧
  (∀ (F : FiniteMeasure ℝ →ᵇ ℝ), ∀ᵐ w ∂P, ∀ t : ℝ≥0,
    IntervalIntegrable (fun s : ℝ => logisticGenerator K u b d μm α m F
      (ν ⟨max s 0, le_max_right s 0⟩ w)) volume 0 t) ∧
  ∃ τ : ℕ → Ω → ℝ≥0,
    (∀ n, IsStoppingTime ℱ (fun w => (τ n w : WithTop ℝ≥0))) ∧
    (∀ᵐ w ∂P, Tendsto (fun n => τ n w) atTop atTop) ∧
    ∀ (F : FiniteMeasure ℝ →ᵇ ℝ) (n : ℕ),
      Martingale (fun t w =>
        F (ν (min t (τ n w)) w) - F (ν 0 w) -
          ∫ s in (0 : ℝ)..(min t (τ n w) : ℝ),
            logisticGenerator K u b d μm α m F (ν ⟨max s 0, le_max_right s 0⟩ w)) ℱ P

/-- **Generator of the trait substitution sequence.**
`A φ(x) = ∫ (φ(x + h) - φ(x)) μ(x) b(x) n̄(x) [f(x + h; x)]₊ / b(x + h) m(x, h) dh`, with
`n̄ = equilibrium b d α` the monomorphic equilibrium density and `f = invasionFitness b d α` the
invasion fitness: a mutant `x + h` is born at rate `μ(x) b(x) n̄(x) m(x, h)` on the mutation time
scale and survives with probability `[f(x + h; x)]₊ / b(x + h)`.

Source: N. Champagnat, Stochastic Processes and their Applications 116 (2006), 1127–1160,
generator (8) and notations (1)–(3). -/
noncomputable def tssGenerator (b d μm : ℝ → ℝ) (α m : ℝ → ℝ → ℝ) (φ : ℝ →ᵇ ℝ) (x : ℝ) : ℝ :=
  ∫ h, (φ (x + h) - φ x) * (μm x * b x * equilibrium b d α x) *
    (max (invasionFitness b d α (x + h) x) 0 / b (x + h)) * m x h

/-- **The trait substitution sequence.** `Z` is a Markov jump process on `[lo, hi]` started at
`x₀` with generator `tssGenerator b d μm α m`: it is adapted to `ℱ`; almost surely `Z 0 = x₀` and
its paths are càdlàg with values in `[lo, hi]`; and for every bounded continuous `φ`,
`φ(Z_t) - φ(Z_0) - ∫_0^t A φ(Z_s) ds` is a martingale.

Source: N. Champagnat, Stochastic Processes and their Applications 116 (2006), 1127–1160,
Section 2 (the TSS process generated by (8), unique in law since its jump rates are bounded). -/
def IsTraitSubstitutionSequence (Ω : Type*) [MeasurableSpace Ω] (Q : Measure Ω)
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (Z : ℝ≥0 → Ω → ℝ) (lo hi x₀ : ℝ)
    (b d μm : ℝ → ℝ) (α m : ℝ → ℝ → ℝ) : Prop :=
  Adapted ℱ Z ∧
  (∀ᵐ w ∂Q, Z 0 w = x₀ ∧ IsCadlag (fun t => Z t w) ∧ ∀ t, Z t w ∈ Set.Icc lo hi) ∧
  ∀ φ : ℝ →ᵇ ℝ,
    Martingale (fun t w =>
      φ (Z t w) - φ (Z 0 w) -
        ∫ s in (0 : ℝ)..(t : ℝ), tssGenerator b d μm α m φ (Z ⟨max s 0, le_max_right s 0⟩ w))
      ℱ Q

/-- **Drift of the canonical equation.**
`μ(x) n̄(x) ∫ h [h ∂₁f(x; x)]₊ m(x, h) dh`, where `n̄ = equilibrium b d α` and `∂₁f(x; x)` is the
derivative of the invasion fitness `invasionFitness b d α y x` in the mutant trait `y` at `y = x`
(`fitnessGradient` with the resident first).

Source: N. Champagnat, R. Ferrière and S. Méléard, Theoretical Population Biology 69 (2006),
297–321, Section 5.2, Eq. (5.7) with the fitness of (5.5), using `f(x; x) = 0`. -/
noncomputable def canonicalDrift (b d μm : ℝ → ℝ) (α m : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  μm x * equilibrium b d α x *
    ∫ h, h * max (h * fitnessGradient
      (fun resident mutant => invasionFitness b d α mutant resident) x) 0 * m x h

/-- **Rescaled mutation density.** `m_ε(x, h) = ε⁻¹ m(x, h / ε)`, the mutation density with
steps scaled by `ε`.

Source: N. Champagnat, R. Ferrière and S. Méléard, Theoretical Population Biology 69 (2006),
297–321, Section 5.2. -/
noncomputable def rescaledKernel (m : ℝ → ℝ → ℝ) (ε : ℝ) (x h : ℝ) : ℝ := ε⁻¹ * m x (h / ε)

/-- **The trait substitution sequence and the canonical equation of adaptive dynamics.** Let the
trait space be `X = [lo, hi]` with `lo < hi`, and let `b, d : ℝ → ℝ`, `α : ℝ → ℝ → ℝ` be smooth,
nonnegative and bounded on `X` (`b ≤ b̄`, `d ≤ d̄`, `α ≤ ᾱ`) with `α ≥ α₀ > 0` on `X × X`, let
`μ = μm` take values in `(0, 1]` on `X` with `b - d > 0` on `X`, and let `m(x, ·)`, for `x ∈ X`,
be a probability density supported in `X - x` with `m(x, h) ≤ m̄(h)` for an integrable `m̄` (and
`m` jointly measurable). Write `n̄(x) = (b(x) - d(x)) / α(x, x)` and
`f(y; x) = b(y) - d(y) - α(y, x) n̄(x)`, and assume that invasion implies fixation: for every
`x ∈ X`, almost every `y ∈ X` has `f(y; x) < 0`, or `f(y; x) > 0` and `f(x; y) < 0`.

* (trait substitution sequence) For `x₀ ∈ X` there is a trait substitution sequence started at
  `x₀` (`IsTraitSubstitutionSequence`). Let `u_K ∈ [0, 1]` with `e^{-CK} = o(u_K)` for every
  `C > 0` and `u_K = o(1 / (K log K))`, let `γ_K` be `ℕ`-valued random variables such that
  `γ_K / K` converges in law to a constant `γ > 0` and is bounded in `L¹`, and let `ν^K` be the
  logistic birth–death–mutation process (`IsIndividualBasedModel`) started from
  `(γ_K / K) δ_{x₀}`. Then for every trait substitution sequence `Z` started at `x₀`, every
  `n`, all times `0 < t₁ < ⋯ < t_n`, all measurable `Γ₁, …, Γ_n ⊆ X` and every `ε > 0`, the
  probability that, for each `i`, `ν^K` at time `t_i / (K u_K)` equals `c δ_x` for some `x ∈ Γ_i`
  and some `c > 0` with `|c - n̄(x)| < ε` converges, as `K → ∞`, to the probability that
  `Z_{t_i} ∈ Γ_i` for each `i`.
* (canonical equation) Assume further that `μ` is Lipschitz on `X` and `m(x, h)` is Lipschitz in
  `x ∈ X` uniformly in `h`. Then the canonical equation `x' = canonicalDrift(x)`, that is,
  `x' = μ(x) n̄(x) ∫ h [h ∂₁f(x; x)]₊ m(x, h) dh`, has a solution `x` on `[0, ∞)` with
  `x(0) = x₀` that stays in `X`, and it is the only such solution staying in `X`. Let `Z^ε`,
  for `ε ∈ (0, 1]`, be trait substitution sequences started at `x₀` for the rescaled densities
  `m_ε(x, h) = ε⁻¹ m(x, h / ε)`; then for every
  `T > 0` and `η > 0`, the probability that `|Z^ε_{t / ε²} - x(t)| > η` for some `t ≤ T` tends to
  `0` as `ε → 0`.
* (symmetric kernels) At every trait `x ∈ X` where `m(x, ·)` is symmetric,
  `canonicalDrift(x) = ½ μ(x) σ²(x) n̄(x) ∂₁f(x; x)` with `σ²(x) = ∫ h² m(x, h) dh`, and `x` is
  a rest point of the canonical equation exactly when the fitness gradient `∂₁f(x; x)` vanishes,
  that is, at the evolutionarily singular strategies. Since `m(x, ·)` is supported in `X - x`,
  it can be symmetric only at interior traits.

The source's Theorem 1 asks only that `b`, `d`, `α` be measurable and bounded; smoothness is the
page's assumption. Champagnat, Ferrière and Méléard state the convergence to the canonical
equation under unspecified regularity assumptions on the fitness and the mutation law and do not
prove it; the Lipschitz assumptions, the invariance of `X` and uniqueness among solutions in `X`
are this statement's. Convergence in law of the rescaled trait substitution sequences on `[0, T]`
to the continuous deterministic solution, as in the source's Section 5.2, is stated here as
uniform convergence in probability on `[0, T]`. Event probabilities use the outer-measure
convention.

Source: N. Champagnat, *A microscopic interpretation for adaptive dynamics trait substitution
sequence models*, Stochastic Processes and their Applications 116 (2006), 1127–1160,
Assumptions (A) and (B) and Theorem 1; N. Champagnat, R. Ferrière and S. Méléard, *Unifying
evolutionary dynamics: From individual stochastic processes to macroscopic models*, Theoretical
Population Biology 69 (2006), 297–321, Sections 5.1–5.2; U. Dieckmann and R. Law, Journal of
Mathematical Biology 34 (1996), 579–612. -/
theorem_wanted trait_substitution_and_canonical_equation
    (lo hi : ℝ) (hinterval : lo < hi)
    (b d μm : ℝ → ℝ) (α m : ℝ → ℝ → ℝ)
    (hsmooth : ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ d ∧ ContDiff ℝ ∞ (fun p : ℝ × ℝ => α p.1 p.2))
    (hbounded : ∃ B D A : ℝ, ∀ x ∈ Set.Icc lo hi,
      0 ≤ b x ∧ b x ≤ B ∧ 0 ≤ d x ∧ d x ≤ D ∧
      ∀ y ∈ Set.Icc lo hi, 0 ≤ α x y ∧ α x y ≤ A)
    (hcompetition : ∃ α₀ > 0, ∀ x ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc lo hi, α₀ ≤ α x y)
    (hgrowth : ∀ x ∈ Set.Icc lo hi, d x < b x)
    (hmutationFactor : ∀ x ∈ Set.Icc lo hi, μm x ∈ Set.Ioc 0 1)
    (hkernelMeasurable : Measurable (fun p : ℝ × ℝ => m p.1 p.2))
    (hkernel : ∀ x ∈ Set.Icc lo hi,
      (∀ h, 0 ≤ m x h) ∧ (∫ h, m x h) = 1 ∧ ∀ h, m x h ≠ 0 → x + h ∈ Set.Icc lo hi)
    (hdominated : ∃ mbar : ℝ → ℝ, Integrable mbar ∧
      ∀ x ∈ Set.Icc lo hi, ∀ h, m x h ≤ mbar h)
    (hfixation : ∀ x ∈ Set.Icc lo hi, ∀ᵐ y ∂(volume.restrict (Set.Icc lo hi)),
      invasionFitness b d α y x < 0 ∨
        (0 < invasionFitness b d α y x ∧ invasionFitness b d α x y < 0))
    (x₀ : ℝ) (hx₀ : x₀ ∈ Set.Icc lo hi) :
    (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (ℱ' : Filtration ℝ≥0 ‹_›)
      (Z : ℝ≥0 → Ω' → ℝ), IsProbabilityMeasure Q ∧
        IsTraitSubstitutionSequence Ω' Q ℱ' Z lo hi x₀ b d μm α m) ∧
    (∀ (u : ℕ → ℝ) (_ : ∀ K, u K ∈ Set.Icc 0 1)
      (_ : ∀ C > 0, Asymptotics.IsLittleO atTop (fun K : ℕ => Real.exp (-(C * K))) u)
      (_ : Asymptotics.IsLittleO atTop u (fun K : ℕ => 1 / ((K : ℝ) * Real.log K)))
      (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (γK : ℕ → Ω → ℕ) (_ : ∀ K, Measurable (γK K)) (γ : ℝ) (_ : 0 < γ)
      (_ : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun K : ℕ => ∫ w, F ((γK K w : ℝ) / K) ∂P) atTop (𝓝 (F γ)))
      (_ : ∃ C : ℝ, ∀ K : ℕ, 1 ≤ K →
        ∫⁻ w, ENNReal.ofReal ((γK K w : ℝ) / K) ∂P ≤ ENNReal.ofReal C)
      (ν : ℕ → ℝ≥0 → Ω → FiniteMeasure ℝ) (ℱ : ℕ → Filtration ℝ≥0 ‹MeasurableSpace Ω›)
      (_ : ∀ K : ℕ, 1 ≤ K → IsIndividualBasedModel Ω P (ℱ K) (ν K) K (u K) lo hi b d μm α m)
      (_ : ∀ K : ℕ, 1 ≤ K → ∀ᵐ w ∂P, ν K 0 w = monomorphic ((γK K w : ℝ) / K) x₀)
      (Ω' : Type*) [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
      (ℱ' : Filtration ℝ≥0 ‹MeasurableSpace Ω'›) (Z : ℝ≥0 → Ω' → ℝ)
      (_ : IsTraitSubstitutionSequence Ω' Q ℱ' Z lo hi x₀ b d μm α m)
      (n : ℕ) (t : Fin n → ℝ≥0) (_ : StrictMono t) (_ : ∀ i, 0 < t i)
      (Γ : Fin n → Set ℝ) (_ : ∀ i, MeasurableSet (Γ i)) (_ : ∀ i, Γ i ⊆ Set.Icc lo hi)
      (ε : ℝ) (_ : 0 < ε),
      Tendsto (fun K : ℕ => P {w | ∀ i, ∃ x ∈ Γ i, ∃ c : ℝ, 0 < c ∧
          ν K (t i / Real.toNNReal ((K : ℝ) * u K)) w = monomorphic c x ∧
          |c - equilibrium b d α x| < ε})
        atTop (𝓝 (Q {w | ∀ i, Z (t i) w ∈ Γ i}))) ∧
    ((∃ L : ℝ≥0, LipschitzOnWith L μm (Set.Icc lo hi)) →
      (∃ L : ℝ≥0, ∀ h, LipschitzOnWith L (fun x => m x h) (Set.Icc lo hi)) →
      ∃ x : ℝ≥0 → ℝ, x 0 = x₀ ∧ Continuous x ∧ (∀ t, x t ∈ Set.Icc lo hi) ∧
        (∀ t : ℝ≥0, HasDerivWithinAt (fun s : ℝ => x ⟨max s 0, le_max_right s 0⟩)
          (canonicalDrift b d μm α m (x t)) (Set.Ici 0) t) ∧
        (∀ y : ℝ≥0 → ℝ, y 0 = x₀ → Continuous y → (∀ t, y t ∈ Set.Icc lo hi) →
          (∀ t : ℝ≥0, HasDerivWithinAt (fun s : ℝ => y ⟨max s 0, le_max_right s 0⟩)
            (canonicalDrift b d μm α m (y t)) (Set.Ici 0) t) → y = x) ∧
        ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Q : ℝ → Measure Ω')
          (ℱ' : ℝ → Filtration ℝ≥0 ‹MeasurableSpace Ω'›) (Z : ℝ → ℝ≥0 → Ω' → ℝ),
          (∀ ε ∈ Set.Ioc (0 : ℝ) 1, IsProbabilityMeasure (Q ε) ∧
            IsTraitSubstitutionSequence Ω' (Q ε) (ℱ' ε) (Z ε) lo hi x₀ b d μm α
              (rescaledKernel m ε)) →
          ∀ T : ℝ≥0, 0 < T → ∀ η : ℝ, 0 < η →
            Tendsto (fun ε : ℝ => Q ε {w | ∃ s : ℝ≥0, s ≤ T ∧
                η < |Z ε (s / Real.toNNReal (ε ^ 2)) w - x s|})
              (𝓝[>] 0) (𝓝 0)) ∧
    (∀ x ∈ Set.Icc lo hi, (∀ h, m x (-h) = m x h) →
        canonicalDrift b d μm α m x = 1 / 2 * μm x * (∫ h, h ^ 2 * m x h) *
          equilibrium b d α x *
            fitnessGradient (fun resident mutant => invasionFitness b d α mutant resident) x ∧
        (canonicalDrift b d μm α m x = 0 ↔
          fitnessGradient (fun resident mutant => invasionFitness b d α mutant resident) x = 0))

end WantedExt.Biology.TraitSubstitutionCanonicalEquationWanted
