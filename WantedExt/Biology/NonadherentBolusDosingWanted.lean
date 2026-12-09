/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace WantedExt.Biology.NonadherentBolusDosingWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

abbrev Adherence := ℤ → Bool
abbrev MemoryState (m : ℕ) := Fin (m + 1) → Bool

noncomputable def adherenceLaw (p : unitInterval) : Measure Adherence :=
  Measure.infinitePi (fun _ : ℤ => bernoulliMeasure true false p)

instance (p : unitInterval) : IsProbabilityMeasure (adherenceLaw p) := by
  unfold adherenceLaw
  infer_instance

def memoryHistory (m : ℕ) (ξ : Adherence) (n : ℤ) : MemoryState m :=
  fun j => ξ (n - (m : ℤ) + (j.val : ℤ))

def successes (m : ℕ) (x : MemoryState m) : ℕ :=
  ∑ j : Fin (m + 1), if x j then 1 else 0

noncomputable def memoryMass (p : ℝ) (m : ℕ) (x : MemoryState m) : ℝ :=
  p ^ successes m x * (1 - p) ^ (m + 1 - successes m x)

noncomputable def memoryTransition (p : ℝ) (m : ℕ)
    (x y : MemoryState m) : ℝ := by
  classical
  exact if ∀ j : Fin m, x j.succ = y j.castSucc then
    if y (Fin.last m) then p else 1 - p
  else 0

/-- Distance to the most recent success at or before `n`; `none` means there is none. -/
noncomputable def lastSuccess (ξ : Adherence) (n : ℤ) : Option ℕ := by
  classical
  exact if h : ∃ k : ℕ, ξ (n - (k : ℤ)) = true then some (Nat.find h) else none

/-- A successful dose records preceding misses; a missed dose records the negative
current run length. Without an earlier success use `0` at a success and `-1` at a miss.
This convention applies also in the deterministic worst-case supremum. -/
noncomputable def missHistory (ξ : Adherence) (n : ℤ) : ℤ :=
  if ξ n then ((lastSuccess ξ (n - 1)).getD 0 : ℤ)
  else -((lastSuccess ξ n).getD 1 : ℤ)

noncomputable def missMass (p : ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then p ^ 2 * (1 - p) ^ k.toNat
  else p * (1 - p) ^ k.natAbs

def missStep (k : ℤ) (taken : Bool) : ℤ :=
  if taken then if k < 0 then -k else 0
  else if k < 0 then k - 1 else -1

noncomputable def missTransition (p : ℝ) (x y : ℤ) : ℝ :=
  (if y = missStep x true then p else 0) +
    (if y = missStep x false then 1 - p else 0)

/-- Stationary masses, stochastic rows, stationarity, and the Markov factorization
of every consecutive finite cylinder, starting at any integer time. -/
def historyChain (S : Type*) [MeasurableSpace S] (μ : Measure Adherence)
    (X : Adherence → ℤ → S) (π : S → ℝ) (P : S → S → ℝ) : Prop :=
  (∀ n : ℤ, Measurable (fun ξ => X ξ n)) ∧
  (∀ x, 0 ≤ π x) ∧ Summable π ∧ (∑' x, π x) = 1 ∧
  (∀ x y, 0 ≤ P x y) ∧
  (∀ x, Summable (P x) ∧ (∑' y, P x y) = 1) ∧
  (∀ y, Summable (fun x => π x * P x y) ∧ (∑' x, π x * P x y) = π y) ∧
  (∀ n x, μ {ξ | X ξ n = x} = ENNReal.ofReal (π x)) ∧
  (∀ (n : ℤ) (r : ℕ) (h : ℕ → S),
    μ {ξ | ∀ j ≤ r + 1, X ξ (n + (j : ℤ)) = h j} =
      μ {ξ | ∀ j ≤ r, X ξ (n + (j : ℤ)) = h j} *
        ENNReal.ofReal (P (h r) (h (r + 1))))

inductive Protocol where
  | memory (m : ℕ) (f : MemoryState m → ℝ)
  | misses (f : ℤ → ℝ)

def admissible : Protocol → Prop
  | .memory _ f => ∀ x, 0 ≤ f x
  | .misses f => ∃ B₀ B₁ : ℝ, 0 < B₀ ∧ 0 < B₁ ∧
      ∀ k : ℤ, 0 ≤ f k ∧ f k ≤ B₀ * |(k : ℝ)| + B₁

noncomputable def dose : Protocol → Adherence → ℤ → ℝ
  | .memory m f, ξ, n => f (memoryHistory m ξ n)
  | .misses f, ξ, n => f (missHistory ξ n)

def single : Protocol := .memory 0 (fun x => if x 0 then 1 else 0)

noncomputable def boost (b : ℝ) : Protocol :=
  .memory 1 (fun x => if x 1 then if x 0 then 1 else 1 + b else 0)

def triple : Protocol :=
  .memory 2 (fun x => if x 2 then if x 1 then 1 else if x 0 then 2 else 3 else 0)

def allDose : Protocol := .misses (fun k => if 0 ≤ k then (k : ℝ) + 1 else 0)

/-- Real pullback amplitude, with `tsum`'s value zero on nonsummable sequences.
The result asserts almost-sure summability; deterministic worst cases instead use
`extendedExposure`, which retains infinite sums. -/
noncomputable def amplitude (α : ℝ) (q : Protocol) (ξ : Adherence) : ℝ :=
  ∑' n : ℕ, α ^ n * dose q ξ (-(n : ℤ))

noncomputable def perfectAmplitude (α : ℝ) : ℝ := ∑' n : ℕ, α ^ n

noncomputable def concentration (α D F V τ a t : ℝ) : ℝ :=
  α ^ (t / τ) * (D * F / V) * a

/-- Concentration just after dose `N`. The deterministic `c₀` is immediately before
the dose at time zero; the sum includes both doses zero and `N`. -/
noncomputable def postBolus (α D F V c₀ : ℝ) (q : Protocol)
    (N : ℕ) (ξ : Adherence) : ℝ :=
  c₀ * α ^ N + D * F / V *
    ∑ j ∈ Finset.range (N + 1), α ^ (N - j) * dose q ξ (j : ℤ)

noncomputable def forwardConcentration (α D F V τ c₀ : ℝ) (q : Protocol)
    (N : ℕ) (t : ℝ) (ξ : Adherence) : ℝ :=
  α ^ (t / τ) * postBolus α D F V c₀ q N ξ

noncomputable def intervalExposure (α D F V τ a : ℝ) : ℝ :=
  ∫ t in (0)..τ, concentration α D F V τ a t

noncomputable def relativeExposure (α : ℝ) (q : Protocol) (ξ : Adherence) : ℝ :=
  (1 - α) * amplitude α q ξ

noncomputable def meanExposure (μ : Measure Adherence) (α : ℝ) (q : Protocol) : ℝ :=
  ∫ ξ, relativeExposure α q ξ ∂μ

noncomputable def rmsDeviation (μ : Measure Adherence) (α : ℝ) (q : Protocol) : ℝ :=
  Real.sqrt (∫ ξ, (relativeExposure α q ξ - 1) ^ 2 ∂μ)

/-- The coefficient-of-variation interpretation is restricted to positive mean. -/
noncomputable def coefficientVariation (μ : Measure Adherence) (α : ℝ)
    (q : Protocol) : ℝ :=
  Real.sqrt (variance (relativeExposure α q) μ) / meanExposure μ α q

/-- Nonnegative series in the extended reals, retaining divergent exposures. -/
noncomputable def extendedExposure (α : ℝ) (q : Protocol) (ξ : Adherence) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal ((1 - α) * α ^ n * dose q ξ (-(n : ℤ)))

noncomputable def worstExposure (α : ℝ) (q : Protocol) : ℝ≥0∞ :=
  ⨆ ξ : Adherence, extendedExposure α q ξ

/-- All real moments below are finite. Convergence refers to moments of laws,
not convergence in `Lʳ` of the original forward-process coupling. -/
def protocolLimit (μ : Measure Adherence) [IsProbabilityMeasure μ]
    (α D F V kₑ τ c₀ : ℝ) (q : Protocol) : Prop :=
  (∀ n : ℤ, Measurable (fun ξ => dose q ξ n)) ∧
  (∀ᵐ ξ ∂μ, Summable (fun n : ℕ => α ^ n * dose q ξ (-(n : ℤ)))) ∧
  AEMeasurable (amplitude α q) μ ∧
  (∀ᵐ ξ ∂μ, 0 ≤ amplitude α q ξ) ∧
  (∀ r : ℝ, 0 < r → Integrable (fun ξ => |amplitude α q ξ| ^ r) μ) ∧
  (∀ t ∈ Set.Ico 0 τ,
    TendstoInDistribution (fun N => forwardConcentration α D F V τ c₀ q N t)
      atTop (fun ξ => concentration α D F V τ (amplitude α q ξ) t)
      (fun _ => μ) μ ∧
    ∀ r : ℝ, 0 < r →
      (∀ N, Integrable (fun ξ => |forwardConcentration α D F V τ c₀ q N t ξ| ^ r) μ) ∧
      Integrable (fun ξ => |concentration α D F V τ (amplitude α q ξ) t| ^ r) μ ∧
      Tendsto (fun N => ∫ ξ, |forwardConcentration α D F V τ c₀ q N t ξ| ^ r ∂μ)
        atTop (𝓝 (∫ ξ, |concentration α D F V τ (amplitude α q ξ) t| ^ r ∂μ))) ∧
  (∀ ξ, IntervalIntegrable (concentration α D F V τ (amplitude α q ξ)) volume 0 τ ∧
    intervalExposure α D F V τ (amplitude α q ξ) =
      D * F / (V * kₑ) * relativeExposure α q ξ) ∧
  (∀ ξ, amplitude α q ξ / perfectAmplitude α = relativeExposure α q ξ ∧
    intervalExposure α D F V τ (amplitude α q ξ) /
      intervalExposure α D F V τ (perfectAmplitude α) = relativeExposure α q ξ ∧
    ∀ t ∈ Set.Ico 0 τ,
      concentration α D F V τ (amplitude α q ξ) t /
        concentration α D F V τ (perfectAmplitude α) t = relativeExposure α q ξ) ∧
  (∀ᵐ ξ ∂μ, extendedExposure α q ξ = ENNReal.ofReal (relativeExposure α q ξ)) ∧
  Integrable (relativeExposure α q) μ ∧
  Integrable (fun ξ => (relativeExposure α q ξ - 1) ^ 2) μ ∧
  Integrable (fun ξ => (relativeExposure α q ξ) ^ 2) μ

/-- Nonadherent periodic bolus dosing and relative exposure for finite-memory and
linearly bounded consecutive-miss protocols. The product law supplies two-sided
i.i.d. Bernoulli adherence. The jump recurrence and between-dose derivative specify
the impulsive one-compartment model. `c₀ ≥ 0` is finite and deterministic, immediately
before the first bolus; observations at `Nτ + t`, `0 ≤ t < τ`, are post-bolus.
Histories without an earlier success follow `missHistory`'s explicit convention,
an almost-surely irrelevant choice that is also used in the deterministic supremum.
Worst-case exposure uses an extended nonnegative sum and supremum, so infinite
exposures are retained. `protocolLimit` states every positive absolute moment's
convergence and finiteness, not forward-coupling `Lʳ` convergence. Its ratio identities
express independence of within-interval time and of `D`, `F`, and `V`; `α` is fixed.
The definitions `meanExposure`, `rmsDeviation`, `coefficientVariation` (positive
mean), and `worstExposure` give the page's four statistics.

Sources: Elijah D. Counterman and Sean D. Lawley, "What should patients do if they
miss a dose of medication? A theoretical approach", Journal of Pharmacokinetics
and Pharmacodynamics 48 (2021), 873–892, https://doi.org/10.1007/s10928-021-09777-6;
arXiv:2102.05442, https://doi.org/10.48550/arXiv.2102.05442, Section 2.1,
Eqs. (3), (7)–(20); Section 3, Eq. (24); Section 3.5, Eqs. (32)–(33);
Appendix A.1–A.2, Eqs. (34)–(47), (59)–(62), and A.4, Eq. (69). -/
public theorem_wanted nonadherent_bolus_dosing
    (D F V kₑ τ c₀ : ℝ) (p : unitInterval)
    (hD : 0 < D) (hF : 0 < F) (hF₁ : F ≤ 1) (hV : 0 < V)
    (hkₑ : 0 < kₑ) (hτ : 0 < τ) (hc₀ : 0 ≤ c₀)
    (hp : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    let α := Real.exp (-kₑ * τ)
    let μ := adherenceLaw p
    0 < α ∧ α < 1 ∧
    HasSum (fun n : ℕ => α ^ n) (1 / (1 - α)) ∧
    perfectAmplitude α = 1 / (1 - α) ∧
    (∀ t ∈ Set.Ico 0 τ,
      concentration α D F V τ (perfectAmplitude α) t =
        α ^ (t / τ) * (D * F / V) / (1 - α) ∧
      Tendsto (fun N => forwardConcentration α D F V τ c₀ single N t (fun _ => true))
        atTop (𝓝 (concentration α D F V τ (perfectAmplitude α) t))) ∧
    IntervalIntegrable (concentration α D F V τ (perfectAmplitude α)) volume 0 τ ∧
    intervalExposure α D F V τ (perfectAmplitude α) = D * F / (V * kₑ) ∧
    iIndepFun (fun n : ℤ => fun ξ : Adherence => ξ n) μ ∧
    (∀ n : ℤ, HasLaw (fun ξ : Adherence => ξ n) (bernoulliMeasure true false p) μ) ∧
    (∀ m : ℕ, historyChain (MemoryState m) μ (memoryHistory m)
      (memoryMass (p : ℝ) m) (memoryTransition (p : ℝ) m)) ∧
    historyChain ℤ μ missHistory (missMass (p : ℝ)) (missTransition (p : ℝ)) ∧
    (∀ᵐ ξ ∂μ, ∀ n : ℤ, ∃ k : ℕ, ξ (n - (k : ℤ)) = true) ∧
    admissible single ∧ admissible triple ∧ admissible allDose ∧
    (∀ b : ℝ, 0 ≤ b → admissible (boost b)) ∧
    (∀ ξ n, dose (boost 0) ξ n = dose single ξ n) ∧
    (∀ b : ℝ, ∀ ξ n, dose (boost b) ξ n =
      if ξ n then if ξ (n - 1) then 1 else 1 + b else 0) ∧
    (∀ ξ n, dose triple ξ n =
      if ξ n then if ξ (n - 1) then 1 else if ξ (n - 2) then 2 else 3 else 0) ∧
    (∀ ξ n, dose allDose ξ n =
      if 0 ≤ missHistory ξ n then (missHistory ξ n : ℝ) + 1 else 0) ∧
    (∀ q : Protocol, ∀ ξ,
      postBolus α D F V c₀ q 0 ξ = c₀ + D * F / V * dose q ξ 0 ∧
      (∀ N, postBolus α D F V c₀ q (N + 1) ξ =
        α * postBolus α D F V c₀ q N ξ + D * F / V * dose q ξ (N + 1 : ℤ)) ∧
      ∀ N t, HasDerivAt (fun s => forwardConcentration α D F V τ c₀ q N s ξ)
        (-kₑ * forwardConcentration α D F V τ c₀ q N t ξ) t) ∧
    (∀ q : Protocol, admissible q → protocolLimit μ α D F V kₑ τ c₀ q)

end WantedExt.Biology.NonadherentBolusDosingWanted
