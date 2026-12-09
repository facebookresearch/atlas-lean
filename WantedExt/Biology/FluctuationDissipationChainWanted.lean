/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Fluctuation–dissipation (linear response) for chains with unbounded memory

A network of `N` neurons in discrete time produces spike patterns `ω(n) ∈ {0,1}^N`;
a spike train is `ω = (ω(n))_{n ∈ ℤ}` (`SpikeTrain`). Its statistics are given by a
chain with unbounded memory: transition probabilities `P(ω(n) | past)` written through
a normalized potential `φ(n, ω) = log P(ω(n) | past)`. Under continuity of `φ` in the
past and uniqueness conditions, the chain has a Gibbs distribution consistent with it
(`IsConsistent`); in the spontaneous regime this is `μ⁽ˢᵖ⁾` with potential `φ⁽ˢᵖ⁾`
(`SpikeChain.μsp`, `SpikeChain.φsp`). The spontaneous regime is stationary:
time-homogeneous transitions (`φsp_timeHomog`) and shift-invariant `μ⁽ˢᵖ⁾`
(`μsp_stationary`). A weak stimulus after time `n₀` changes the potential to first
order by `δφ` with `δφ(r, ·) = 0` for `r ≤ n₀`, where `δφ` is the tangent of a
normalized family: it satisfies the linearized normalization
`∑_a exp(φsp)·δφ = 0` (`δφ_firstOrder_normalized`), which is what the source's
first-order expansion uses, so the `ε`-derivative of `phiFam` at `0` is `δφ`.

Cessac–Ampuero–Cofré linear response (Eq. (16), Section 3): for an observable
`f(t, ·)` with finite range `Rf = Df + 1` (`HasFiniteRange`) and `n - n₀ > Rf`
(`n = ⌊t⌋`), to first order in `δφ` the mean shift is the sum of spontaneous
correlations `∑_{r=n₀+1}^{⌊t⌋} 𝒞⁽ˢᵖ⁾[f, δφ(r, ·)]`. "To first order" is stated as
the derivative at `ε = 0` of the mean along the normalized interpolated family `φ_ε`
(`phiFam`) with Gibbs measures `μ_ε` (`SpikeChain.μ`). The spontaneous correlation
is Mathlib's `ProbabilityTheory.covariance`, which equals `E[fg] - E[f]·E[g]` under
the `MemLp` hypotheses (`covariance_eq_sub`). The series has a limit as the onset
recedes (`m → -∞`) for square-integrable extensions of the chain's perturbation to
earlier onsets, under exponential correlation decay.

Theorem 1 of the source is cited only for existence of a consistent measure for
continuous transition probabilities on a compact space.

The hypotheses `0 < N`, measurability and (`MemLp`/integrability) are standard
conditions supplied for the Lean statement.

Sources: B. Cessac, I. Ampuero, R. Cofré, "Linear response of general observables in
spiking neuronal network models", Entropy 23(2) (2021) 155, Section 2 (chains with
unbounded memory, normalized potentials, Theorem 1 on existence of a consistent
measure), Section 3.1 (first-order expansion) and Section 3.2 (Eq. (16)), Section 4
(integrate-and-fire example), `https://doi.org/10.3390/e23020155`.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Defs

@[expose] public section

namespace WantedExt.Biology.FluctuationDissipationChainWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

/-- Spike patterns of `N` neurons: `ω(n) ∈ {0,1}^N`. -/
abbrev SpikePattern (N : ℕ) := Fin N → Bool

/-- Spike trains: `ω = (ω(n))_{n ∈ ℤ}`. -/
abbrev SpikeTrain (N : ℕ) := ℤ → SpikePattern N

/-- Time shift of a spike train by `s`: `(shift_s ω)(n) = ω(n + s)`. -/
def timeShift (N : ℕ) (s : ℤ) (ω : SpikeTrain N) : SpikeTrain N :=
  fun n => ω (n + s)

/-- A finite-range observable: `f` depends only on the window `ω_{n-Df}^n`
(`Rf = Df + 1` time steps). -/
def HasFiniteRange (N : ℕ) (f : SpikeTrain N → ℝ) (n : ℤ) (Df : ℕ) : Prop :=
  ∃ f₀ : (Fin (Df + 1) → SpikePattern N) → ℝ,
    ∀ ω : SpikeTrain N, f ω = f₀ (fun i : Fin (Df + 1) => ω (n - (Df : ℤ) + (i.val : ℤ)))

/-- One-sided Gibbs consistency for a normalized potential `φ`: for every time `n`,
pattern `a`, and measurable test function `h` depending only on coordinates `ω k`
with `k < n`, if both weighted integrands
`(if ω n = a then 1 else 0) * h ω` and
`Real.exp (φ n (Function.update ω n a)) * h ω` are integrable with respect to `μ`,
their integrals with respect to `μ` are equal. When the exponential at the updated
train depends only on the past, this identity characterizes a version of the
conditional probability of `ω(n) = a` given the past. -/
def IsConsistent (N : ℕ) (μ : Measure (SpikeTrain N))
    (φ : ℤ → SpikeTrain N → ℝ) : Prop :=
  ∀ (n : ℤ) (a : SpikePattern N) (h : SpikeTrain N → ℝ),
    Measurable h →
    (∀ ω ω' : SpikeTrain N, (∀ k : ℤ, k < n → ω k = ω' k) → h ω = h ω') →
    Integrable (fun ω => (if ω n = a then (1 : ℝ) else 0) * h ω) μ →
    Integrable (fun ω => Real.exp (φ n (Function.update ω n a)) * h ω) μ →
    ∫ ω, (if ω n = a then (1 : ℝ) else 0) * h ω ∂μ
      = ∫ ω, Real.exp (φ n (Function.update ω n a)) * h ω ∂μ

/-- Log-partition (normalization) constant of `φsp + ε δφ` at time `n` given the past:
`log ∑_a exp (φsp + ε δφ)`. It does not depend on `ω(n)`, and it depends only on
the past before `n` when `φsp n` and `δφ n` depend only on `ω` up to time `n`. -/
noncomputable def normConst (N : ℕ) (φsp δφ : ℤ → SpikeTrain N → ℝ)
    (ε : ℝ) (n : ℤ) (ω : SpikeTrain N) : ℝ :=
  Real.log (∑ a : SpikePattern N,
    Real.exp (φsp n (Function.update ω n a) + ε * δφ n (Function.update ω n a)))

/-- Normalized interpolated potential `φ_ε = φsp + ε δφ - normConst`, so each `φ_ε`
is normalized, and `φ_0 = φsp` when `φsp` is normalized. -/
noncomputable def phiFam (N : ℕ) (φsp δφ : ℤ → SpikeTrain N → ℝ)
    (ε : ℝ) (n : ℤ) (ω : SpikeTrain N) : ℝ :=
  φsp n ω + ε * δφ n ω - normConst N φsp δφ ε n ω

/-- A chain with unbounded memory, specified by onset `n0`, spontaneous potential
`φsp`, stimulus tangent `δφ`, spontaneous Gibbs measure `μsp`, and interpolated
Gibbs measures `μ ε`, with the following conditions.

`μsp_prob` and `μ_prob` require `μsp` and every `μ ε` to be probability measures;
`μ_zero` requires `μ 0 = μsp`. The stimulus vanishes at every time `r ≤ n0`
(`δφ_past`). The potentials are causal: `φsp n` depends only on coordinates `ω k`
with `k ≤ n` (`φsp_local`), and `δφ r` only on coordinates with `k ≤ r`
(`δφ_local`), allowing dependence on the entire past.

The spontaneous transition weights sum to one (`φsp_normalized`), and their
weighted stimulus tangents sum to zero (`δφ_firstOrder_normalized`). The
spontaneous potential is time-homogeneous (`φsp_timeHomog`), every time shift is
measurable (`timeShift_meas`), and `μsp` is shift-invariant (`μsp_stationary`).

Past-continuity (`φsp_cont`, `δφ_cont`) means that for each fixed time, train `ω`,
and positive tolerance, there is a window length `K` such that every train `ω'`
agreeing with `ω` throughout the terminal window `[n - K, n]` (or `[r - K, r]`)
has potential value within that tolerance. The length may depend on the fixed
time, train, and tolerance; the bound holds for all trains agreeing on that window.

`cons_sp` and `cons_fam` require consistency of `μsp` with `φsp` and of every
`μ ε` with the normalized interpolated potential `phiFam`. `unique_sp` and
`unique_fam` require uniqueness among probability measures consistent with the
respective potentials. -/
structure SpikeChain (N : ℕ) where
  n0 : ℤ
  φsp : ℤ → SpikeTrain N → ℝ
  δφ : ℤ → SpikeTrain N → ℝ
  μsp : Measure (SpikeTrain N)
  μ : ℝ → Measure (SpikeTrain N)
  μsp_prob : IsProbabilityMeasure μsp
  μ_prob : ∀ ε : ℝ, IsProbabilityMeasure (μ ε)
  μ_zero : μ 0 = μsp
  δφ_past : ∀ r : ℤ, r ≤ n0 → ∀ ω : SpikeTrain N, δφ r ω = 0
  φsp_local : ∀ (n : ℤ) (ω ω' : SpikeTrain N),
    (∀ k : ℤ, k ≤ n → ω k = ω' k) → φsp n ω = φsp n ω'
  δφ_local : ∀ (r : ℤ) (ω ω' : SpikeTrain N),
    (∀ k : ℤ, k ≤ r → ω k = ω' k) → δφ r ω = δφ r ω'
  φsp_normalized : ∀ (n : ℤ) (ω : SpikeTrain N),
    ∑ a : SpikePattern N, Real.exp (φsp n (Function.update ω n a)) = 1
  δφ_firstOrder_normalized : ∀ (n : ℤ) (ω : SpikeTrain N),
    ∑ a : SpikePattern N,
      Real.exp (φsp n (Function.update ω n a)) * δφ n (Function.update ω n a) = 0
  φsp_timeHomog : ∀ (s n : ℤ) (ω : SpikeTrain N),
    φsp (n + s) ω = φsp n (timeShift N s ω)
  timeShift_meas : ∀ s : ℤ, Measurable (timeShift N s)
  μsp_stationary : ∀ s : ℤ, Measure.map (timeShift N s) μsp = μsp
  φsp_cont : ∀ (n : ℤ) (ω : SpikeTrain N) (ε : ℝ), 0 < ε →
    ∃ K : ℕ, ∀ ω' : SpikeTrain N,
      (∀ j : ℤ, n - (K : ℤ) ≤ j → j ≤ n → ω' j = ω j) →
        |φsp n ω' - φsp n ω| < ε
  δφ_cont : ∀ (r : ℤ) (ω : SpikeTrain N) (ε : ℝ), 0 < ε →
    ∃ K : ℕ, ∀ ω' : SpikeTrain N,
      (∀ j : ℤ, r - (K : ℤ) ≤ j → j ≤ r → ω' j = ω j) →
        |δφ r ω' - δφ r ω| < ε
  cons_sp : IsConsistent N μsp φsp
  cons_fam : ∀ ε : ℝ, IsConsistent N (μ ε) (phiFam N φsp δφ ε)
  unique_sp : ∀ ν : Measure (SpikeTrain N),
    IsProbabilityMeasure ν → IsConsistent N ν φsp → ν = μsp
  unique_fam : ∀ (ε : ℝ) (ν : Measure (SpikeTrain N)),
    IsProbabilityMeasure ν → IsConsistent N ν (phiFam N φsp δφ ε) → ν = μ ε

/-- **Linear response for chains with unbounded memory** (Cessac–Ampuero–Cofré 2021,
Eq. (16), Section 3). Let `C` be a chain with unbounded memory (`SpikeChain`) on `N`
neurons with stimulus onset `n0`, stationary spontaneous Gibbs measure `μsp` and
interpolated Gibbs family `μ`, and let `n = ⌊t⌋`. Let `f` be an observable of range
`Df + 1` about `n` (`HasFiniteRange`), measurable and square-integrable, with each
`δφ(r, ·)` square-integrable and `f` integrable along the family, and
`n - n0 > Df + 1`. Then the mean `ε ↦ E_{μ ε}[f]` has derivative
`∑_{r=n0+1}^{⌊t⌋} 𝒞⁽ˢᵖ⁾[f, δφ(r, ·)]` at `ε = 0` (the first-order response), where
`𝒞⁽ˢᵖ⁾` is `ProbabilityTheory.covariance` (equal to `E[fg] - E[f]·E[g]` by
`covariance_eq_sub`); and for any extension `S` of the chain's perturbation to
earlier onsets (agreeing with `C.δφ` after `C.n0`), with `S r` square-integrable
under `C.μsp` for every `r ≤ n`, whose correlations against `f` decay exponentially
in `n - r`, the retrospective sums converge as the onset `m → -∞`.

The conditions `0 < N`, measurability and square-integrability ensure the
observable and correlations have their usual probabilistic interpretation.

Sources: B. Cessac, I. Ampuero, R. Cofré, "Linear response of general observables in
spiking neuronal network models", Entropy 23(2) (2021) 155, Section 2 (Theorem 1 on
existence of a consistent measure), Section 3.1 and Section 3.2 (Eq. (16)),
`https://doi.org/10.3390/e23020155`. -/
public theorem_wanted linear_response
    (N : ℕ) (hN : 0 < N)
    (C : SpikeChain N)
    (t : ℝ) (Df : ℕ)
    (f : SpikeTrain N → ℝ)
    (hf_range : HasFiniteRange N f ⌊t⌋ Df)
    (hf_meas : Measurable f)
    (hf_mem : MemLp f 2 C.μsp)
    (hδφ_mem : ∀ r : ℤ, MemLp (C.δφ r) 2 C.μsp)
    (hf_int : ∀ ε : ℝ, Integrable f (C.μ ε))
    (hsep : (Df : ℤ) + 1 < ⌊t⌋ - C.n0) :
    HasDerivAt (fun ε : ℝ => ∫ ω, f ω ∂(C.μ ε))
      (∑ r ∈ Finset.Icc (C.n0 + 1) ⌊t⌋, covariance f (C.δφ r) C.μsp) 0
    ∧ ∀ S : ℤ → SpikeTrain N → ℝ,
      (∀ r : ℤ, C.n0 < r → S r = C.δφ r) →
      (∀ r : ℤ, r ≤ ⌊t⌋ → MemLp (S r) 2 C.μsp) →
      (∃ B q : ℝ, 0 ≤ B ∧ 0 ≤ q ∧ q < 1 ∧
        ∀ r : ℤ, r ≤ ⌊t⌋ → |covariance f (S r) C.μsp| ≤ B * q ^ (⌊t⌋ - r).toNat) →
      ∃ L : ℝ, Tendsto
        (fun m : ℤ => ∑ r ∈ Finset.Icc (m + 1) ⌊t⌋, covariance f (S r) C.μsp)
        atBot (𝓝 L)

end WantedExt.Biology.FluctuationDissipationChainWanted
