/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.GreensFunctionRatiosWanted
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Reverse-time proposal for the source of a network SIS epidemic -/

@[expose] public section

namespace WantedExt.Biology.ReverseTimeSISSourceWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovChainConstruction
open WantedExt.Biology.GreensFunctionRatiosWanted
open scoped ENNReal

open Classical in
/-- SIS rates, including total immigration rate `γ` at the empty configuration. -/
noncomputable def sisRate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α β γ : ℝ) (J K : Finset V) : ℝ :=
  ∑ v : V,
    ((if v ∈ J ∧ K = J.erase v then β else 0) +
    (if v ∉ J ∧ K = insert v J then
      if J = ∅ then γ / Fintype.card V else α * (J.filter (G.Adj v)).card
    else 0))

/-- Transition probabilities of the embedded jump chain. -/
noncomputable def sisJump {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α β γ : ℝ) (J K : Finset V) : ℝ :=
  sisRate G α β γ J K / ∑ L : Finset V, sisRate G α β γ J L

/-- The recorded set must be the first configuration of size `M`, before a positive-time
return to the empty configuration. -/
def observationEvent {V : Type*} [DecidableEq V] (M : ℕ) (R : Finset V) :
    Set (ℕ → Finset V) :=
  {ω | ∃ n : ℕ, hittingAfter (fun k ω => ω k) {J | J.card = M} 1 ω = n ∧
    (n : WithTop ℕ) < hittingAfter (fun k ω => ω k) {∅} 1 ω ∧ ω n = R}

/-- The posterior mass of source `v`; `X₁` is a singleton configuration. -/
noncomputable def sourcePosterior {V : Type*} [DecidableEq V]
    [MeasurableSpace (Finset V)] (ρ : Measure (ℕ → Finset V))
    (M : ℕ) (R : Finset V) (v : V) : ℝ≥0∞ :=
  cond ρ (observationEvent M R) {ω | ω 1 = {v}}

open Classical in
/-- Normalized frozen-neighbor approximation. The common factor `1 / (a + β)` in the
unnormalized masses cancels, where `a = α |Nᵛ_J| + ε`. -/
noncomputable def labelMass {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (α β ε : ℝ) (w : Finset V → V → ℝ) (rest : Finset V) (v : V) (infected : Bool) : ℝ :=
  let a := α * (rest.filter (G.Adj v)).card + ε
  if infected then a * w rest v / (a * w rest v + β)
  else β / (a * w rest v + β)

open Classical in
/-- The approximate ratio for a one-vertex change; both masses use the same frozen rest. -/
noncomputable def approximateRatio {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α β ε : ℝ) (w : Finset V → V → ℝ) (J K : Finset V) : ℝ :=
  ∑ v : V, if J.erase v = K.erase v ∧ (v ∈ J) ≠ (v ∈ K) then
    labelMass G α β ε w (J.erase v) v (decide (v ∈ K)) /
      labelMass G α β ε w (J.erase v) v (decide (v ∈ J)) else 0

open Classical in
/-- Nagasawa's reverse score is the forward mass `P K {J}` times the Green ratio
`G(K) / G(J)`, with `G` given by the imported `stoppedGreen`. Replace that ratio by
`approximateRatio` and exclude predecessors that would be earlier size-`M` observations. -/
noncomputable def proposalScore {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (Finset V)] (P : Kernel (Finset V) (Finset V))
    (G : SimpleGraph V) (α β ε : ℝ) (w : Finset V → V → ℝ) (M : ℕ)
    (J K : Finset V) : ℝ :=
  if J ≠ ∅ ∧ K.card < M then
    approximateRatio G α β ε w J K * (P K {J}).toReal else 0

/-- Row normalization, with absorption when there is no admissible predecessor. -/
noncomputable def proposalProbability {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (Finset V)] (P : Kernel (Finset V) (Finset V))
    (G : SimpleGraph V) (α β ε : ℝ) (w : Finset V → V → ℝ) (M : ℕ)
    (J K : Finset V) : ℝ :=
  let c := ∑ L : Finset V, proposalScore P G α β ε w M J L
  if c = 0 then if K = J then 1 else 0
  else proposalScore P G α β ε w M J K / c

open Classical in
/-- Weight of a completed reverse path. Each factor corrects the normalized proposal to
its forward transition probability. Nonterminating paths contribute zero. -/
noncomputable def reversePathWeight {V : Type*} [DecidableEq V]
    [MeasurableSpace (Finset V)] (P Q : Kernel (Finset V) (Finset V))
    (M : ℕ) (R : Finset V) (n : ℕ) (ω : ℕ → Finset V) : ℝ≥0∞ :=
  if 0 < n ∧ ω 0 = R ∧ ω n = ∅ ∧
      (∀ k : ℕ, 0 < k → k < n → ω k ≠ ∅ ∧ (ω k).card < M) then
    ∏ k ∈ Finset.range n, P (ω (k + 1)) {ω k} / Q (ω k) {ω (k + 1)}
  else 0

open Classical in
/-- The penultimate reverse configuration identifies the first forward infected vertex. -/
noncomputable def sourceWeight {V : Type*} [DecidableEq V]
    [MeasurableSpace (Finset V)] (P Q : Kernel (Finset V) (Finset V))
    (M : ℕ) (R : Finset V) (v : V) (ω : ℕ → Finset V) : ℝ≥0∞ :=
  ∑' n : ℕ, if ω (n - 1) = {v} then reversePathWeight P Q M R n ω else 0

/-- Sequential importance particles, with resampling disabled. Multiplication by `|V|`
converts the joint source-and-observation mass to likelihood under the uniform source prior. -/
noncomputable def sourceLikelihoodEstimate {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (Finset V)] (P Q : Kernel (Finset V) (Finset V))
    (M : ℕ) (R : Finset V) (N : ℕ) (particles : Fin N → ℕ → Finset V) (v : V) : ℝ≥0∞ :=
  (Fintype.card V : ℝ≥0∞) / N * ∑ i : Fin N, sourceWeight P Q M R v (particles i)

/-- The rectangular grid, with coordinates increasing upward and to the right. -/
def gridGraph (r c : ℕ) : SimpleGraph (Fin r × Fin c) :=
  (SimpleGraph.pathGraph r).boxProd (SimpleGraph.pathGraph c)

/-- Indicator of infection at integer coordinates; coordinates outside the grid give zero. -/
def gridInfectedIndicator {r c : ℕ} (J : Finset (Fin r × Fin c)) (x y : ℤ) : ℤ :=
  if ∃ u ∈ J, (u.1.val : ℤ) = x ∧ (u.2.val : ℤ) = y then 1 else 0

/-- The source's grid weight with the other labels frozen in `J`.
The signs of `sum - card * coordinate` are the signs of mean coordinate minus candidate
coordinate when `J` is nonempty. Up and right increase the respective coordinates.
The exponent is `-(up - down) * d_vert - (right - left) * d_horiz`, using integer
neighbor indicators and signs. Missing neighbors contribute zero; the empty set gives weight one. -/
noncomputable def gridCentroidWeight {r c : ℕ}
    (J : Finset (Fin r × Fin c)) (v : Fin r × Fin c) : ℝ :=
  let up := gridInfectedIndicator J ((v.1.val : ℤ) + 1) v.2.val
  let down := gridInfectedIndicator J ((v.1.val : ℤ) - 1) v.2.val
  let right := gridInfectedIndicator J v.1.val ((v.2.val : ℤ) + 1)
  let left := gridInfectedIndicator J v.1.val ((v.2.val : ℤ) - 1)
  let d_vert := Int.sign ((∑ u ∈ J, (u.1.val : ℤ)) - (J.card : ℤ) * v.1.val)
  let d_horiz := Int.sign ((∑ u ∈ J, (u.2.val : ℤ)) - (J.card : ℤ) * v.2.val)
  (2 : ℝ) ^ (-(up - down) * d_vert - (right - left) * d_horiz)

/-- **Reverse-time SIS source proposal and likelihood estimator.** On a finite nonempty
network, normalize the SIS rates with recovery `β`, infection `α` per infected neighbor,
and total uniform immigration `γ` from the empty state. Observe the first size-`M` set `R`.
The source posterior conditions on that observation before the positive-time return to empty.
Assume positive observation probability, positive `β`, `γ`, `ε` and bias weights, and `α ≥ 0`.

The frozen-neighbor masses define an approximation, not the true conditional law. Replacing
the stopped Green ratio in Nagasawa's expression by `approximateRatio`, restricting predecessors
below `M`, and normalizing gives a Markov proposal covering every admissible forward edge.
The imported `greenRatio_eq_conditionalSamplingRatio` explains the coordinate substitution
only under its survival-conditioned, time-independent conditional-law hypothesis and positive
finite occupation and denominator hypotheses; none is asserted for this approximation.
Forward/proposal factors give sequential importance particles (the no-resampling instance of
SMC), unbiased source likelihood estimates and the indicated normalized posterior identity.
The ratio of sampled likelihoods estimates the posterior; unbiasedness is asserted for the
likelihood estimates, not their ratio.

On an `r × c` grid, take `G := gridGraph r c` and `w := gridCentroidWeight`.
Its directional neighbor indicators and signs give the source's powers-of-two weight.
It is positive for every frozen set and candidate, so it satisfies `hw`.
Nonempty grids require `0 < r` and `0 < c`.
The source reports experiments on grids up to `100 × 100` whose likelihood maximizers
concentrate on one or two neighboring vertices near
the true source. This empirical report supplies no universal or quantified concentration theorem.

Source: J. Koskela, D. Spanò and P. A. Jenkins, "Inference and rare event simulation for
stopped Markov processes via reverse-time sequential Monte Carlo", arXiv:1603.02834 (2016),
Sections 2–3 and 4.3, https://doi.org/10.48550/arXiv.1603.02834;
Statistics and Computing 28 (2018), 131–144, https://doi.org/10.1007/s11222-017-9722-1. -/
public theorem_wanted reverseTimeSISSourceProposal
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
    (G : SimpleGraph V) (α β γ ε : ℝ)
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) (hε : 0 < ε)
    (w : Finset V → V → ℝ)
    (hw : ∀ (J : Finset V) (v : V), 0 < w J v)
    (M : ℕ) (hM : 1 ≤ M) (R : Finset V) (hR : R.card = M)
    (P : Kernel (Finset V) (Finset V)) [IsMarkovKernel P]
    (hP : ∀ J K : Finset V, P J {K} = ENNReal.ofReal (sisJump G α β γ J K))
    (μ : Measure (Finset V)) [IsProbabilityMeasure μ] (hμ : μ = Measure.dirac ∅)
    (hobs : 0 < markovChainMeasure P μ (observationEvent M R)) :
    (∀ (J : Finset V) (v : V),
      0 < labelMass G α β ε w J v true ∧ 0 < labelMass G α β ε w J v false ∧
      labelMass G α β ε w J v true + labelMass G α β ε w J v false = 1) ∧
    ∃ (Q : Kernel (Finset V) (Finset V)) (_ : IsMarkovKernel Q),
      (∀ J K : Finset V,
        Q J {K} = ENNReal.ofReal (proposalProbability P G α β ε w M J K)) ∧
      (∀ J K : Finset V, J ≠ ∅ → K.card < M → 0 < P K {J} → 0 < Q J {K}) ∧
      let ρ := markovChainMeasure P μ
      let σ := markovChainMeasure Q (Measure.dirac R)
      (∀ v : V, (∫⁻ ω, sourceWeight P Q M R v ω ∂σ) =
        ρ (observationEvent M R ∩ {ω | ω 1 = {v}})) ∧
      (∀ v : V, sourcePosterior ρ M R v =
        (∫⁻ ω, sourceWeight P Q M R v ω ∂σ) /
          ∑ u : V, ∫⁻ ω, sourceWeight P Q M R u ω ∂σ) ∧
      (∀ (N : ℕ) (hN : 0 < N) (v : V),
        (∫⁻ particles, sourceLikelihoodEstimate P Q M R N particles v
          ∂Measure.pi (fun _ : Fin N => σ)) =
        (Fintype.card V : ℝ≥0∞) * ρ (observationEvent M R ∩ {ω | ω 1 = {v}}))

end WantedExt.Biology.ReverseTimeSISSourceWanted
