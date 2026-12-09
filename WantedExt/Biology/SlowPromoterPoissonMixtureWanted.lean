/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.StochasticCRNErgodicity
public import WantedExt.Biology.Biophysics.ComplexBalancedNonExplosionWanted
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace WantedExt.Biology.SlowPromoterPoissonMixtureWanted

open Filter Topology Matrix
open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.SystemsBiology (poissonWeight)
open MathlibExt.Biology.Dynamics.StochasticCRNErgodicity (IsStationaryMasterSolution)

/-- Monomer and multimer copy numbers, respectively indexed by `Sum.inl` and `Sum.inr`. -/
abbrev Counts (N : ℕ) := (Fin N ⊕ Fin N) → ℕ

/-- A promoter configuration together with the free molecule counts. -/
abbrev State (N L : ℕ) := Fin L × Counts N

/-- Gene-expression and reversible multimerization parameters, and a finite list of slow
promoter reactions. A binding consumes one indicated multimer; an unbinding releases it.
`production d i` denotes the source's `k_{i d_i}`. -/
structure Network (N L R : ℕ) where
  production : Fin L → Fin N → ℝ
  degradation : Fin N → ℝ
  multimerSize : Fin N → ℕ
  association : Fin N → ℝ
  dissociation : Fin N → ℝ
  source : Fin R → Fin L
  target : Fin R → Fin L
  transcriptionFactor : Fin R → Fin N
  binding : Fin R → Bool
  promoterRate : Fin R → ℝ

namespace Network

/-- Frozen-promoter reactions: birth, death, association and dissociation, in that order. -/
def fastNetwork {N L R : ℕ} (G : Network N L R) :
    ReactionNetwork (Fin N ⊕ Fin N) (Fin N × Fin 4) where
  src r := if r.2 = 0 then 0
    else if r.2 = 1 then Pi.single (Sum.inl r.1) 1
    else if r.2 = 2 then Pi.single (Sum.inl r.1) (G.multimerSize r.1)
    else Pi.single (Sum.inr r.1) 1
  prod r := if r.2 = 0 then Pi.single (Sum.inl r.1) 1
    else if r.2 = 1 then 0
    else if r.2 = 2 then Pi.single (Sum.inr r.1) 1
    else Pi.single (Sum.inl r.1) (G.multimerSize r.1)

/-- Rate constants in the repository's falling-factorial convention. Division by `n!`
converts the source's combinatorial association propensity to this convention. -/
noncomputable def fastRates {N L R : ℕ} (G : Network N L R) (d : Fin L)
    (r : Fin N × Fin 4) : ℝ :=
  if r.2 = 0 then G.production d r.1
  else if r.2 = 1 then G.degradation r.1
  else if r.2 = 2 then G.association r.1 / (G.multimerSize r.1).factorial
  else G.dissociation r.1

/-- The molecule-count part of each binding or unbinding reaction. -/
def slowNetwork {N L R : ℕ} (G : Network N L R) :
    ReactionNetwork (Fin N ⊕ Fin N) (Fin R) where
  src r := if G.binding r then Pi.single (Sum.inr (G.transcriptionFactor r)) 1 else 0
  prod r := if G.binding r then 0 else Pi.single (Sum.inr (G.transcriptionFactor r)) 1

/-- The block-diagonal fast generator, using row rates (source state first). -/
noncomputable def fastGenerator {N L R : ℕ} (G : Network N L R)
    (z w : State N L) : ℝ :=
  if z.1 = w.1 then
    ∑ r, G.fastNetwork.propensity (G.fastRates z.1) r z.2 *
      ((if G.fastNetwork.fire r z.2 = w.2 then 1 else 0) - if z.2 = w.2 then 1 else 0)
  else 0

/-- Slow promoter transitions, including their molecule-count changes and diagonal losses. -/
noncomputable def slowGenerator {N L R : ℕ} (G : Network N L R)
    (z w : State N L) : ℝ :=
  ∑ r, if G.source r = z.1 then
    G.slowNetwork.propensity G.promoterRate r z.2 *
      ((if (G.target r, G.slowNetwork.fire r z.2) = w then 1 else 0) -
        if z = w then 1 else 0)
    else 0

/-- The full generator `Q_fast + ε Q_slow`; the column CME uses its transpose. -/
noncomputable def generator {N L R : ℕ} (G : Network N L R) (ε : ℝ)
    (z w : State N L) : ℝ :=
  G.fastGenerator z w + ε * G.slowGenerator z w

/-- A normalized nonnegative solution of the stationary CME on the countable state space.
`HasSum` requires convergence of each incoming flux sum. -/
def IsStationary {N L R : ℕ} (G : Network N L R) (ε : ℝ) (p : State N L → ℝ) : Prop :=
  (∀ z, 0 ≤ p z) ∧ HasSum p 1 ∧
    ∀ w, HasSum (fun z => p z * G.generator ε z w) 0

/-- One plus the fast and unscaled slow reaction rates, for controlling infinite flux sums. -/
noncomputable def rateWeight {N L R : ℕ} (G : Network N L R) (z : State N L) : ℝ :=
  1 + (∑ r, G.fastNetwork.propensity (G.fastRates z.1) r z.2) +
    ∑ r, if G.source r = z.1 then G.slowNetwork.propensity G.promoterRate r z.2 else 0

/-- Absolute mass with the rate weight; used only for summable families. -/
noncomputable def weightedMass {N L R : ℕ} (G : Network N L R)
    (f : State N L → ℝ) : ℝ :=
  ∑' z, G.rateWeight z * |f z|

/-- Frozen-promoter monomer means `k_{i d_i}/k_{-i}`. -/
noncomputable def proteinMean {N L R : ℕ} (G : Network N L R) (d : Fin L) (i : Fin N) : ℝ :=
  G.production d i / G.degradation i

/-- Frozen-promoter multimer means `β_i (k_{i d_i}/k_{-i})^{n_i}/(n_i! β_{-i})`. -/
noncomputable def multimerMean {N L R : ℕ} (G : Network N L R) (d : Fin L) (i : Fin N) : ℝ :=
  G.association i / ((G.multimerSize i).factorial * G.dissociation i) *
    G.proteinMean d i ^ G.multimerSize i

/-- The joint conditional law, reusing the repository's product-Poisson weights. -/
noncomputable def conditionalLaw {N L R : ℕ} (G : Network N L R)
    (d : Fin L) (x : Counts N) : ℝ :=
  poissonWeight (Sum.elim (G.proteinMean d) (G.multimerMean d)) x

/-- Average the slow generator over the frozen conditional law and all destination counts. -/
noncomputable def reducedGenerator {N L R : ℕ} (G : Network N L R) : Matrix (Fin L) (Fin L) ℝ :=
  fun d e => ∑' x, G.conditionalLaw d x * ∑' y, G.slowGenerator (d, x) (e, y)

end Network

/-- The monomer marginal of a function `p` on states: the sum over promoter configurations and
multimer counts. -/
noncomputable def proteinMarginal {N L : ℕ} (p : State N L → ℝ) (x : Fin N → ℕ) : ℝ :=
  ∑ d, ∑' u : Fin N → ℕ, p (d, Sum.elim x u)

/-- **Poisson-mixture limit under slow promoter kinetics.** For finitely many genes and
nonempty promoter configurations, monomer production is nonnegative, degradation and both
multimerization rates are positive, and multimer sizes are positive integers. Slow reactions
change promoter configuration, bind or release one transcription-factor multimer, and have
nonnegative rates. Zero production is allowed, giving degenerate Poisson components.

Assume a unique stationary CME law for every sufficiently small positive `ε` and the
first-order expansion of Eq. (8). Here that expansion is explicitly interpreted in
rate-weighted ℓ¹: its coefficients and stationary laws have summable rate-weighted absolute
mass, and the remainder is `o(ε)` in that mass. This integrability condition justifies the
infinite marginal and generator-averaging sums; pointwise asymptotics alone would not do so.
The existence of the expansion is a hypothesis, not a stochastic-stability result proved by
the source. Frozen-network non-explosion is the prerequisite recorded in
`ComplexBalancedNonExplosionWanted.ae_tendsto_jumpTime_of_isComplexBalanced` for positive
complex-balanced equilibria; no replacement of that prerequisite is declared here.

The frozen law is the product of independent monomer and multimer Poisson laws. The joint
stationary law converges in ℓ¹, and its monomer marginal converges pointwise, to the mixture
whose probability weights are stationary for the averaged finite promoter chain. Each
binding reaction averages to `α` times its conditional multimer mean; unbinding averages
to its constant rate. All generators use row rates.

Source: M. A. Al-Radhawi, D. Del Vecchio and E. D. Sontag,
"Multi-modality in gene regulatory networks with slow promoter kinetics",
PLoS Computational Biology 15 (2019), e1006784, Propositions 1–2, Theorem 3,
Corollary 4 and Eqs. (2)–(12), https://doi.org/10.1371/journal.pcbi.1006784. -/
theorem_wanted tendsto_stationary_poissonMixture
    {N L R : ℕ} (hN : 0 < N) (hL : 0 < L) (G : Network N L R)
    (hk : ∀ d i, 0 ≤ G.production d i) (hδ : ∀ i, 0 < G.degradation i)
    (hβ : ∀ i, 0 < G.association i) (hβminus : ∀ i, 0 < G.dissociation i)
    (hn : ∀ i, 0 < G.multimerSize i)
    (hα : ∀ r, 0 ≤ G.promoterRate r) (hchange : ∀ r, G.source r ≠ G.target r)
    (pε : ℝ → State N L → ℝ) (p₀ p₁ : State N L → ℝ)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hstationary : ∀ ε ∈ Set.Ioo 0 ε₀, G.IsStationary ε (pε ε))
    (hunique : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ p, G.IsStationary ε p → p = pε ε)
    (hcoefficients : Summable (fun z => G.rateWeight z * |p₀ z|) ∧
      Summable (fun z => G.rateWeight z * |p₁ z|))
    (hstationary_moments : ∀ ε ∈ Set.Ioo 0 ε₀,
      Summable (fun z => G.rateWeight z * |pε ε z|))
    (hexpansion : Asymptotics.IsLittleO (𝓝[>] (0 : ℝ))
      (fun ε => G.weightedMass (fun z => pε ε z - p₀ z - ε * p₁ z)) (fun ε => ε)) :
    (∀ d, (∀ x, 0 ≤ G.conditionalLaw d x) ∧ HasSum (G.conditionalLaw d) 1 ∧
      IsStationaryMasterSolution G.fastNetwork (G.fastRates d) (G.conditionalLaw d) ∧
      (∀ x, G.conditionalLaw d x =
        poissonWeight (G.proteinMean d) (fun i => x (Sum.inl i)) *
        poissonWeight (G.multimerMean d) (fun i => x (Sum.inr i)))) ∧
    (∀ d i, HasSum (fun x => G.conditionalLaw d x * (x (Sum.inr i) : ℝ))
      (G.multimerMean d i)) ∧
    (∀ d r, HasSum
      (fun x => G.conditionalLaw d x * G.slowNetwork.propensity G.promoterRate r x)
      (G.promoterRate r * if G.binding r then G.multimerMean d (G.transcriptionFactor r) else 1)) ∧
    ProbabilityTheory.IsRateMatrix G.reducedGenerator ∧
    (∀ d e, G.reducedGenerator d e =
      ∑ r, if G.source r = d then
        (G.promoterRate r *
          (if G.binding r then G.multimerMean d (G.transcriptionFactor r) else 1)) *
          ((if G.target r = e then 1 else 0) - if d = e then 1 else 0)
        else 0) ∧
    ∃ weights : Fin L → ℝ,
      (∀ d, 0 ≤ weights d) ∧ (∑ d, weights d = 1) ∧
      weights ᵥ* G.reducedGenerator = 0 ∧
      (∀ z, p₀ z = weights z.1 * G.conditionalLaw z.1 z.2) ∧
      Tendsto (fun ε => ∑' z, |pε ε z - weights z.1 * G.conditionalLaw z.1 z.2|)
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      (∀ x, Tendsto (fun ε => proteinMarginal (pε ε) x) (𝓝[>] (0 : ℝ))
        (𝓝 (∑ d, weights d * poissonWeight (G.proteinMean d) x)))

end WantedExt.Biology.SlowPromoterPoissonMixtureWanted
