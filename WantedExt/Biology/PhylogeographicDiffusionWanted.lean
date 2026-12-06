/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.SubstitutionModels
public import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthTree
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

namespace WantedExt.Biology.PhylogeographicDiffusionWanted

open Finset Matrix MeasureTheory ProbabilityTheory Filter Topology
open Cslib.Bioinformatics.Phylogenetics
open FelsensteinPruning MathlibExt.Biology.Phylogenetics.SubstitutionModels
open scoped ENNReal NNReal

/-- Nonnegative elapsed times on every edge of the shared phylogeny. -/
def NonnegativeLengths {L : Type*} : BranchLengthTree L → Prop
  | .leaf _ => True
  | .node t l u r => 0 ≤ t ∧ NonnegativeLengths l ∧ 0 ≤ u ∧ NonnegativeLengths r

/-- Tip labels, retaining multiplicities. -/
def tipLabels {L : Type*} : BranchLengthTree L → List L
  | .leaf l => [l]
  | .node _ l _ r => tipLabels l ++ tipLabels r

/-- An edge joins distinct states when either directed rate is positive. For a reversible
chain with positive frequencies, positivity in one direction implies positivity in the other. -/
def rateGraph {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ) : SimpleGraph (Fin K) where
  Adj a b := a ≠ b ∧ (0 < Q a b ∨ 0 < Q b a)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Number of jumps in `(0,t]`; non-explosion makes this set finite almost surely. -/
noncomputable def jumpCount {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ) (a : Fin K)
    (ω : ℕ → (Fin K → Fin K) × ℝ) (t : ℝ≥0) : ℕ :=
  Nat.card {n : ℕ // 0 < n ∧ ctmcJumpTime Q a ω n ≤ (t : ℝ≥0∞)}

/-- A root state and a sequence of independent branch drivers. Branches use binary-heap
indices, with the root indexed by `0`. -/
abbrev TreeInput (K : ℕ) := Fin K × (ℕ → ℕ → (Fin K → Fin K) × ℝ)

/-- The root has law `ρ`; all branch drivers are independent CTMC input sequences. -/
noncomputable def treeInputLaw {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : IsRateMatrix Q) (ρ : PMF (Fin K)) : Measure (TreeInput K) :=
  ρ.toMeasure.prod (Measure.infinitePi fun _ : ℕ => ctmcInputMeasure hQ)

/-- Observed tips produced by independent branch evolution, conditioned on the current
ancestral state. Both sequence and geographic evolution use the same timed tree. -/
noncomputable def tipsMatch {K N : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ)
    (Y : Fin N → Fin K) : BranchLengthTree (Fin N) → Fin K →
      (ℕ → ℕ → (Fin K → Fin K) × ℝ) → ℕ → Prop
  | .leaf l, a, _, _ => a = Y l
  | .node t l u r, a, ω, v =>
      tipsMatch Q Y l (ctmcPath Q a (ω (2 * v + 1)) t.toNNReal) ω (2 * v + 1) ∧
      tipsMatch Q Y r (ctmcPath Q a (ω (2 * v + 2)) u.toNNReal) ω (2 * v + 2)

/-- The event that the root and branch inputs yield the supplied tip observations. -/
def observedTips {K N : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ)
    (τ : BranchLengthTree (Fin N)) (Y : Fin N → Fin K) : Set (TreeInput K) :=
  {x | tipsMatch Q Y τ x.1 x.2 0}

/-- Independent alignment columns, conditionally on the fixed tree and sequence parameters. -/
noncomputable def alignmentInputLaw {A : ℕ} {Q : Matrix (Fin A) (Fin A) ℝ}
    (hQ : IsRateMatrix Q) (ρ : PMF (Fin A)) (M : ℕ) : Measure (Fin M → TreeInput A) :=
  Measure.pi fun _ => treeInputLaw hQ ρ

/-- Conditional joint sampling law: sequence and location inputs are independent. -/
noncomputable def jointInputLaw {K A : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    {Qseq : Matrix (Fin A) (Fin A) ℝ} (hQ : IsRateMatrix Q) (hSeq : IsRateMatrix Qseq)
    (ρ : PMF (Fin K)) (ρseq : PMF (Fin A)) (M : ℕ) :
    Measure ((Fin M → TreeInput A) × TreeInput K) :=
  (alignmentInputLaw hSeq ρseq M).prod (treeInputLaw hQ ρ)

/-- The event of observing the whole alignment and the geographic tip states. -/
def observedData {K A N M : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ)
    (Qseq : Matrix (Fin A) (Fin A) ℝ) (τ : BranchLengthTree (Fin N))
    (D : Fin M → Fin N → Fin A) (Y : Fin N → Fin K) :
    Set ((Fin M → TreeInput A) × TreeInput K) :=
  {x | (∀ k, x.1 k ∈ observedTips Qseq τ (D k)) ∧ x.2 ∈ observedTips Q τ Y}

/-- Unnormalized posterior weight: conditional joint data probability times the tree,
geographic-rate, sequence-rate and clock/coalescent-parameter prior densities.
Normalization by the data evidence is deliberately not part of this definition. -/
noncomputable def posteriorWeight {K A N M : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    {Qseq : Matrix (Fin A) (Fin A) ℝ} (hQ : IsRateMatrix Q) (hSeq : IsRateMatrix Qseq)
    (ρ : PMF (Fin K)) (ρseq : PMF (Fin A)) (τ : BranchLengthTree (Fin N))
    (D : Fin M → Fin N → Fin A) (Y : Fin N → Fin K)
    (pTree pGeo pSeq pParameters : ℝ) : ℝ :=
  (jointInputLaw hQ hSeq ρ ρseq M).real (observedData Q Qseq τ D Y) *
    pTree * pGeo * pSeq * pParameters

/-- **Discrete-trait CTMC phylogeographic diffusion.** Geography is `Fin K`; `τ` is a rooted
binary, time-measured phylogeny, with each of the `N` taxa occurring exactly once, observed
locations `Y`, and latent root/internal states. The geographic generator is `μ • gtrRate π s`,
with symmetric positive off-diagonal exchangeabilities and positive normalized frequencies.
The exchangeability normalization makes the stationary expected number of jumps in time `t`
equal to `μ*t`. Its transition function is the matrix exponential, is stochastic, satisfies
Chapman–Kolmogorov, detailed balance and stationarity, and has a real eigendecomposition.
The jump-and-hold construction uses exponential holding times and jumps of probability
`Q a b / (-Q a a)`; its finite-dimensional distributions are the CTMC transition products.
Connectivity characterizes convergence to `π` from every start. Strict exchangeabilities make
the graph complete here. Symmetric rates are indexed by the `K*(K-1)/2` unordered site pairs;
the displayed normalization fixes their overall scale.

Both chains evolve on the same timed tree with independent branch drivers. Sequence columns
are also conditionally independent. Their joint sampling law is a product, and the
unnormalized posterior factorizes into the two likelihoods and the specified priors. Both
likelihoods integrate out every ancestral state, including the root, using Felsenstein pruning.
The reversible transition clause uses the GTR infrastructure, in particular
`isDetailedBalance_ctmcTransition_gtrRate` after rescaling time.

Positive `μ`, `K ≥ 2`, a nonempty sequence alphabet, and nonnegative branch lengths make the
probabilistic interpretation valid; they exclude zero exit rates and impossible singleton
normalization. A binary resolution with zero-length edges includes multifurcating trees.
Prior densities are only evaluated pointwise; no positive-evidence or posterior-normalization
claim is made.

Source: P. Lemey, A. Rambaut, A. J. Drummond and M. A. Suchard, "Bayesian phylogeography finds
its roots", PLoS Computational Biology 5(9) (2009), e1000520, Methods, Equations (1)–(3) and (8),
https://doi.org/10.1371/journal.pcbi.1000520. The jump-and-hold interpretation is that of
J. R. Norris, *Markov Chains*, Cambridge University Press (1997), Sections 2.6–2.8. -/
public theorem_wanted phylogeographicDiffusion (K A N M : ℕ) (hK : 2 ≤ K)
    (hA : 1 ≤ A) (hN : 1 ≤ N) (μ : ℝ) (hμ : 0 < μ)
    (π : Fin K → ℝ) (s : Matrix (Fin K) (Fin K) ℝ)
    (hπ : ∀ a, 0 < π a) (hπsum : ∑ a, π a = 1)
    (hs : ∀ a b, s a b = s b a) (hspos : ∀ a b, a ≠ b → 0 < s a b)
    (hnorm : ∑ a, π a * ∑ b ∈ univ.erase a, s a b * π b = 1)
    (Qseq : Matrix (Fin A) (Fin A) ℝ) (hSeq : IsRateMatrix Qseq)
    (πseq : Fin A → ℝ) (hπseq : ∀ a, 0 ≤ πseq a) (hπseqsum : ∑ a, πseq a = 1)
    (τ : BranchLengthTree (Fin N)) (hτ : NonnegativeLengths τ)
    (htaxa : (tipLabels τ).Perm (List.ofFn (fun a : Fin N => a)))
    (Y : Fin N → Fin K) (D : Fin M → Fin N → Fin A)
    (Θ : Type*) (θ : Θ) (treePrior : BranchLengthTree (Fin N) → Θ → ℝ)
    (geoPrior : Matrix (Fin K) (Fin K) ℝ → ℝ)
    (seqPrior : Matrix (Fin A) (Fin A) ℝ → ℝ) (parameterPrior : Θ → ℝ)
    (hpriors : 0 ≤ treePrior τ θ ∧ 0 ≤ geoPrior (μ • gtrRate π s) ∧
      0 ≤ seqPrior Qseq ∧ 0 ≤ parameterPrior θ) :
    let Q := μ • gtrRate π s
    ∃ hQ : IsRateMatrix Q, ∃ ρ : PMF (Fin K), ∃ ρseq : PMF (Fin A),
      (∀ a, ρ a = ENNReal.ofReal (π a)) ∧
      (∀ a, ρseq a = ENNReal.ofReal (πseq a)) ∧
      (∀ a b, a ≠ b → Q a b = μ * s a b * π b ∧ 0 < Q a b) ∧
      (∀ a, Q a a = -∑ b ∈ univ.erase a, Q a b) ∧
      (∀ t : ℝ, ctmcTransition Q t = NormedSpace.exp (t • Q)) ∧
      ctmcTransition Q 0 = 1 ∧
      (∀ t u : ℝ, ctmcTransition Q (t + u) = ctmcTransition Q t * ctmcTransition Q u) ∧
      (∀ t : ℝ, 0 ≤ t → ctmcTransition Q t ∈ rowStochastic ℝ (Fin K)) ∧
      IsDetailedBalance π Q ∧
      (∀ t : ℝ, IsDetailedBalance π (ctmcTransition Q t) ∧ π ᵥ* ctmcTransition Q t = π) ∧
      (∃ V : Matrix (Fin K) (Fin K) ℝ, IsUnit V ∧
        ∃ d : Fin K → ℝ, Q = V * diagonal d * V⁻¹ ∧
          ∀ t : ℝ, ctmcTransition Q t = V * diagonal (fun a => Real.exp (t * d a)) * V⁻¹) ∧
      Fintype.card {p : Fin K × Fin K // p.1 < p.2} = K * (K - 1) / 2 ∧
      -(∑ a, π a * Q a a) = μ ∧
      (∀ a, 0 < -Q a a ∧
        (ctmcInputMeasure hQ).map (fun ω => (ctmcHoldingTime Q a ω 0).toReal) =
          expMeasure (-Q a a) ∧
        (∀ b, a ≠ b → (hQ.ctmcJumpPMF a b).toReal = Q a b / (-Q a a))) ∧
      (∀ a, ∀ᵐ ω ∂ctmcInputMeasure hQ, Tendsto (ctmcJumpTime Q a ω) atTop (𝓝 ∞)) ∧
      (∀ a (n : ℕ) (t : Fin n → ℝ≥0) (b : Fin n → Fin K),
        (ctmcInputMeasure hQ).real {ω | ∀ k, ctmcPath Q a ω (∑ j ∈ Iic k, t j) = b k} =
          ∏ k, ctmcTransition Q (t k) ((Fin.cons a b : Fin (n + 1) → Fin K) k.castSucc) (b k)) ∧
      (∀ t : ℝ≥0, (∀ a, Integrable (fun ω => (jumpCount Q a ω t : ℝ)) (ctmcInputMeasure hQ)) ∧
        ∑ a, π a * ∫ ω, (jumpCount Q a ω t : ℝ) ∂ctmcInputMeasure hQ = μ * (t : ℝ)) ∧
      (rateGraph Q).Connected ∧
      ((rateGraph Q).Connected ↔ ∀ a b, Tendsto (fun t : ℝ => ctmcTransition Q t a b)
        atTop (𝓝 (π b))) ∧
      iIndepFun (fun v (ω : ℕ → ℕ → (Fin K → Fin K) × ℝ) => ω v)
        (Measure.infinitePi fun _ : ℕ => ctmcInputMeasure hQ) ∧
      IndepFun Prod.fst Prod.snd (jointInputLaw hQ hSeq ρ ρseq M) ∧
      (treeInputLaw hQ ρ).real (observedTips Q τ Y) =
        likelihood (fun l => Pi.single (Y l) 1) (τ.toTree Q) π ∧
      (alignmentInputLaw hSeq ρseq M).real {x | ∀ k, x k ∈ observedTips Qseq τ (D k)} =
        ∏ k, likelihood (fun l => Pi.single (D k l) 1) (τ.toTree Qseq) πseq ∧
      posteriorWeight hQ hSeq ρ ρseq τ D Y (treePrior τ θ) (geoPrior Q)
          (seqPrior Qseq) (parameterPrior θ) =
        (∏ k, likelihood (fun l => Pi.single (D k l) 1) (τ.toTree Qseq) πseq) *
          likelihood (fun l => Pi.single (Y l) 1) (τ.toTree Q) π *
          treePrior τ θ * geoPrior Q * seqPrior Qseq * parameterPrior θ ∧
      likelihood (fun l => Pi.single (Y l) 1) (τ.toTree Q) π =
        ∑ a, π a * prune (fun l => Pi.single (Y l) 1) (τ.toTree Q) a ∧
      (∀ k, likelihood (fun l => Pi.single (D k l) 1) (τ.toTree Qseq) πseq =
        ∑ a, πseq a * prune (fun l => Pi.single (D k l) 1) (τ.toTree Qseq) a)

end WantedExt.Biology.PhylogeographicDiffusionWanted
