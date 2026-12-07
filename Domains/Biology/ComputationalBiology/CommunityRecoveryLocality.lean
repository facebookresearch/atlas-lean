/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ChernoffInformation
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.UnitInterval

/-!
# Community recovery from local pairwise measurements

Chen, Kamath, Suh and Tse model haplotype phasing as community recovery on a measurement graph
with locality. Each vertex `i` of a finite vertex type carries an unknown binary label `X i`. On
every edge `e` of a measurement graph `G`, independently, a Poisson(`λ`) number of samples is
taken, each equal to the parity `X i ⊕ X j` of the edge with probability `1 - θ` and to its
negation with probability `θ`. The expected total number of samples is `m = λ |E(G)|`. An
estimator `ψ` maps the samples to a labelling; it recovers `X` exactly when it returns `X` or
its global flip `X ⊕ 1`, and its error probability is the worst case over labellings,
`P_e(ψ) = max_X P{ψ(Y) ∉ {X, X ⊕ 1}}`.

The measurement graphs are the ring `R_r` (cyclic distance at most `r`), the line `L_r`
(distance at most `r`) and the grid of the `k × k` integer square (Euclidean distance at most
`ρ`). For `L`-wise measurements every sample of a hyperedge `e : Fin L → V` reads each of its
`L` vertices independently with error `p` and then flips the whole reading with probability
`1/2`; the threshold for this model involves the Chernoff information of the binomial mixtures
`P₀ = (1 - p) Binomial(L - 1, p) + p Binomial(L - 1, 1 - p)` and
`P₁ = p Binomial(L - 1, p) + (1 - p) Binomial(L - 1, 1 - p)`.

## Main definitions

* `flipLabels`, `RecoversUpToFlip`, `edgeParity`.
* `ringGraph n r`, `lineGraph n r`, `gridGraph k ρ`: the measurement graphs.
* `SampleList`, `flipMass`, `noisyBit`, `poissonPMF`, `iidList`, `poissonSamples`: the sampling
  model.
* `pairwiseLaw G λ θ X`: the law of all pairwise samples, a product over the edges.
* `errorProb law ψ X` and `worstCaseError law ψ = ⨆ X, errorProb law ψ X`.
* `sampleSize G λ = λ |E(G)|`.
* `ringThreshold`, `lineThreshold`, `gridThreshold`: the sample sizes `m*` of the source.
* `lwiseSample`, `lwiseLaw`, `ringCliques`, `lwiseSampleSize`, `binomialMass`, `lwiseP0`,
  `lwiseP1`, `lwiseThreshold`: the `L`-wise model.

## Main results

* `pairwiseLaw_flipLabels`, `lwiseLaw_flipLabels`: the laws of the samples do not change when
  every label is flipped, and `errorProb_flipLabels` transfers this to error probabilities.
* `pairwiseLaw_singleton`: the likelihood of the samples is the product over the edges of the
  probabilities of the samples of each edge.
* `iidList_apply`, `poissonSamples_apply`: the probability of a list of samples on one edge.
* `errorProb_const_self`, `worstCaseError_const`: an estimator with a constant output recovers
  that output's labelling with probability one, and, for probability laws on a finite vertex
  type with two distinct vertices, its worst-case error probability is `1`.
* `ringThreshold_eq`, `ringThreshold_pos`: `m* = n log n / (2 (1 - 2 √(θ (1 - θ))))` for
  `0 < θ < 1`, positive for `n ≥ 2` and `θ ≠ 1/2`.
* `chernoffInformation_lwiseP0_lwiseP1`: the closed form (16) of the Chernoff information of
  `P₀` and `P₁` for `0 < p < 1` and `L ≥ 1`.
* `chernoffInformation_lwiseP0_lwiseP1_two` and `lwiseThreshold_two`: for `L = 2` and
  `0 < p < 1` this Chernoff information is `KL(1/2 ‖ θ)` with `θ = 2 p (1 - p)`, and `m*` is
  the ring threshold at that `θ`.

## References

* Yuxin Chen, Govinda Kamath, Changho Suh and David Tse, "Community Recovery in Graphs with
  Locality", ICML 2016, PMLR 48; preprint arXiv:1602.03828, Section 2.1 (sampling model),
  Section 2.2 (error probability), Section 2.4, equations (3)–(4), Theorems 1–2, Section 4.2,
  equations (13)–(14), and Theorem 5, equations (15)–(16).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.CommunityRecoveryLocality

open MeasureTheory ProbabilityTheory
open MathlibExt.InformationTheory
open MathlibExt.Quantum.ClassicalFuchsVanDeGraaf (bhattacharyyaCoeff)
open scoped NNReal ENNReal Nat

variable {V α : Type*}

/-! ### Labellings and parities -/

/-- **Global flip of a labelling.** `flipLabels X i = !X i`, the labelling `X ⊕ 1`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.2. -/
def flipLabels (X : V → Bool) : V → Bool := fun i => !X i

/-- **Exact recovery up to a global flip.** `RecoversUpToFlip X x` holds when `x = X` or
`x = flipLabels X`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.2. -/
def RecoversUpToFlip (X x : V → Bool) : Prop := x = X ∨ x = flipLabels X

/-- **Edge parity.** For labels `X`, the parity `X i ⊕ X j` of the unordered pair `s(i, j)`,
that is `Sym2.lift` of `fun i j => xor (X i) (X j)`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.1, equation (2). -/
def edgeParity (X : V → Bool) : Sym2 V → Bool :=
  Sym2.lift ⟨fun i j => xor (X i) (X j), fun i j => Bool.xor_comm (X i) (X j)⟩

/-- **Flipping twice.** `flipLabels (flipLabels X) = X` for every labelling `X`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.2. -/
@[simp] theorem flipLabels_flipLabels (X : V → Bool) : flipLabels (flipLabels X) = X := by
  funext i
  simp [flipLabels]

/-- **Recovery of a flipped labelling.** For labellings `X` and `x`,
`RecoversUpToFlip (flipLabels X) x ↔ RecoversUpToFlip X x`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.2. -/
theorem recoversUpToFlip_flipLabels (X x : V → Bool) :
    RecoversUpToFlip (flipLabels X) x ↔ RecoversUpToFlip X x := by
  unfold RecoversUpToFlip
  rw [flipLabels_flipLabels, or_comm]

/-- **Parities do not see a global flip.** `edgeParity (flipLabels X) = edgeParity X` for every
labelling `X`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.2. -/
@[simp] theorem edgeParity_flipLabels (X : V → Bool) :
    edgeParity (flipLabels X) = edgeParity X := by
  funext e
  induction e using Sym2.ind with
  | _ i j => simp [edgeParity, flipLabels]

/-! ### Measurement graphs -/

/-- **Ring measurement graph** `R_r` on `Fin n`: distinct vertices `i` and `j` are adjacent when
their cyclic distance is at most `r`, that is when `(i - j : Fin n) ≤ r` or `(j - i : Fin n) ≤ r`
as natural numbers (subtraction modulo `n`).

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.1, the ring `R_r`. -/
def ringGraph (n r : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (((i - j : Fin n) : ℕ) ≤ r ∨ ((j - i : Fin n) : ℕ) ≤ r)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n r : ℕ) : DecidableRel (ringGraph n r).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (((i - j : Fin n) : ℕ) ≤ r ∨ ((j - i : Fin n) : ℕ) ≤ r)))

/-- **Line measurement graph** `L_r` on `Fin n`: distinct vertices `i` and `j` are adjacent when
`|i - j| ≤ r`, written `i ≤ j + r` and `j ≤ i + r` on the natural-number values.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.1, the line `L_r`. -/
def lineGraph (n r : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (i : ℕ) ≤ j + r ∧ (j : ℕ) ≤ i + r
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n r : ℕ) : DecidableRel (lineGraph n r).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (i : ℕ) ≤ j + r ∧ (j : ℕ) ≤ i + r))

/-- **Grid measurement graph** on the integer points `Fin k × Fin k` of a `k × k` square, with
radius `ρ`: distinct points `p` and `q` are adjacent when their Euclidean distance
`√((p.1 - q.1)² + (p.2 - q.2)²)` is at most `ρ`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.1, the grid (with `n = k²` vertices). -/
def gridGraph (k : ℕ) (ρ : ℝ) : SimpleGraph (Fin k × Fin k) where
  Adj p q := p ≠ q ∧
    √((((p.1 : ℕ) : ℝ) - (q.1 : ℕ)) ^ 2 + (((p.2 : ℕ) : ℝ) - (q.2 : ℕ)) ^ 2) ≤ ρ
  symm := ⟨fun p q h => ⟨h.1.symm, by
    have e : (((q.1 : ℕ) : ℝ) - (p.1 : ℕ)) ^ 2 + (((q.2 : ℕ) : ℝ) - (p.2 : ℕ)) ^ 2 =
        (((p.1 : ℕ) : ℝ) - (q.1 : ℕ)) ^ 2 + (((p.2 : ℕ) : ℝ) - (q.2 : ℕ)) ^ 2 := by ring
    rw [e]
    exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance (k : ℕ) (ρ : ℝ) : DecidableRel (gridGraph k ρ).Adj :=
  Classical.decRel _

/-! ### The sampling model -/

/-- **Sample lists.** The outcomes, in the order taken, of the samples on one edge or hyperedge:
a list `toList` of elements of `α`, with the discrete σ-algebra.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.1, the samples `Y_{i,j}^{(l)}`, `1 ≤ l ≤ N_{i,j}`. -/
structure SampleList (α : Type*) where
  /-- The outcomes of the samples, in the order taken. -/
  toList : List α

instance (α : Type*) : MeasurableSpace (SampleList α) := ⊤

instance (α : Type*) : MeasurableSingletonClass (SampleList α) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- **Bit-flip mass.** For `q ∈ [0, 1]`, `flipMass q true = q` and `flipMass q false = 1 - q`,
as extended nonnegative reals (`ENNReal.ofReal`).

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.1, equation (2), and Section 4.2, equation (14). -/
noncomputable def flipMass (q : unitInterval) (b : Bool) : ℝ≥0∞ :=
  if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)

/-- **Total bit-flip mass.** For `q ∈ [0, 1]` and `b : Bool`,
`∑ c, flipMass q (xor c b) = 1`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.1, equation (2). -/
theorem sum_flipMass_xor (q : unitInterval) (b : Bool) : ∑ c, flipMass q (xor c b) = 1 := by
  have h : flipMass q true + flipMass q false = 1 := by
    simp only [flipMass, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (unitInterval.nonneg q) (sub_nonneg.mpr (unitInterval.le_one q)),
      add_sub_cancel, ENNReal.ofReal_one]
  cases b
  · simpa [Fintype.sum_bool] using h
  · simpa [Fintype.sum_bool, add_comm] using h

/-- **Noisy observation of a bit.** For `q ∈ [0, 1]` and `b : Bool`, the law on `Bool` with
mass `1 - q` at `b` and `q` at `!b`, that is `noisyBit q b c = flipMass q (xor c b)`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.1, equation (2). -/
noncomputable def noisyBit (q : unitInterval) (b : Bool) : PMF Bool :=
  PMF.ofFintype (fun c => flipMass q (xor c b)) (sum_flipMass_xor q b)

/-- **Poisson law as a PMF.** For a rate `λ ≥ 0`, `Measure.toPMF` of Mathlib's
`poissonMeasure λ`, the sum over `k` of `exp (-λ) λ ^ k / k!` times the Dirac mass at `k`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.1, `N_{i,j} ~ Poisson(λ)`. -/
noncomputable def poissonPMF (lam : ℝ≥0) : PMF ℕ := (poissonMeasure lam).toPMF

/-- **Independent samples as a list.** For a law `μ` on `α`: `iidList μ 0` is the point mass at
the empty list, and `iidList μ (k + 1)` draws `a` from `μ` and puts it in front of an
independent draw from `iidList μ k`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.1, samples independent given `N_{i,j}`. -/
noncomputable def iidList (μ : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure ([] : List α)
  | k + 1 => μ.bind fun a => (iidList μ k).map (List.cons a)

/-- **Poisson number of independent samples.** For a rate `λ ≥ 0` and a law `μ` on `α`, the
law `(poissonPMF λ).bind (iidList μ)`: a count `N` drawn from `poissonPMF λ`, then `N`
independent draws from `μ`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.1, equations (1)–(2). -/
noncomputable def poissonSamples (lam : ℝ≥0) (μ : PMF α) : PMF (List α) :=
  (poissonPMF lam).bind (iidList μ)

/-- **Law of the pairwise samples.** For a measurement graph `G` on a finite vertex type, a rate
`λ ≥ 0`, an error rate `θ ∈ [0, 1]` and labels `X`, the product over the edges `e` of `G`
(`Measure.pi`) of the laws `poissonSamples λ (noisyBit θ (edgeParity X e))`, carried to
`SampleList Bool` by `SampleList.mk`: on every edge,
independently, a Poisson(`λ`) number of independent samples, each equal to the parity of the
edge with probability `1 - θ` and to its negation with probability `θ`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.1, equations (1)–(2). -/
noncomputable def pairwiseLaw [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ≥0)
    (θ : unitInterval) (X : V → Bool) : Measure (G.edgeSet → SampleList Bool) :=
  Measure.pi fun e =>
    ((poissonSamples lam (noisyBit θ (edgeParity X e))).map SampleList.mk).toMeasure

/-- **Error probability at a labelling.** For laws `law X` of the observations on `Ω`, one for
each labelling `X`, an estimator `ψ : Ω → V → Bool` and labels `X`, the probability
`(law X).real {ω | ¬ RecoversUpToFlip X (ψ ω)}` that `ψ` returns neither `X` nor its global flip.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.2. -/
noncomputable def errorProb {Ω : Type*} [MeasurableSpace Ω] (law : (V → Bool) → Measure Ω)
    (ψ : Ω → V → Bool) (X : V → Bool) : ℝ :=
  (law X).real {ω | ¬ RecoversUpToFlip X (ψ ω)}

/-- **Worst-case error probability.** `worstCaseError law ψ = ⨆ X, errorProb law ψ X`, the real
supremum over all labellings `X : V → Bool`. Lean convention: the real supremum of a family with
no upper bound is `0`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.2, `P_e(ψ)`. -/
noncomputable def worstCaseError {Ω : Type*} [MeasurableSpace Ω]
    (law : (V → Bool) → Measure Ω) (ψ : Ω → V → Bool) : ℝ :=
  ⨆ X : V → Bool, errorProb law ψ X

/-- **Expected total number of pairwise samples.** `sampleSize G λ = λ |E(G)|`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.1, equation (1). -/
noncomputable def sampleSize [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ≥0) : ℝ :=
  lam * G.edgeFinset.card

/-- **Ring threshold.** `ringThreshold n θ = n log n / (2 (1 - exp (-KL(1/2 ‖ θ))))`, with
`KL(1/2 ‖ θ) = bernoulliKL (1/2) θ`. Lean conventions: `Real.log 0 = 0` and `x / 0 = 0`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 1, equation (6). -/
noncomputable def ringThreshold (n : ℕ) (θ : ℝ) : ℝ :=
  n * Real.log n / (2 * (1 - Real.exp (-bernoulliKL (1 / 2) θ)))

/-- **Line threshold.** For `r = n ^ β`,
`lineThreshold n β θ = max (1/2) β · n log n / (1 - exp (-KL(1/2 ‖ θ)))`. Lean conventions:
`Real.log 0 = 0` and `x / 0 = 0`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 2, equation (10). -/
noncomputable def lineThreshold (n : ℕ) (β θ : ℝ) : ℝ :=
  max (1 / 2) β * n * Real.log n / (1 - Real.exp (-bernoulliKL (1 / 2) θ))

/-- **Grid threshold.** For `r = n ^ β`,
`gridThreshold n β θ = max (1/2) (4 β) · n log n / (1 - exp (-KL(1/2 ‖ θ)))`. Lean conventions:
`Real.log 0 = 0` and `x / 0 = 0`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 2, equation (11). -/
noncomputable def gridThreshold (n : ℕ) (β θ : ℝ) : ℝ :=
  max (1 / 2) (4 * β) * n * Real.log n / (1 - Real.exp (-bernoulliKL (1 / 2) θ))

/-! ### `L`-wise samples -/

/-- **Law of one `L`-wise sample.** For a per-vertex error rate `p ∈ [0, 1]` and the labels
`x : Fin L → Bool` of the `L` vertices of a hyperedge, the law on `Fin L → Bool` with mass
`2⁻¹ * ∏ k, flipMass p (xor (y k) (x k)) + 2⁻¹ * ∏ k, flipMass p (!xor (y k) (x k))` at `y`:
with weights `1/2`, the product law of independent readings `Z k` equal to `x k` with
probability `1 - p`, and the same product law with every reading negated.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 4.2, equations (13)–(14). -/
noncomputable def lwiseSample {L : ℕ} (p : unitInterval) (x : Fin L → Bool) :
    PMF (Fin L → Bool) :=
  PMF.ofFintype (fun y => 2⁻¹ * ∏ k, flipMass p (xor (y k) (x k)) +
      2⁻¹ * ∏ k, flipMass p (!xor (y k) (x k))) (by
    have h1 : ∀ k, ∑ b, flipMass p (xor b (x k)) = 1 := fun k => sum_flipMass_xor p (x k)
    have h2 : ∀ k, ∑ b, flipMass p (!xor b (x k)) = 1 := fun k => by
      simpa [Bool.not_xor] using sum_flipMass_xor p (!x k)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Fintype.prod_sum (fun k b => flipMass p (xor b (x k))),
      ← Fintype.prod_sum (fun k b => flipMass p (!xor b (x k)))]
    simp only [h1, h2, Finset.prod_const_one, mul_one]
    exact ENNReal.inv_two_add_inv_two)

/-- **Law of the `L`-wise samples.** For a finite set `H` of hyperedges `e : Fin L → V` (the `L`
vertices of `e` in order), a rate `λ ≥ 0`, a per-vertex error rate `p ∈ [0, 1]` and labels `X`,
the product over `e ∈ H` (`Measure.pi`) of the laws `poissonSamples λ (lwiseSample p (X ∘ e))`,
carried to `SampleList (Fin L → Bool)` by `SampleList.mk`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 4.2, equations (13)–(14). -/
noncomputable def lwiseLaw {L : ℕ} (H : Finset (Fin L → V)) (lam : ℝ≥0) (p : unitInterval)
    (X : V → Bool) : Measure (H → SampleList (Fin L → Bool)) :=
  Measure.pi fun e =>
    ((poissonSamples lam (lwiseSample p (X ∘ e.1))).map SampleList.mk).toMeasure

/-- **Expected total number of `L`-wise samples.** `lwiseSampleSize H λ = λ |H|`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 4.2 with equation (1). -/
noncomputable def lwiseSampleSize {L : ℕ} (H : Finset (Fin L → V)) (lam : ℝ≥0) : ℝ :=
  lam * H.card

/-- **`L`-cliques of the ring.** The strictly increasing tuples `e : Fin L → Fin n` whose entries
are pairwise adjacent in `ringGraph n r`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 4.2, the hyperedges on `L` mutually connected vertices of `R_r`. -/
def ringCliques (n r L : ℕ) : Finset (Fin L → Fin n) :=
  Finset.univ.filter fun e =>
    (∀ a b : Fin L, a < b → e a < e b) ∧ ∀ a b : Fin L, a ≠ b → (ringGraph n r).Adj (e a) (e b)

/-- **Binomial mass.** `binomialMass k q i = C(k, i) q ^ i (1 - q) ^ (k - i)`, with natural
subtraction in the exponent (so `C(k, i) = 0` for `i > k`).

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 5, equation (15). -/
noncomputable def binomialMass (k : ℕ) (q : ℝ) (i : ℕ) : ℝ :=
  k.choose i * q ^ i * (1 - q) ^ (k - i)

/-- **First mixture law `P₀`.** On `Fin L` (the counts `0, …, L - 1`),
`lwiseP0 L p i = (1 - p) binomialMass (L - 1) p i + p binomialMass (L - 1) (1 - p) i`, the
mixture `(1 - p) Binomial(L - 1, p) + p Binomial(L - 1, 1 - p)`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 5, equation (15). -/
noncomputable def lwiseP0 (L : ℕ) (p : ℝ) (i : Fin L) : ℝ :=
  (1 - p) * binomialMass (L - 1) p i + p * binomialMass (L - 1) (1 - p) i

/-- **Second mixture law `P₁`.** On `Fin L` (the counts `0, …, L - 1`),
`lwiseP1 L p i = p binomialMass (L - 1) p i + (1 - p) binomialMass (L - 1) (1 - p) i`, the
mixture `p Binomial(L - 1, p) + (1 - p) Binomial(L - 1, 1 - p)`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 5, equation (15). -/
noncomputable def lwiseP1 (L : ℕ) (p : ℝ) (i : Fin L) : ℝ :=
  p * binomialMass (L - 1) p i + (1 - p) * binomialMass (L - 1) (1 - p) i

/-- **`L`-wise threshold.**
`lwiseThreshold n L p = n log n / (L (1 - exp (-D(P₀, P₁))))`, with `D(P₀, P₁)` the Chernoff
information `chernoffInformation (lwiseP0 L p) (lwiseP1 L p)`. Lean conventions:
`Real.log 0 = 0` and `x / 0 = 0`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 5. -/
noncomputable def lwiseThreshold (n L : ℕ) (p : ℝ) : ℝ :=
  n * Real.log n / (L * (1 - Real.exp (-chernoffInformation (lwiseP0 L p) (lwiseP1 L p))))

/-! ### Global flips -/

/-- **Pairwise samples do not see a global flip.** For a measurement graph `G` on a finite vertex
type, every rate `λ ≥ 0`, error rate `θ ∈ [0, 1]` and labelling `X`,
`pairwiseLaw G λ θ (flipLabels X) = pairwiseLaw G λ θ X`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.2. -/
theorem pairwiseLaw_flipLabels [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ≥0)
    (θ : unitInterval) (X : V → Bool) :
    pairwiseLaw G lam θ (flipLabels X) = pairwiseLaw G lam θ X := by
  simp only [pairwiseLaw, edgeParity_flipLabels]

/-- **An `L`-wise sample does not see a global flip.** For every per-vertex error rate
`p ∈ [0, 1]` and labels `x : Fin L → Bool`, `lwiseSample p (flipLabels x) = lwiseSample p x`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 4.2, equation (13). -/
theorem lwiseSample_flipLabels {L : ℕ} (p : unitInterval) (x : Fin L → Bool) :
    lwiseSample p (flipLabels x) = lwiseSample p x := by
  ext y
  simp only [lwiseSample, PMF.ofFintype_apply, flipLabels, Bool.xor_not, Bool.not_not]
  rw [add_comm]

/-- **`L`-wise samples do not see a global flip.** For a finite set `H` of hyperedges, every rate
`λ ≥ 0`, per-vertex error rate `p ∈ [0, 1]` and labelling `X`,
`lwiseLaw H λ p (flipLabels X) = lwiseLaw H λ p X`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 4.2, equation (13). -/
theorem lwiseLaw_flipLabels {L : ℕ} (H : Finset (Fin L → V)) (lam : ℝ≥0) (p : unitInterval)
    (X : V → Bool) : lwiseLaw H lam p (flipLabels X) = lwiseLaw H lam p X := by
  have h : ∀ e : Fin L → V, flipLabels X ∘ e = flipLabels (X ∘ e) := fun _ => rfl
  simp only [lwiseLaw, h, lwiseSample_flipLabels]

/-- **Error probability of a flipped labelling.** For laws with `law (flipLabels X) = law X` for
every labelling `X`, every estimator `ψ` and labelling `X`,
`errorProb law ψ (flipLabels X) = errorProb law ψ X`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.2. -/
theorem errorProb_flipLabels {Ω : Type*} [MeasurableSpace Ω] {law : (V → Bool) → Measure Ω}
    (hlaw : ∀ X, law (flipLabels X) = law X) (ψ : Ω → V → Bool) (X : V → Bool) :
    errorProb law ψ (flipLabels X) = errorProb law ψ X := by
  simp only [errorProb, hlaw, recoversUpToFlip_flipLabels]

/-! ### Probability measures and likelihoods -/

instance [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ≥0) (θ : unitInterval)
    (X : V → Bool) : IsProbabilityMeasure (pairwiseLaw G lam θ X) := by
  unfold pairwiseLaw
  infer_instance

instance {L : ℕ} (H : Finset (Fin L → V)) (lam : ℝ≥0) (p : unitInterval) (X : V → Bool) :
    IsProbabilityMeasure (lwiseLaw H lam p X) := by
  unfold lwiseLaw
  infer_instance

private theorem map_mk_apply (q : PMF (List α)) (s : SampleList α) :
    q.map SampleList.mk s = q s.toList := by
  rw [PMF.map_apply, tsum_eq_single s.toList]
  · exact ite_eq_left_of_eq_true _ _ (eq_true rfl)
  · intro l hl
    have hs : s ≠ SampleList.mk l := fun h => hl (by rw [h])
    exact ite_eq_right_of_eq_false _ _ (eq_false hs)

/-- **Likelihood of the pairwise samples.** For a measurement graph `G` on a finite vertex type,
a rate `λ ≥ 0`, an error rate `θ ∈ [0, 1]`, labels `X` and samples `y`, the probability of `y`
is the product over the edges `e` of the probabilities of the samples `(y e).toList` of each
edge under `poissonSamples λ (noisyBit θ (edgeParity X e))`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.1, equations (1)–(2). -/
theorem pairwiseLaw_singleton [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ≥0)
    (θ : unitInterval) (X : V → Bool) (y : G.edgeSet → SampleList Bool) :
    pairwiseLaw G lam θ X {y} =
      ∏ e : G.edgeSet, poissonSamples lam (noisyBit θ (edgeParity X e)) (y e).toList := by
  rw [pairwiseLaw, ← Set.univ_pi_singleton, Measure.pi_pi]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), map_mk_apply]

/-- **Probability of a list of independent samples.** For a law `μ` on `α`, a count `k` and a
list `l`, `iidList μ k l` is the product of the masses `μ a` of the entries of `l` when `l` has
length `k`, and `0` otherwise.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.1, samples independent given `N_{i,j}`. -/
theorem iidList_apply (μ : PMF α) (k : ℕ) (l : List α) :
    iidList μ k l = if l.length = k then (l.map μ).prod else 0 := by
  classical
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp [iidList, PMF.pure_apply]
    | cons a t => simp [iidList, PMF.pure_apply]
  | succ k ih =>
    rw [iidList, PMF.bind_apply]
    cases l with
    | nil => simp [PMF.map_apply]
    | cons b t =>
      have hinner : ∀ a, (PMF.map (List.cons a) (iidList μ k)) (b :: t) =
          if a = b then iidList μ k t else 0 := by
        intro a
        rw [PMF.map_apply]
        by_cases hab : a = b
        · subst hab
          rw [tsum_eq_single t]
          · simp
          · intro l' hl'
            simp [Ne.symm hl']
        · simp [hab, Ne.symm hab]
      rw [tsum_eq_single b (fun a ha => by simp [hinner, ha]), hinner, ih]
      by_cases ht : t.length = k <;> simp [ht]

/-- **Probability of the samples on one edge.** For a rate `λ ≥ 0`, a law `μ` on `α` and a list
`l` of length `|l|`, `poissonSamples λ μ l = ofReal (exp (-λ) λ ^ |l| / |l|!) * (l.map μ).prod`,
the Poisson mass of `|l|` times the product of the masses `μ a` of the entries `a` of `l`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.1, equations (1)–(2). -/
theorem poissonSamples_apply (lam : ℝ≥0) (μ : PMF α) (l : List α) :
    poissonSamples lam μ l =
      ENNReal.ofReal (Real.exp (-lam) * lam ^ l.length / (l.length)!) * (l.map μ).prod := by
  rw [poissonSamples, PMF.bind_apply, tsum_eq_single l.length]
  · rw [iidList_apply, ite_eq_left_of_eq_true _ _ (eq_self _), poissonPMF, Measure.toPMF_apply,
      poissonMeasure_singleton]
  · intro k hk
    rw [iidList_apply, ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hk)), mul_zero]

/-! ### Error probabilities -/

section ErrorBounds

variable {Ω : Type*} [MeasurableSpace Ω] {law : (V → Bool) → Measure Ω}

/-- **Error probabilities lie in `[0, 1]`.** For probability measures `law X`, every estimator
`ψ` and labelling `X`, `0 ≤ errorProb law ψ X ≤ 1`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.2. -/
theorem errorProb_mem_Icc [∀ X, IsProbabilityMeasure (law X)] (ψ : Ω → V → Bool)
    (X : V → Bool) : errorProb law ψ X ∈ Set.Icc 0 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-- **The worst case bounds every error probability.** For a finite vertex type, probability
measures `law X`, every estimator `ψ` and labelling `X`,
`errorProb law ψ X ≤ worstCaseError law ψ`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.2. -/
theorem errorProb_le_worstCaseError [Finite V] [∀ X, IsProbabilityMeasure (law X)]
    (ψ : Ω → V → Bool) (X : V → Bool) : errorProb law ψ X ≤ worstCaseError law ψ :=
  le_ciSup (Set.finite_range _).bddAbove X

/-- **Worst-case error probabilities lie in `[0, 1]`.** For a finite vertex type, probability
measures `law X` and every estimator `ψ`, `0 ≤ worstCaseError law ψ ≤ 1`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.2. -/
theorem worstCaseError_mem_Icc [Finite V] [∀ X, IsProbabilityMeasure (law X)] (ψ : Ω → V → Bool) :
    worstCaseError law ψ ∈ Set.Icc 0 1 :=
  ⟨(errorProb_mem_Icc ψ (fun _ => false)).1.trans (errorProb_le_worstCaseError ψ _),
    ciSup_le fun X => (errorProb_mem_Icc ψ X).2⟩

/-- **A constant guess succeeds at its own labelling.** For every family of laws and labelling
`X₀`, the estimator with constant output `X₀` has `errorProb law (fun _ => X₀) X₀ = 0`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.2. -/
theorem errorProb_const_self (X₀ : V → Bool) : errorProb law (fun _ => X₀) X₀ = 0 := by
  simp [errorProb, RecoversUpToFlip]

/-- **A constant guess has worst-case error one.** For probability measures `law X`, a finite
vertex type with two distinct vertices `i ≠ j`, and every labelling `X₀`, the estimator with
constant output `X₀` has `worstCaseError law (fun _ => X₀) = 1`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.2. -/
theorem worstCaseError_const [Finite V] [∀ X, IsProbabilityMeasure (law X)] {i j : V} (hij : i ≠ j)
    (X₀ : V → Bool) : worstCaseError law (fun _ => X₀) = 1 := by
  classical
  refine le_antisymm (worstCaseError_mem_Icc _).2 ?_
  set X : V → Bool := Function.update X₀ i (!X₀ i) with hX
  have hrec : ¬ RecoversUpToFlip X X₀ := by
    rintro (h | h)
    · have := congrFun h i
      simp [hX] at this
    · have := congrFun h j
      simp [hX, flipLabels, Function.update_of_ne hij.symm] at this
  have h1 : errorProb law (fun _ => X₀) X = 1 := by
    simp [errorProb, hrec]
  exact h1 ▸ errorProb_le_worstCaseError _ X

end ErrorBounds

/-! ### Thresholds -/

/-- **Closed form of the ring threshold.** For every `n` and `0 < θ < 1`,
`ringThreshold n θ = n log n / (2 (1 - 2 √(θ (1 - θ))))`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 1, equation (6), with equation (4). -/
theorem ringThreshold_eq (n : ℕ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ringThreshold n θ = n * Real.log n / (2 * (1 - 2 * √(θ * (1 - θ)))) := by
  rw [ringThreshold, exp_neg_bernoulliKL_half h0 h1]

/-- **Positivity of the ring threshold.** For `n ≥ 2` and `0 < θ < 1` with `θ ≠ 1/2`,
`0 < ringThreshold n θ`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 1, equation (6). -/
theorem ringThreshold_pos {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    (hne : θ ≠ 1 / 2) : 0 < ringThreshold n θ := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hexp : Real.exp (-bernoulliKL (1 / 2) θ) < 1 := by
    have := Real.exp_lt_exp.mpr (neg_lt_zero.mpr (bernoulliKL_half_pos h0 h1 hne))
    rwa [Real.exp_zero] at this
  unfold ringThreshold
  exact div_pos (mul_pos (by linarith) (Real.log_pos hn')) (by linarith)

/-! ### The disagreement laws `P₀` and `P₁` -/

private theorem binomialMass_symm (k i : ℕ) (hi : i ≤ k) (q : ℝ) :
    binomialMass k q (k - i) = binomialMass k (1 - q) i := by
  unfold binomialMass
  rw [Nat.choose_symm hi, Nat.sub_sub_self hi, sub_sub_cancel]
  ring

private theorem rev_val_eq {L : ℕ} (i : Fin L) : ((Fin.rev i : Fin L) : ℕ) = L - 1 - i := by
  rw [Fin.val_rev]
  omega

/-- **Reversal carries the first mixture law to the second.** For every `L`, real `p` and
`i : Fin L`, `lwiseP0 L p (Fin.rev i) = lwiseP1 L p i`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 5, equation (15). -/
theorem lwiseP0_rev {L : ℕ} (p : ℝ) (i : Fin L) : lwiseP0 L p (Fin.rev i) = lwiseP1 L p i := by
  have hi : (i : ℕ) ≤ L - 1 := by omega
  simp only [lwiseP0, lwiseP1, rev_val_eq, binomialMass_symm _ _ hi, sub_sub_cancel]
  ring

/-- **Reversal carries the second mixture law to the first.** For every `L`, real `p` and
`i : Fin L`, `lwiseP1 L p (Fin.rev i) = lwiseP0 L p i`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 5, equation (15). -/
theorem lwiseP1_rev {L : ℕ} (p : ℝ) (i : Fin L) : lwiseP1 L p (Fin.rev i) = lwiseP0 L p i := by
  rw [← lwiseP0_rev, Fin.rev_rev]

private theorem lwiseP0_eq {L : ℕ} (p : ℝ) (i : Fin L) :
    lwiseP0 L p i = (L - 1).choose i *
      (p ^ (i : ℕ) * (1 - p) ^ (L - i) + (1 - p) ^ (i : ℕ) * p ^ (L - i)) := by
  have h : L - i = L - 1 - i + 1 := by omega
  rw [lwiseP0, binomialMass, binomialMass, sub_sub_cancel, h, pow_succ, pow_succ]
  ring

private theorem lwiseP1_eq {L : ℕ} (p : ℝ) (i : Fin L) :
    lwiseP1 L p i = (L - 1).choose i *
      (p ^ ((i : ℕ) + 1) * (1 - p) ^ (L - i - 1) + (1 - p) ^ ((i : ℕ) + 1) * p ^ (L - i - 1)) := by
  have h : L - i - 1 = L - 1 - i := by omega
  rw [lwiseP1, binomialMass, binomialMass, sub_sub_cancel, h, pow_succ, pow_succ]
  ring

private theorem lwiseP0_pos {L : ℕ} {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (i : Fin L) :
    0 < lwiseP0 L p i := by
  have hc : (0 : ℝ) < (L - 1).choose i := by
    exact_mod_cast Nat.choose_pos (by omega)
  rw [lwiseP0_eq]
  have : 0 < 1 - p := by linarith
  positivity

private theorem lwiseP1_pos {L : ℕ} {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (i : Fin L) :
    0 < lwiseP1 L p i := by
  rw [← lwiseP0_rev]
  exact lwiseP0_pos h0 h1 _

/-- **Closed form of the Chernoff information of `P₀` and `P₁`.** For `L ≥ 1` and
`0 < p < 1`, `chernoffInformation (lwiseP0 L p) (lwiseP1 L p)` equals
`-log (∑ i, C(L - 1, i) √(A i * B i))`, the sum over `i = 0, …, L - 1`, where
`A i = p ^ i (1 - p) ^ (L - i) + (1 - p) ^ i p ^ (L - i)` and
`B i = p ^ (i + 1) (1 - p) ^ (L - i - 1) + (1 - p) ^ (i + 1) p ^ (L - i - 1)`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 5, equation (16). -/
theorem chernoffInformation_lwiseP0_lwiseP1 {L : ℕ} (hL : 1 ≤ L) {p : ℝ} (h0 : 0 < p)
    (h1 : p < 1) :
    chernoffInformation (lwiseP0 L p) (lwiseP1 L p) =
      -Real.log (∑ i : Fin L, (L - 1).choose i *
        √((p ^ (i : ℕ) * (1 - p) ^ (L - i) + (1 - p) ^ (i : ℕ) * p ^ (L - i)) *
          (p ^ ((i : ℕ) + 1) * (1 - p) ^ (L - i - 1) +
            (1 - p) ^ ((i : ℕ) + 1) * p ^ (L - i - 1)))) := by
  have hB : 0 < bhattacharyyaCoeff (lwiseP0 L p) (lwiseP1 L p) := by
    have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    exact Finset.sum_pos (fun i _ => Real.sqrt_pos.mpr
      (mul_pos (lwiseP0_pos h0 h1 i) (lwiseP1_pos h0 h1 i))) Finset.univ_nonempty
  rw [chernoffInformation_eq_of_swap (fun i => (lwiseP0_pos h0 h1 i).le)
    (fun i => (lwiseP1_pos h0 h1 i).le) Fin.revPerm (fun i => lwiseP0_rev p i)
    (fun i => lwiseP1_rev p i) hB]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lwiseP0_eq, lwiseP1_eq, mul_mul_mul_comm, Real.sqrt_mul (mul_self_nonneg _),
    Real.sqrt_mul_self (Nat.cast_nonneg _)]

/-- **Pairs: `P₀` and `P₁` give the divergence from one half.** For `0 < p < 1`,
`chernoffInformation (lwiseP0 2 p) (lwiseP1 2 p) = bernoulliKL (1/2) θ` with
`θ = 2 p (1 - p)`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 5 (the case `L = 2`) and Section 4.2, `θ = 2 p (1 - p)`. -/
theorem chernoffInformation_lwiseP0_lwiseP1_two {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    chernoffInformation (lwiseP0 2 p) (lwiseP1 2 p) = bernoulliKL (1 / 2) (2 * p * (1 - p)) := by
  have hB : 0 < bhattacharyyaCoeff (lwiseP0 2 p) (lwiseP1 2 p) :=
    Finset.sum_pos (fun i _ => Real.sqrt_pos.mpr
      (mul_pos (lwiseP0_pos h0 h1 i) (lwiseP1_pos h0 h1 i))) Finset.univ_nonempty
  have hθ0 : 0 < 2 * p * (1 - p) := by have : 0 < 1 - p := by linarith
                                       positivity
  have hθ1 : 2 * p * (1 - p) < 1 := by nlinarith [sq_nonneg (2 * p - 1)]
  rw [chernoffInformation_eq_of_swap (fun i => (lwiseP0_pos h0 h1 i).le)
    (fun i => (lwiseP1_pos h0 h1 i).le) Fin.revPerm (fun i => lwiseP0_rev p i)
    (fun i => lwiseP1_rev p i) hB, bernoulliKL_half_eq hθ0 hθ1]
  congr 2
  simp only [bhattacharyyaCoeff, Fin.sum_univ_two, lwiseP0, lwiseP1, binomialMass, Fin.val_zero,
    Fin.val_one]
  norm_num
  rw [show (2 * p * (1 - p)) * (1 - 2 * p * (1 - p)) = ((1 - p) ^ 2 + p ^ 2) * (2 * p * (1 - p))
    by ring]
  ring_nf

/-- **Pairs: the `L`-wise threshold is the ring threshold.** For every `n` and `0 < p < 1`,
`lwiseThreshold n 2 p = ringThreshold n (2 p (1 - p))`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 5 (the case `L = 2`) and Theorem 1, equation (6). -/
theorem lwiseThreshold_two (n : ℕ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    lwiseThreshold n 2 p = ringThreshold n (2 * p * (1 - p)) := by
  rw [lwiseThreshold, ringThreshold, chernoffInformation_lwiseP0_lwiseP1_two h0 h1]
  norm_num

end Domains.Biology.ComputationalBiology.CommunityRecoveryLocality

end
