/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

/-!
# Fitness and RNA sequence landscapes

Formal target statements for three results on combinatory fitness landscapes over sequence
spaces:

1. **Neutral network connectivity threshold** (Reidys 1997; Reidys, Stadler and Schuster 1997):
   the random subgraph of the generalized Hamming graph `Q_κ^n` induced by keeping each sequence
   independently with probability `p` is, with probability tending to `1` as `n → ∞`, dense and
   connected when `p > λ*(κ) = 1 - κ ^ (-1 / (κ - 1))`; when `p < λ*(κ)` the probabilities that
   it is connected and that it is dense both tend to `0`. Reidys, Stadler and Schuster apply the
   threshold to neutral networks of RNA secondary structures with `κ = 4` at unpaired positions
   and `κ = 6` at base pairs.
2. **NK landscapes** (Kauffman and Levin 1987; Weinberger 1991): the fitness correlation between
   genotypes at Hamming distance `d` averages to `∏_{j < d} (1 - (K + 1) / (N - j))`; for `K = 0`
   there is almost surely a single strict local maximum, which is the global maximum; for
   `K = N - 1` the expected number of strict local maxima is `2 ^ N / (N + 1)`.
3. **Elementary landscapes** (Stadler 1996; Reidys and Stadler 2002): on a `D`-regular graph a
   nonconstant landscape satisfies Grover's wave equation `Δ f = λ (f - f̄)` if and only if its
   random-walk autocorrelation is `(1 - λ / D) ^ s`; on a connected regular graph every landscape
   is its mean plus orthogonal Laplacian eigencomponents whose amplitude spectrum determines the
   random-walk autocorrelation; and the Laplacian of `Q_κ^n` has the eigenvalues `κ p`, for
   `p = 0, …, n`, with multiplicities `C(n, p) (κ - 1) ^ p` (the interaction orders of the
   Walsh–Krawtchouk expansion).

Sources:
- C. Reidys, *Random induced subgraphs of generalized n-cubes*, Advances in Applied Probability
  29 (1997), 326–342.
- C. Reidys, P. F. Stadler and P. Schuster, *Generic properties of combinatory maps: neutral
  networks of RNA secondary structures*, Bulletin of Mathematical Biology 59 (1997), 339–397.
- S. A. Kauffman and S. Levin, *Towards a general theory of adaptive walks on rugged
  landscapes*, Journal of Theoretical Biology 128 (1987), 11–45.
- E. D. Weinberger, *Local properties of Kauffman's N-k model: a tunably rugged energy
  landscape*, Physical Review A 44 (1991), 6399–6413.
- L. K. Grover, *Local search and the local structure of NP-complete problems*, Operations
  Research Letters 12 (1992), 235–243.
- P. F. Stadler, *Landscapes and their correlation functions*, Journal of Mathematical Chemistry
  20 (1996), 1–45.
- C. M. Reidys and P. F. Stadler, *Combinatorial landscapes*, SIAM Review 44 (2002), 3–54.
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory

namespace WantedExt.Biology.FitnessRnaSequenceLandscapesWanted

/-! ## Neutral networks in generalized Hamming graphs -/

/-- The generalized Hamming graph `Q_κ^n`: its vertices are the sequences `x : Fin n → Fin κ` of
length `n` over an alphabet of `κ` letters, and two sequences are adjacent exactly when their
Hamming distance is `1`, that is, when they differ by a single point mutation. -/
abbrev hammingGraph (κ n : ℕ) : SimpleGraph (Fin n → Fin κ) :=
  SimpleGraph.fromRel fun x y => hammingDist x y = 1

/-- The probability that a random vertex set satisfies `P` when each vertex of the finite type
`V` is retained independently with probability `p` (Bernoulli site percolation): the sum of
`p ^ |S| * (1 - p) ^ (|V| - |S|)` over the vertex sets `S` satisfying `P`. -/
noncomputable def siteRetentionProb {V : Type*} [Fintype V] (p : ℝ) (P : Finset V → Prop) :
    ℝ := by
  classical
  exact ∑ S : Finset V, if P S then p ^ S.card * (1 - p) ^ (Fintype.card V - S.card) else 0

/-- A vertex set `S` is dense in the graph `G` when every vertex of `G` lies in `S` or is
adjacent to a vertex of `S`; in a Hamming graph, every sequence is then at most one point
mutation away from `S`. -/
def IsDenseIn {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, v ∈ S ∨ ∃ w ∈ S, G.Adj v w

/-- The critical neutrality `λ*(κ) = 1 - κ ^ (-1 / (κ - 1))` of the generalized Hamming graph
over an alphabet of size `κ` (Reidys 1997; Reidys, Stadler and Schuster 1997). -/
noncomputable def criticalNeutrality (κ : ℕ) : ℝ :=
  1 - (κ : ℝ) ^ (-(1 / ((κ : ℝ) - 1)))

/-- **Reidys–Stadler–Schuster neutral network threshold** (Reidys 1997; Reidys, Stadler and
Schuster 1997). Fix an alphabet size `κ ≥ 2` and a retention probability `0 < p < 1`. For each
sequence length `n`, let `S` be a random set of sequences in `Fin n → Fin κ` that contains each
sequence independently with probability `p` (probabilities computed by `siteRetentionProb p`),
and let the neutral network `Γₙ` be the subgraph of `hammingGraph κ n` induced by `S`. Let
`λ* = criticalNeutrality κ`.

1. If `λ* < p`, the probability that `S` is dense in `hammingGraph κ n` and `Γₙ` is connected
   tends to `1` as `n → ∞`.
2. If `p < λ*`, the probability that `Γₙ` is connected tends to `0` as `n → ∞`, and the
   probability that `S` is dense in `hammingGraph κ n` tends to `0` as `n → ∞`. -/
theorem_wanted neutral_network_connectivity_threshold
    (κ : ℕ) (hκ : 2 ≤ κ) (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1) :
    (criticalNeutrality κ < p →
      Tendsto (fun n : ℕ => siteRetentionProb p fun S : Finset (Fin n → Fin κ) =>
          IsDenseIn (hammingGraph κ n) S ∧
            ((hammingGraph κ n).induce (S : Set (Fin n → Fin κ))).Connected)
        atTop (𝓝 1)) ∧
    (p < criticalNeutrality κ →
      Tendsto (fun n : ℕ => siteRetentionProb p fun S : Finset (Fin n → Fin κ) =>
          ((hammingGraph κ n).induce (S : Set (Fin n → Fin κ))).Connected)
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => siteRetentionProb p fun S : Finset (Fin n → Fin κ) =>
          IsDenseIn (hammingGraph κ n) S)
        atTop (𝓝 0))

/-! ## NK fitness landscapes -/

/-- The fitness `F(x) = (1 / N) * ∑ᵢ f ⟨i, x|_{nbhd i}⟩` of the binary genotype
`x : Fin N → Bool` in an `NK` landscape with interaction neighborhoods `nbhd i` and fitness
tables `f`: locus `i` contributes the entry of its table indexed by the restriction of `x` to the
neighborhood `nbhd i`. -/
noncomputable def nkFitness {N : ℕ} (nbhd : Fin N → Finset (Fin N))
    (f : (Σ i : Fin N, nbhd i → Bool) → ℝ) (x : Fin N → Bool) : ℝ :=
  (∑ i, f ⟨i, fun j => x j.1⟩) / N

/-- A genotype `x` is a strict local maximum of a fitness function `F` on the binary hypercube
when every one-mutant neighbor `y` (at Hamming distance `1` from `x`) has strictly lower
fitness. -/
def IsHypercubeLocalMax {N : ℕ} (F : (Fin N → Bool) → ℝ) (x : Fin N → Bool) : Prop :=
  ∀ y, hammingDist x y = 1 → F y < F x

/-- **Weinberger's NK autocorrelation formula** (Weinberger 1991). Let `N ≥ 1`, and let every
locus `i` read a neighborhood `nbhd i` of exactly `K + 1` loci. Let the fitness table entries
`f a`, indexed by `a = ⟨i, u⟩` with `u` an assignment of alleles to `nbhd i`, be independent,
identically distributed real random variables of positive variance on a probability space
`(Ω, μ)`, and let `F x ω = nkFitness nbhd (fun a => f a ω) x`. Then:

1. For all genotypes `x` and `y`, the ratio `Cov(F x, F y) / Var(F x)` equals the fraction of
   loci `i` such that `x` and `y` agree on all of `nbhd i`.
2. For every `d ≤ N`, the mean of this ratio over the `2 ^ N * N.choose d` ordered pairs
   `(x, y)` at Hamming distance `d` is `ρ(d) = ∏_{j < d} (1 - (K + 1) / (N - j))`. -/
theorem_wanted nk_landscape_autocorrelation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N K : ℕ) (hN : 0 < N) (nbhd : Fin N → Finset (Fin N))
    (hcard : ∀ i, (nbhd i).card = K + 1)
    (f : (Σ i : Fin N, nbhd i → Bool) → Ω → ℝ) (hind : iIndepFun f μ)
    (hident : ∀ a b, IdentDistrib (f a) (f b) μ μ) (hvar : ∀ a, 0 < variance (f a) μ) :
    let F : (Fin N → Bool) → Ω → ℝ := fun x ω => nkFitness nbhd (fun a => f a ω) x
    (∀ x y : Fin N → Bool,
      covariance (F x) (F y) μ / variance (F x) μ =
        ((Finset.univ.filter fun i => ∀ j ∈ nbhd i, x j = y j).card : ℝ) / N) ∧
    ∀ d ≤ N,
      (∑ x, ∑ y ∈ Finset.univ.filter (fun y => hammingDist x y = d),
          covariance (F x) (F y) μ / variance (F x) μ) / ((2 : ℝ) ^ N * N.choose d) =
        ∏ j ∈ Finset.range d, (1 - ((K : ℝ) + 1) / ((N : ℝ) - j))

/-- **Additive NK landscapes have a single peak** (Weinberger 1991). Let every locus `i` read
only itself (`nbhd i = {i}`, the case `K = 0`), and let the fitness table entries `f a` be
independent, measurable real random variables on a probability space `(Ω, μ)` without atoms
(`μ {ω | f a ω = c} = 0` for every real `c`). Then almost surely there is a genotype `x` whose
fitness is strictly greater than that of every other genotype, and every strict local maximum of
the fitness on the hypercube equals `x`. -/
theorem_wanted nk_landscape_additive_unique_optimum
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ) (nbhd : Fin N → Finset (Fin N)) (hnbhd : ∀ i, nbhd i = {i})
    (f : (Σ i : Fin N, nbhd i → Bool) → Ω → ℝ) (hmeas : ∀ a, Measurable (f a))
    (hind : iIndepFun f μ) (hatom : ∀ a (c : ℝ), μ {ω | f a ω = c} = 0) :
    ∀ᵐ ω ∂μ, ∃ x : Fin N → Bool,
      (∀ y, y ≠ x → nkFitness nbhd (fun a => f a ω) y < nkFitness nbhd (fun a => f a ω) x) ∧
      ∀ z, IsHypercubeLocalMax (nkFitness nbhd fun a => f a ω) z → z = x

/-- **Kauffman–Levin count of local maxima in the house-of-cards landscape** (Kauffman and Levin
1987). Let every locus read all `N` loci (`nbhd i = Finset.univ`, the case `K = N - 1`), and let
the fitness table entries `f a` be independent, identically distributed real random variables
on a probability space `(Ω, μ)` without atoms (`μ {ω | f a ω = c} = 0` for every real `c`).
Then the expected number of strict local maxima of the fitness on the hypercube is
`2 ^ N / (N + 1)`. -/
theorem_wanted nk_landscape_house_of_cards_local_maxima
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ) (nbhd : Fin N → Finset (Fin N)) (hnbhd : ∀ i, nbhd i = Finset.univ)
    (f : (Σ i : Fin N, nbhd i → Bool) → Ω → ℝ) (hind : iIndepFun f μ)
    (hident : ∀ a b, IdentDistrib (f a) (f b) μ μ)
    (hatom : ∀ a (c : ℝ), μ {ω | f a ω = c} = 0) :
    ∫ ω, (Nat.card {x // IsHypercubeLocalMax (nkFitness nbhd fun a => f a ω) x} : ℝ) ∂μ =
      (2 : ℝ) ^ N / (N + 1)

/-! ## Elementary landscapes and the graph Laplacian -/

/-- The mean `f̄ = (1 / |V|) * ∑ₓ f x` of a landscape `f` on a finite vertex type `V`. -/
noncomputable def landscapeMean {V : Type*} [Fintype V] (f : V → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card V

/-- A landscape `f` on the vertices of `G` is elementary with eigenvalue `eig` when it satisfies
Grover's wave equation `Δ f = eig • (f - f̄)`, where `Δ = G.lapMatrix ℝ` is the graph Laplacian
(degree matrix minus adjacency matrix) and `f̄ = landscapeMean f`. -/
def IsElementaryLandscape {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℝ) (eig : ℝ) : Prop :=
  (G.lapMatrix ℝ).mulVec f = eig • (f - fun _ => landscapeMean f)

/-- The random-walk autocorrelation function of a landscape `f` on a `D`-regular graph `G`:
`r(s) = ((f - f̄) ⬝ᵥ A ^ s (f - f̄)) / (D ^ s * ((f - f̄) ⬝ᵥ (f - f̄)))`, where
`A = G.adjMatrix ℝ` and `f̄ = landscapeMean f`. On a `D`-regular graph `(A ^ s) x y / D ^ s` is
the `s`-step transition probability of the simple random walk and the uniform distribution is
stationary, so `r(s)` is the correlation between `f (xₜ)` and `f (xₜ₊ₛ)` along a stationary
simple random walk `(xₜ)`. -/
noncomputable def randomWalkAutocorrelation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (f : V → ℝ) (s : ℕ) : ℝ :=
  let g : V → ℝ := f - (fun _ => landscapeMean f)
  g ⬝ᵥ (G.adjMatrix ℝ ^ s).mulVec g / ((D : ℝ) ^ s * (g ⬝ᵥ g))

/-- **Stadler's characterization of elementary landscapes** (Stadler 1996). Let `G` be a finite
`D`-regular graph with `D > 0`, and let `f` be a nonconstant landscape on its vertices. Then `f`
satisfies Grover's wave equation with eigenvalue `eig` (`IsElementaryLandscape G f eig`) if and
only if its random-walk autocorrelation is the pure exponential `r(s) = (1 - eig / D) ^ s` for
every `s : ℕ`. -/
theorem_wanted elementary_landscape_iff_exponential_autocorrelation
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (hD : 0 < D) (hreg : G.IsRegularOfDegree D) (f : V → ℝ) (hf : ∃ x y, f x ≠ f y)
    (eig : ℝ) :
    IsElementaryLandscape G f eig ↔
      ∀ s : ℕ, randomWalkAutocorrelation G D f s = (1 - eig / D) ^ s

/-- **Elementary decomposition and amplitude spectrum** (Stadler 1996; Reidys and Stadler 2002).
Let `G` be a finite connected `D`-regular graph and `f` a landscape on its vertices. There are a
finite set `Λ` of real numbers and, for each `eig ∈ Λ`, a vector `g eig` such that:

1. each `eig ∈ Λ` is positive and `g eig` is a nonzero eigenvector of the Laplacian
   `G.lapMatrix ℝ` with eigenvalue `eig` (an elementary component of `f`);
2. components with distinct eigenvalues are orthogonal;
3. `f = f̄ + ∑_{eig ∈ Λ} g eig`, where `f̄ = landscapeMean f`;
4. for every `s : ℕ`, the random-walk autocorrelation is
   `r(s) = ∑_{eig ∈ Λ} B eig * (1 - eig / D) ^ s`, where the amplitude spectrum is
   `B eig = (g eig ⬝ᵥ g eig) / ((f - f̄) ⬝ᵥ (f - f̄))`. -/
theorem_wanted landscape_elementary_decomposition
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (hreg : G.IsRegularOfDegree D) (hconn : G.Connected) (f : V → ℝ) :
    ∃ (Λ : Finset ℝ) (g : ℝ → V → ℝ),
      (∀ eig ∈ Λ, 0 < eig ∧ g eig ≠ 0 ∧ (G.lapMatrix ℝ).mulVec (g eig) = eig • g eig) ∧
      (∀ eig₁ ∈ Λ, ∀ eig₂ ∈ Λ, eig₁ ≠ eig₂ → g eig₁ ⬝ᵥ g eig₂ = 0) ∧
      f = (fun _ => landscapeMean f) + (∑ eig ∈ Λ, g eig) ∧
      ∀ s : ℕ, randomWalkAutocorrelation G D f s =
        ∑ eig ∈ Λ, (g eig ⬝ᵥ g eig) /
          ((f - fun _ => landscapeMean f) ⬝ᵥ (f - fun _ => landscapeMean f)) *
            (1 - eig / D) ^ s

/-- **Laplacian spectrum of the generalized Hamming graph** (Stadler 1996; Reidys and Stadler
2002). For an alphabet size `κ ≥ 1` and a sequence length `n`, the Laplacian of
`hammingGraph κ n`, acting on functions `(Fin n → Fin κ) → ℝ`, has for each `p ≤ n` an
eigenspace for the eigenvalue `κ * p` of dimension `n.choose p * (κ - 1) ^ p`, and has no other
real eigenvalue. -/
theorem_wanted hamming_graph_laplacian_eigenspaces (κ n : ℕ) (hκ : 0 < κ) :
    (∀ p ≤ n, Module.finrank ℝ (Module.End.eigenspace
        (Matrix.toLin' ((hammingGraph κ n).lapMatrix ℝ)) ((κ : ℝ) * p)) =
          n.choose p * (κ - 1) ^ p) ∧
    ∀ eig : ℝ, (∀ p ≤ n, eig ≠ (κ : ℝ) * p) →
      Module.End.eigenspace (Matrix.toLin' ((hammingGraph κ n).lapMatrix ℝ)) eig = ⊥

end WantedExt.Biology.FitnessRnaSequenceLandscapesWanted
