/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Logic.Relation
public import Mathlib.Order.Sigma
public import Mathlib.Probability.Distributions.Binomial
public import MathlibExt.Probability.BranchingProcess.MultitypeGaltonWatson
public import MathlibExt.Probability.Networks.RandomGraph

@[expose] public section

namespace WantedExt.Biology.MultiCommunityGiantComponentWanted

open Finset Filter Topology MeasureTheory
open scoped ENNReal

/-- The vertices of a population with community sizes `s`: the disjoint union of the
communities, so vertex `(i, j)` is the `j`-th member of community `i`, ordered community by
community. -/
abbrev Vertex (r : ℕ) (s : Fin r → ℕ) : Type := Σₗ i : Fin r, Fin (s i)

/-- The edge probability `p i j = Λ i j / √(s i * s j)` between a member of community
`i` and a member of community `j`; it is a probability when `0 ≤ Λ i j ≤ √(s i * s j)`. -/
noncomputable def edgeProb {r : ℕ} (s : Fin r → ℕ) (Λ : Matrix (Fin r) (Fin r) ℝ)
    (i j : Fin r) : ℝ :=
  Λ i j / Real.sqrt ((s i : ℝ) * (s j : ℝ))

/-- The mean-offspring matrix `M i j = Λ i j * √(s j / s i)`: the mean number of type-`j`
children of a type-`i` individual in the multitype branching process whose offspring of type
`j` is `Bin(s j, p i j)`. -/
noncomputable def meanMatrix {r : ℕ} (s : Fin r → ℕ) (Λ : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  fun i j => Λ i j * Real.sqrt ((s j : ℝ) / (s i : ℝ))

/-- The spectral radius `ρ(M)`: the largest modulus of a complex eigenvalue, via the
Banach-algebra spectrum of `M` over `ℂ`. For the mean-offspring matrix, whose eigenvalues are
real, this is the Perron–Frobenius eigenvalue. -/
noncomputable def spectralRadiusMat {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) : ℝ≥0∞ :=
  spectralRadius ℂ (M.map (algebraMap ℝ ℂ))

open Classical in
/-- The probability of an event (a set of graphs) in the multi-community random contact
graph: the total weight of the graphs satisfying it, each graph weighted by independent edges
of probability `p i j` between communities `i` and `j` (`sbmEdgeWeight`). It is a probability
when `0 ≤ Λ i j ≤ √(s i * s j)` for all `i` and `j`. -/
noncomputable def graphProb {r : ℕ} (s : Fin r → ℕ) (Λ : Matrix (Fin r) (Fin r) ℝ)
    (event : SimpleGraph (Vertex r s) → Prop) : ℝ :=
  ∑ G ∈ univ.filter event,
    MathlibExt.Probability.Networks.sbmEdgeWeight (edgeProb s Λ) (fun v => (ofLex v).1) G

/-- The offspring laws of the multitype Galton–Watson process `GW(n, P, e_i)`: a type-`i`
individual has independent `Bin(s j, p i j)` children of each type `j`, with `p i j` clamped
to `[0, 1]`. -/
noncomputable def offspringLaw {r : ℕ} (s : Fin r → ℕ) (Λ : Matrix (Fin r) (Fin r) ℝ)
    (i : Fin r) : Measure (Fin r → ℕ) :=
  Measure.pi fun j =>
    ProbabilityTheory.binomial (s j) (Set.projIcc 0 1 zero_le_one (edgeProb s Λ i j))

/-- The interaction pattern `Λ` is connected: any two communities are joined by a
path of pairs with nonzero `Λ` entry. With `Λ ≥ 0` this is the source's
connectedness (an edge exactly when `λ i j > 0`); self-pairs do not affect it. -/
def IsConnectedPattern {r : ℕ} (Λ : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun i j => Λ i j ≠ 0) i j

/-- **Giant component of multi-community random contact graphs** (Minzer, Oz, Safra
and Wainstain, Theorem 1.1). Fix the number `r ≥ 1` of communities, the balance `A`
and the margin `ε > 0`. For any sequence of community sizes `s m` and symmetric
interaction matrices `Λ m` whose total population tends to infinity, with
`A`-balanced sizes (`s i ≤ A * s j`), `ε`-separated entries (each `0` or in
`[ε, 1/ε]`) and a connected pattern, the random contact graph undergoes a phase
transition in `ρ(M)`: if `ρ(M) ≤ 1 - ε` throughout, then with probability tending
to one every connected component has size at most `δ n` for every `δ > 0`
(`o(n)`, no large outbreak); if `ρ(M) ≥ 1 + ε` throughout, then the survival
probabilities `α m i = 1 - q m i` are all strictly positive, where `q m i` is the
extinction probability of the multitype Galton–Watson process `GW(n, P, e_i)` with
independent `Bin(s j, p i j)` offspring of each type `j`, and with probability tending to
one there is a component `C` meeting each community `i` in `α i * n i ± δ n` vertices for
every `δ > 0`, while every component outside `C` has size at most `(log n)^K` for some fixed
`K`.

The sequential form above is the source's `∃ N, ∀ n ≥ N` uniformity claim with the
`1 - o(1)` probabilities and `o(n)` sizes unfolded as limits; the balance `A : ℕ`,
the `ε`-separation and the connected pattern are the source's Definitions 2.1–2.3.
The source states the supercritical case with `ρ(M) > 1 + ε`; the `ε`-margin makes
the page's `≥` form equivalent in content. Positivity of the sizes and `p i j ≤ 1`
are consequences of "large `n`" made explicit so the model is well defined. The
source's Theorem 2.8 characterizes the extinction vector as the least fixed point in
`[0, 1]^r` of the offspring generating function (`isLeast_extinctionProb`).

Source: D. Minzer, Y. Oz, M. Safra and L. Wainstain, "Pandemic Spread in
Communities via Random Graphs", arXiv:2101.05354 (2021), Section 1 (model and
Theorem 1.1) and Theorem 2.8, https://doi.org/10.48550/arXiv.2101.05354. -/
theorem_wanted giant_component_dichotomy
    (r : ℕ) (hr : 0 < r) (A : ℕ) (ε : ℝ) (hε : 0 < ε)
    (s : ℕ → Fin r → ℕ) (Λ : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hpos : ∀ m i, 0 < s m i)
    (hbal : ∀ m i j, s m i ≤ A * s m j)
    (hsymm : ∀ m i j, Λ m j i = Λ m i j)
    (hnonneg : ∀ m i j, 0 ≤ Λ m i j)
    (hsep : ∀ m i j, Λ m i j = 0 ∨ Λ m i j ∈ Set.Icc ε (1 / ε))
    (hconn : ∀ m, IsConnectedPattern (Λ m))
    (hprob : ∀ m i j, edgeProb (s m) (Λ m) i j ≤ 1)
    (hN : Tendsto (fun m => ∑ i, s m i) atTop atTop) :
    ((∀ m, spectralRadiusMat (meanMatrix (s m) (Λ m)) ≤ ENNReal.ofReal (1 - ε)) →
      ∀ δ > 0, Tendsto (fun m => graphProb (s m) (Λ m) fun G =>
        ∀ v : Vertex r (s m),
          ((G.connectedComponentMk v).supp.ncard : ℝ) ≤ δ * ((∑ i, s m i : ℕ) : ℝ))
        atTop (𝓝 1))
    ∧
    ((∀ m, ENNReal.ofReal (1 + ε) ≤ spectralRadiusMat (meanMatrix (s m) (Λ m))) →
      ∃ K : ℕ,
        (∀ m i, 0 < 1 - MathlibExt.Probability.MultitypeGaltonWatson.extinctionProb
          (offspringLaw (s m) (Λ m)) i) ∧
        ∀ δ > 0, Tendsto (fun m => graphProb (s m) (Λ m) fun G =>
          ∃ C : G.ConnectedComponent,
            (∀ i, |((C.supp ∩ {w | (ofLex w).1 = i}).ncard : ℝ) -
              (1 - MathlibExt.Probability.MultitypeGaltonWatson.extinctionProb
                (offspringLaw (s m) (Λ m)) i) * (s m i : ℝ)| ≤
                δ * ((∑ i, s m i : ℕ) : ℝ)) ∧
            ∀ v : Vertex r (s m), G.connectedComponentMk v ≠ C →
              ((G.connectedComponentMk v).supp.ncard : ℝ) ≤
                Real.log ((∑ i, s m i : ℕ) : ℝ) ^ K)
          atTop (𝓝 1))

end WantedExt.Biology.MultiCommunityGiantComponentWanted
