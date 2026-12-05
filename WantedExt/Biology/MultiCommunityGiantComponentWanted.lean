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
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Logic.Relation

@[expose] public section

namespace WantedExt.Biology.MultiCommunityGiantComponentWanted

open Finset Filter Topology
open scoped ENNReal

/-- The vertices of a population with community sizes `s`: the disjoint union of the
communities, so vertex `(i, j)` is the `j`-th member of community `i`. -/
abbrev Vertex (r : ℕ) (s : Fin r → ℕ) : Type := Σ i : Fin r, Fin (s i)

/-- The community (type) of a vertex. -/
def community {r : ℕ} {s : Fin r → ℕ} (v : Vertex r s) : Fin r := v.1

/-- The total population `n = ∑ i, s i`. -/
def totalPop {r : ℕ} (s : Fin r → ℕ) : ℕ := ∑ i, s i

/-- A vertex numbering with consecutive blocks per community: community `i` occupies the
interval `[∑ k < i, s k, ∑ k ≤ i, s k)`. It is injective, so each unordered pair of
distinct vertices appears exactly once in `edgeSlots`. -/
def vertexIndex {r : ℕ} (s : Fin r → ℕ) (v : Vertex r s) : ℕ :=
  (∑ k ∈ univ.filter (fun k => k < v.1), s k) + v.2.val

/-- The edge probability `p i j = Λ i j / √(s i * s j)` between a member of community
`i` and a member of community `j`. -/
noncomputable def edgeProb {r : ℕ} (s : Fin r → ℕ) (Λ : Matrix (Fin r) (Fin r) ℝ)
    (i j : Fin r) : ℝ :=
  Λ i j / Real.sqrt ((s i : ℝ) * (s j : ℝ))

/-- The mean-offspring matrix `M i j = Λ i j * √(s j / s i)`: the mean number of
type-`j` neighbours of one type-`i` vertex. -/
noncomputable def meanMatrix {r : ℕ} (s : Fin r → ℕ) (Λ : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  fun i j => Λ i j * Real.sqrt ((s j : ℝ) / (s i : ℝ))

/-- The spectral radius `ρ(M)`: the largest modulus of a complex eigenvalue, via the
Banach-algebra spectrum of `M` over `ℂ` (the repo's `NextGenerationMatrix.R0` idiom).
For the mean-offspring matrix, whose eigenvalues are real, this is the
Perron–Frobenius eigenvalue. -/
noncomputable def spectralRadiusMat {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) : ℝ≥0∞ :=
  spectralRadius ℂ (M.map (algebraMap ℝ ℂ))

/-- The potential edges: every unordered pair of distinct vertices, listed once with
the lower-numbered endpoint first. -/
def edgeSlots {r : ℕ} (s : Fin r → ℕ) : Finset (Vertex r s × Vertex r s) :=
  univ.filter (fun p => vertexIndex s p.1 < vertexIndex s p.2)

/-- The probability weight of the edge set `E`: the product over the potential edges
of `p` for present edges and `1 - p` for absent ones (independent edges). -/
noncomputable def edgeSetWeight {r : ℕ} (s : Fin r → ℕ) (Λ : Matrix (Fin r) (Fin r) ℝ)
    (E : Finset (Vertex r s × Vertex r s)) : ℝ :=
  ∏ e ∈ edgeSlots s, (if e ∈ E then edgeProb s Λ (community e.1) (community e.2)
    else 1 - edgeProb s Λ (community e.1) (community e.2))

/-- Adjacency in the graph with edge set `E`. -/
def adj {r : ℕ} {s : Fin r → ℕ} (E : Finset (Vertex r s × Vertex r s))
    (v w : Vertex r s) : Prop :=
  (v, w) ∈ E ∨ (w, v) ∈ E

open Classical in
/-- The connected component of `v`: the vertices reachable from `v` via `E`-edges. -/
noncomputable def componentSet {r : ℕ} {s : Fin r → ℕ}
    (E : Finset (Vertex r s × Vertex r s)) (v : Vertex r s) : Finset (Vertex r s) :=
  univ.filter (fun w => Relation.ReflTransGen (adj E) v w)

open Classical in
/-- The probability of an event (a set of edge sets) in the multi-community random
contact graph: the total weight of the edge sets satisfying it. -/
noncomputable def graphProb {r : ℕ} (s : Fin r → ℕ) (Λ : Matrix (Fin r) (Fin r) ℝ)
    (event : Finset (Vertex r s × Vertex r s) → Prop) : ℝ :=
  ∑ E ∈ (edgeSlots s).powerset.filter event, edgeSetWeight s Λ E

/-- The offspring generating map `f`: `f i x = ∏ j, Gen_{s j, p i j} (x j)`, where
`Gen_{n, p}(z) = (1 - p + p * z)^n` is the probability generating function of
`Bin(n, p)`, the offspring distribution of a type-`i` individual in the multi-type
Galton–Watson process. -/
noncomputable def offspringPGF {r : ℕ} (s : Fin r → ℕ) (Λ : Matrix (Fin r) (Fin r) ℝ)
    (x : Fin r → ℝ) : Fin r → ℝ :=
  fun i => ∏ j, (1 - edgeProb s Λ i j + edgeProb s Λ i j * x j) ^ (s j)

/-- `α` holds the survival probabilities: `α` takes values in `[0, 1]^r` and the
extinction vector `1 - α` is the least fixed point of the offspring generating map
`f` in `[0, 1]^r`. The range condition rules out spurious polynomial fixed points
outside the unit cube (e.g. negative roots of `(1 - p + p * z)^n = z`). -/
def IsSurvivalProb {r : ℕ} (s : Fin r → ℕ) (Λ : Matrix (Fin r) (Fin r) ℝ)
    (α : Fin r → ℝ) : Prop :=
  (∀ i, α i ∈ Set.Icc (0 : ℝ) 1) ∧
  offspringPGF s Λ (fun i => 1 - α i) = (fun i => 1 - α i) ∧
    ∀ q : Fin r → ℝ, (∀ i, q i ∈ Set.Icc (0 : ℝ) 1) → offspringPGF s Λ q = q →
      ∀ i, 1 - α i ≤ q i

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
probabilities `α m` (taking values in `[0, 1]^r`, whose extinction vectors are the
least fixed points of the offspring generating maps, all coordinates strictly
positive) satisfy: with probability tending to one there is a component `C` meeting
each community `i` in `α i * n i ± δ n` vertices for every `δ > 0`, while every
component outside `C` has size at most `(log n)^K` for some fixed `K`.

The sequential form above is the source's `∃ N, ∀ n ≥ N` uniformity claim with the
`1 - o(1)` probabilities and `o(n)` sizes unfolded as limits; the balance `A : ℕ`,
the `ε`-separation and the connected pattern are the source's Definitions 2.1–2.3.
The source states the supercritical case with `ρ(M) > 1 + ε`; the `ε`-margin makes
the page's `≥` form equivalent in content. Positivity of the sizes and `p i j ≤ 1`
are consequences of "large `n`" made explicit so the model is well defined. The
characterization of the extinction vector is the source's Theorem 2.8.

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
    (hN : Tendsto (fun m => totalPop (s m)) atTop atTop) :
    ((∀ m, spectralRadiusMat (meanMatrix (s m) (Λ m)) ≤ ENNReal.ofReal (1 - ε)) →
      ∀ δ > 0, Tendsto (fun m => graphProb (s m) (Λ m) fun E =>
        ∀ v : Vertex r (s m), ((componentSet E v).card : ℝ) ≤ δ * (totalPop (s m) : ℝ))
        atTop (𝓝 1))
    ∧
    ((∀ m, ENNReal.ofReal (1 + ε) ≤ spectralRadiusMat (meanMatrix (s m) (Λ m))) →
      ∃ α : ℕ → Fin r → ℝ, ∃ K : ℕ,
        (∀ m i, 0 < α m i) ∧
        (∀ m, IsSurvivalProb (s m) (Λ m) (α m)) ∧
        ∀ δ > 0, Tendsto (fun m => graphProb (s m) (Λ m) fun E =>
          ∃ C : Finset (Vertex r (s m)), (∃ v : Vertex r (s m), C = componentSet E v) ∧
            (∀ i, |((C.filter (fun w => community w = i)).card : ℝ) -
              α m i * (s m i : ℝ)| ≤ δ * (totalPop (s m) : ℝ)) ∧
            ∀ v ∉ C, ((componentSet E v).card : ℝ) ≤ Real.log (totalPop (s m) : ℝ) ^ K)
          atTop (𝓝 1))

end WantedExt.Biology.MultiCommunityGiantComponentWanted
