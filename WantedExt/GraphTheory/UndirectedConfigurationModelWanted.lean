/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

open scoped ENNReal

namespace MathlibExt.GraphTheory.UndirectedConfigurationModelWanted

/-- The half-edges (stubs) of the degree sequence `d`: vertex `i` carries `d i` labeled
half-edges. -/
abbrev HalfEdge {n : ℕ} (d : Fin n → ℕ) : Type := Σ i : Fin n, Fin (d i)

/-- A perfect matching of the half-edges: a fixed-point-free involution. -/
abbrev Matching {n : ℕ} (d : Fin n → ℕ) : Type :=
  {σ : Equiv.Perm (HalfEdge d) // ∀ h, σ h ≠ h ∧ σ (σ h) = h}

/-- The multiplicity matrix of the multigraph of a matching: `mult σ i j` is the number of
half-edges at `i` matched to a half-edge at `j`. For `i ≠ j` this is the number of edges
between `i` and `j`; `mult σ i i` is twice the number of loops at `i`. -/
def mult {n : ℕ} {d : Fin n → ℕ} (σ : Matching d) (i j : Fin n) : ℕ :=
  (Finset.univ.filter fun h : HalfEdge d => h.1 = i ∧ (σ.1 h).1 = j).card

/-- **Undirected configuration model.** Given `n ≥ 1` vertices and a degree sequence
`d : Fin n → ℕ` with even total degree `∑ i, d i = 2 * m`, the undirected configuration
model `CMₙ(d)` is the random multigraph obtained by attaching `d i` labeled half-edges to
vertex `i` and choosing a uniformly random perfect matching of all `2 * m` half-edges.
It is the law on multiplicity matrices (`mult`) that is the pushforward of the uniform
law `U` on perfect matchings (`Matching`): every matching has mass
`1 / Fintype.card (Matching d)`. Loops and multiple edges are allowed.

Sources: B. Bollobás, "A probabilistic proof of an asymptotic formula for the number of
labelled regular graphs", European Journal of Combinatorics 1 (1980), no. 4, 311–316,
doi:10.1016/S0195-6698(80)80030-8; R. van der Hofstad, Random Graphs and Complex
Networks, Volume 1, Cambridge University Press, 2017, Chapter 7, Section 7.2 and
Proposition 7.15, doi:10.1017/9781316779422; M. E. J. Newman, Networks, 2nd ed., Oxford
University Press, 2018, Section 12.2, doi:10.1093/oso/9780198805090.001.0001. -/
public def_wanted undirectedConfigurationModel {n : ℕ} [NeZero n] (d : Fin n → ℕ) (m : ℕ)
    (h_sum : ∑ i, d i = 2 * m) :
    { P : PMF (Fin n → Fin n → ℕ) //
      ∃ U : PMF (Matching d), (∀ σ, U σ = (Fintype.card (Matching d) : ℝ≥0∞)⁻¹) ∧
        P = U.map mult }

end MathlibExt.GraphTheory.UndirectedConfigurationModelWanted
