/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.BitVec
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Nat.Log
public import Mathlib.Probability.Distributions.SetBernoulli

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.XorSketch

open MeasureTheory ProbabilityTheory

/-- Concatenate the binary encodings of the smaller and larger zero-based endpoint labels.
The width is twice the ceiling binary logarithm of the number of vertices. -/
def edgeName {n : ℕ} : Sym2 (Fin n) → BitVec (Nat.clog 2 n + Nat.clog 2 n) :=
  Sym2.lift ⟨fun u v =>
    (BitVec.ofNat (Nat.clog 2 n) (min u v).val).append
      (BitVec.ofNat (Nat.clog 2 n) (max u v).val), by
    intro u v
    simp only [min_comm, max_comm]⟩

/-- Bitwise XOR of a finite family, with the all-zero bit vector as its empty value. -/
def xorSum {α : Type*} {w : ℕ} (s : Finset α) (f : α → BitVec w) : BitVec w :=
  s.fold (· ^^^ ·) 0 f

/-- Keep the edges of `E` with exactly one distinct endpoint vertex in `S`. When `E` is loopless,
these are precisely the edges crossing the cut. -/
def cutEdges {n : ℕ} (E : Finset (Sym2 (Fin n))) (S : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  E.filter fun e => (e.toFinset ∩ S).card = 1

/-- The XOR of the names of edges incident to a vertex. -/
def vertexSketch {n : ℕ} (E : Finset (Sym2 (Fin n))) (v : Fin n) :
    BitVec (Nat.clog 2 n + Nat.clog 2 n) :=
  xorSum (E.filter fun e => v ∈ e) edgeName

/-- The XOR of vertex sketches over a vertex set. -/
def aggregate {n : ℕ} (E : Finset (Sym2 (Fin n))) (S : Finset (Fin n)) :
    BitVec (Nat.clog 2 n + Nat.clog 2 n) :=
  xorSum S (vertexSketch E)

/-- The edge set retained by a sampling outcome. -/
noncomputable def sampledEdges {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (kept : Set (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) := by
  classical
  exact E.filter fun e => e ∈ kept

/-- The retention probability at level `j` is `2⁻ʲ`. -/
noncomputable def levelProbability (j : ℕ) : unitInterval :=
  ⟨((2 : ℝ)⁻¹) ^ j, by
    constructor
    · positivity
    · exact pow_le_one₀ (by norm_num) (by norm_num)⟩

/-- **XOR sketches recover a single edge of a vertex cut.** For a finite simple loopless
undirected graph, edge names are distinct concatenations of the two ordered endpoint encodings.
`Fin n` represents the labels `1, …, n` by their zero-based values, so each endpoint uses
`Nat.clog 2 n` bits, including when `n` is a power of two.

For every vertex set, XORing its vertex sketches cancels internal edges and leaves exactly the
XOR of the cut-edge names. A singleton cut therefore yields its unique edge's name. These
identities also apply to every retained subgraph.

There is a positive absolute constant, uniform in the graph, vertex set and probability space,
such that any fixed nonempty cut has a level with exactly one retained cut edge, whose name is
recovered by that level's aggregate, with at least that probability. Levels range from zero
through `Nat.clog 2 (n * n)`. `IsSetBernoulli` supplies almost-everywhere measurability and the
product Bernoulli law: edges are retained independently within each level with probability
`2⁻ʲ`. Independence between levels is unnecessary for this guarantee. The probability space is
assumed to have total mass one.

Source: Bruce M. Kapron, Valerie King and Ben Mountjoy,
*Dynamic graph connectivity in polylogarithmic worst case time*, SODA 2013. -/
theorem_wanted xor_sketch_recovers_cut :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        Set.InjOn (edgeName (n := n)) G.edgeSet ∧
        (∀ (E : Finset (Sym2 (Fin n))) (hE : E ⊆ G.edgeFinset)
          (S : Finset (Fin n)),
            aggregate E S = xorSum (cutEdges E S) edgeName ∧
            (∀ (e : Sym2 (Fin n)) (hsingle : cutEdges E S = {e}),
              aggregate E S = edgeName e)) ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (kept : Fin (Nat.clog 2 (n * n) + 1) → Ω → Set (Sym2 (Fin n)))
          (hkept : ∀ j, IsSetBernoulli (kept j) G.edgeSet (levelProbability j.val) μ)
          (S : Finset (Fin n)) (hcut : (cutEdges G.edgeFinset S).Nonempty),
          δ ≤ μ.real {ω | ∃ (j : Fin (Nat.clog 2 (n * n) + 1)) (e : Sym2 (Fin n)),
            cutEdges (sampledEdges G.edgeFinset (kept j ω)) S = {e} ∧
            aggregate (sampledEdges G.edgeFinset (kept j ω)) S = edgeName e}

end Cslib.Algorithms.Lean.XorSketch
