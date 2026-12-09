/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.GraphFiltrationWanted
public import MathlibExt.Topology.TDA.SimplicialPersistence
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.Cyclomatic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

@[expose] public section

namespace WantedExt.Biology.BettiMonotonicityWanted

open WantedExt.Biology.GraphFiltrationWanted

/-- **Euler characteristic and monotonicity of Betti numbers along a graph filtration.**
On a finite nonempty vertex type, positive weights on unordered pairs of distinct vertices
with pairwise distinct values give binary networks whose zeroth Betti number minus first
Betti number equals the number of vertices minus the number of edges, at every nonnegative
threshold. Along levels `level 0 < level 1 < …` deleting one edge at a time, the zeroth
Betti number rises by `0` or `1` and the first Betti number changes by `-1` or `0` at each
step, so the zeroth Betti curve is nondecreasing and the first Betti curve is
nonincreasing along the filtration.

The vertex bound `1 ≤ p` is supplied by the `Nonempty V` instance, and edge counts are
`Nat.card` of the threshold edge set. The filtration levels are universally quantified
over all level sequences with the single-edge-deletion property of
`WantedExt.Biology.GraphFiltrationWanted.graph_filtration_and_betti_curves`.

Source: M. K. Chung, H. Lee, A. DiChristofano, H. Ombao and V. Solo,
“Exact topological inference of the resting-state brain networks in twins”,
Network Neuroscience 3(3) (2019), 674–694, section “Betti numbers”,
Theorem 1 and its proof. https://doi.org/10.1162/netn_a_00091 -/
public theorem_wanted euler_characteristic_and_betti_monotonicity {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] (w : Sym2 V → ℝ)
    (hpositive : ∀ e : Sym2 V, ¬e.IsDiag → 0 < w e)
    (hinj : Set.InjOn w {e : Sym2 V | ¬e.IsDiag}) :
    let p := Fintype.card V
    let q := p * (p - 1) / 2
    (∀ ε : ℝ, 0 ≤ ε →
      (bettiCurve w 0 ε : ℤ) - (bettiCurve w 1 ε : ℤ)
        = (p : ℤ) - (Nat.card ((binaryNetwork w ε).edgeSet) : ℤ)) ∧
    (∀ (order : Fin q ≃ {e : Sym2 V // ¬e.IsDiag}) (level : Fin (q + 1) → ℝ),
      level 0 = 0 →
      StrictMono level →
      (∀ k : Fin q, level k.succ = w (order k).val) →
      Antitone (fun k => binaryNetwork w (level k)) →
      (∀ k : Fin q,
        (order k).val ∈ (binaryNetwork w (level k.castSucc)).edgeSet ∧
        binaryNetwork w (level k.succ)
          = (binaryNetwork w (level k.castSucc)).deleteEdges {(order k).val}) →
      (∀ k : Fin q,
        (bettiCurve w 0 (level k.succ) : ℤ)
          - (bettiCurve w 0 (level k.castSucc) : ℤ) ∈ ({0, 1} : Set ℤ)) ∧
      (∀ k : Fin q,
        (bettiCurve w 1 (level k.succ) : ℤ)
          - (bettiCurve w 1 (level k.castSucc) : ℤ) ∈ ({-1, 0} : Set ℤ)) ∧
      Monotone (fun k => bettiCurve w 0 (level k)) ∧
      Antitone (fun k => bettiCurve w 1 (level k)))

end WantedExt.Biology.BettiMonotonicityWanted
