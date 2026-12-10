/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.CellProbe
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace Cslib.Algorithms.Lean.CellProbe

open Finset
open scoped BigOperators

open scoped Classical in
/-- **Two probes for static connectivity.** On an undirected graph with $n$ named vertices,
there exists a static table with $n$ cells of $\lceil\log_2 n\rceil$ bits each which answers
reachability of two vertices with at most two probes, counting repeated probes. No update or
preprocessing-time guarantee is asserted.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 10, Connectivity in Graphs, pp. 111–113.
The finite-word formulation rounds the word width up and permits an empty vertex set. -/
theorem connectivity_two_probes (n : ℕ) : Nonempty (staticCellProbeStructure
    (SimpleGraph (Fin n)) (Fin n × Fin n) Bool (fun p => decide (p.1.Reachable p.2.1 p.2.2))
    n (Nat.clog 2 n) 2) := by
  classical
  let w := Nat.clog 2 n
  have space : n ≤ 2 ^ w := Nat.le_pow_clog (by decide) n
  let label (G : SimpleGraph (Fin n)) (u : Fin n) := (G.connectedComponentMk u).out
  have same (G : SimpleGraph (Fin n)) (u v : Fin n) : label G u = label G v ↔ G.Reachable u v := by
    rw [← SimpleGraph.ConnectedComponent.eq]
    constructor
    · intro h
      exact (G.connectedComponentMk u).out_eq.symm.trans
        ((congrArg G.connectedComponentMk h).trans (G.connectedComponentMk v).out_eq)
    · exact fun h => congrArg Quot.out h
  let word (u : Fin n) : BitVec w := BitVec.ofFin (u.castLE space)
  have inj : Function.Injective word := by
    intro a b h
    have e := congrArg (fun z : BitVec w => z.toNat) h
    exact Fin.ext e
  let query (p : Fin n × Fin n) : Program n w Bool :=
    .read p.1 fun a => .read p.2 fun b => .pure (decide (a = b))
  refine ⟨⟨(fun G u => word (label G u), query),space, ?_⟩⟩
  intro G p
  simp [query,Program.run,inj.eq_iff,same]

end Cslib.Algorithms.Lean.CellProbe
