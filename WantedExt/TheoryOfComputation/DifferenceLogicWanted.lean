/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.BellmanFord.Correctness
public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.BellmanFord.Costs
public import Mathlib.Data.Rat.Defs

@[expose] public section

set_option autoImplicit false

namespace Cslib.DifferenceLogicWanted

open Cslib.Algorithms.Lean.BellmanFord

/-- **Rational-weighted paths.** Let `atoms` be a list of rational difference
atoms on the variables `Fin n`, each atom `a = (x, y, c)` standing for
`x - y ≤ c`. A list `p` of such atoms is a rational-weighted path in `atoms`
from `s` to `t` when every entry of `p` belongs to `atoms`, consecutive entries
match head-to-tail, and either `p` is empty and `s = t`, or the first entry
starts at `s` and the last entry ends at `t`. This mirrors
`Cslib.Algorithms.Lean.BellmanFord.IsWeightedPath` for integer-weighted
edges. -/
def IsRatPath {n : Nat} (atoms : List (Fin n × Fin n × ℚ)) (s t : Fin n)
    (p : List (Fin n × Fin n × ℚ)) : Prop :=
  (∀ a ∈ p, a ∈ atoms) ∧
    p.IsChain (fun l r => l.2.1 = r.1) ∧
    match p with
    | [] => s = t
    | first :: rest =>
        first.1 = s ∧ (first :: rest).getLast?.map (fun a => a.2.1) = some t

/-- **Weight of a rational-weighted path.** The weight of a list of rational
difference atoms is the sum of its bounds, an atom occurring several times
being counted each time. This mirrors
`Cslib.Algorithms.Lean.BellmanFord.pathWeight` for integer-weighted edges. -/
def ratPathWeight {n : Nat} (p : List (Fin n × Fin n × ℚ)) : ℚ :=
  (p.map (fun a => a.2.2)).sum

/-- **Clearing denominators.** For a positive common denominator `d`, the
scaled version of a rational difference atom `(x, y, c)` is the
integer-weighted edge from `x` to `y` of weight `(c * d).num`. -/
def scaleRatAtom {n : Nat} (d : Nat) (a : Fin n × Fin n × ℚ) : Edge n :=
  ⟨a.1, a.2.1, (a.2.2 * (d : ℚ)).num⟩

/-- **Integer edge list from rational atoms.** Scaling every atom of `atoms`
by the positive common denominator `d` gives the integer-weighted edge list
on which Bellman-Ford runs. -/
def scaleRatoms {n : Nat} (d : Nat)
    (atoms : List (Fin n × Fin n × ℚ)) : List (Edge n) :=
  atoms.map (scaleRatAtom d)

/-- **Difference logic and negative cycles.** Let `F` be a conjunction of
difference atoms `x - y ≤ c`, with rational bounds (valuations over `ℚ`) or
with integer bounds (valuations over `ℤ`); a variable `x₀` fixed to `0` may be
used to express bounds `x ≤ c` as `x - x₀ ≤ c`. Let `G` be the weighted
directed graph whose vertices are the variables of `F`, with an edge from `x`
to `y` of weight `c` for each atom `x - y ≤ c`. Then `F` is unsatisfiable if
and only if `G` has a cycle of negative total weight. For rational bounds,
multiplying all of them by a common positive denominator gives integer
weights and preserves the sign of every cycle weight. A negative cycle can
then be detected with the Bellman-Ford algorithm, run from an added vertex
with an edge of weight `0` to every vertex, which makes
`(|V| + 1) * (|E| + |V|)` relaxation checks on the extended graph.

Variables are modelled by `Fin n`, so finiteness is built in; the two
satisfiability criteria (parts 1 and 2) quantify over an anchor `x₀ : Fin n`,
so they are vacuous for `n = 0`, while the scaling and Bellman-Ford parts are
not. Fixing the anchor `x₀` to `0` is without loss of
generality by translation invariance of difference constraints. The
Bellman-Ford detection and counting conclusions are the instances of
`Cslib.Algorithms.Lean.BellmanFord.bellmanFord_returns_negativeCycle_iff` and
`Cslib.Algorithms.Lean.BellmanFord.bellmanFord_relaxationChecks_eq_mul` at the
extended graph. The extended edge list is fixed to be exactly the lifted
input edges followed by one `0`-edge per vertex, so membership plus a length
equation (which duplicate input edges would defeat) is not used.

Source: U. Waldmann, _Automated Reasoning II_, lecture notes, Max Planck
Institute for Informatics, summer semester 2024,
`https://rg1-teaching.mpi-inf.mpg.de/autrea2-ss24/notes-current.pdf`,
Section 1.8, difference logic and the negative-cycle criterion with the
Bellman-Ford bound, pp. 20–21. -/
public theorem_wanted difference_logic_negative_cycle :
  ∀ (n : Nat),
    ((∀ (qatoms : List (Fin n × Fin n × ℚ)) (x₀ : Fin n),
      ((∃ v : Fin n → ℚ,
        v x₀ = 0 ∧ ∀ a ∈ qatoms, v a.1 - v a.2.1 ≤ a.2.2) ↔
        ¬ ∃ (base : Fin n) (cyc : List (Fin n × Fin n × ℚ)),
          IsRatPath qatoms base base cyc ∧ cyc ≠ [] ∧
            ratPathWeight cyc < 0)) ∧
    (∀ (iatoms : List (Edge n)) (x₀ : Fin n),
      ((∃ v : Fin n → Int,
        v x₀ = 0 ∧
          ∀ e ∈ iatoms, v e.source - v e.target ≤ e.weight) ↔
        ¬ ∃ (base : Fin n) (cyc : List (Edge n)),
          IsWeightedPath iatoms base base cyc ∧ cyc ≠ [] ∧
            pathWeight cyc < 0)) ∧
    (∀ (qatoms : List (Fin n × Fin n × ℚ)) (d : Nat),
      0 < d → (∀ a ∈ qatoms, ∃ k : Int, a.2.2 * (d : ℚ) = (k : ℚ)) →
      ((∀ (base : Fin n) (cyc : List (Fin n × Fin n × ℚ)),
        IsRatPath qatoms base base cyc →
        IsWeightedPath (scaleRatoms d qatoms) base base
          (cyc.map (scaleRatAtom d))) ∧
      (∀ (base : Fin n) (cyc : List (Fin n × Fin n × ℚ)),
        IsRatPath qatoms base base cyc →
        ((pathWeight (cyc.map (scaleRatAtom d)) : ℚ) =
          (d : ℚ) * ratPathWeight cyc))))) ∧
    (∀ (iatoms : List (Edge n)) (ext : List (Edge (n + 1))),
      ext = (iatoms.map fun e =>
        (⟨Fin.castSucc e.source, Fin.castSucc e.target,
          e.weight⟩ : Edge (n + 1))) ++
        ((List.finRange n).map fun v =>
          (⟨Fin.last n, Fin.castSucc v, 0⟩ : Edge (n + 1))) →
      (((∃ w, (bellmanFord ext (Fin.last n)).ret =
          Result.negativeCycle w) ↔
        ∃ (base : Fin n) (cyc : List (Edge n)),
          IsWeightedPath iatoms base base cyc ∧ cyc ≠ [] ∧
            pathWeight cyc < 0) ∧
      (bellmanFord ext (Fin.last n)).time.relaxationChecks =
        (n + 1) * (iatoms.length + n)))

end Cslib.DifferenceLogicWanted
