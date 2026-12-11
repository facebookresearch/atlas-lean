/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Basic.Real.Basic

/-!
# Price functions and valid reweightings of directed graphs

The directed graph is a fixed quiver, so reweighting changes neither vertices nor edges.
Paths are finite directed walks; cycles are nonempty closed paths with no repeated vertex
apart from their common endpoints. No finiteness or absence of negative cycles is assumed.
-/

@[expose] public section

namespace MathlibExt.ComputerScience.PriceFunctionsWanted

universe u v

/-- A real weighting of the directed edges. -/
abbrev Weight (V : Type u) [Quiver.{v} V] := ∀ {a b : V}, (a ⟶ b) → ℝ

/-- A walk (a `Quiver.Path`, whose vertices may repeat) is shortest when its total weight is at
most that of every walk with the same endpoints. -/
def IsShortest {V : Type u} [Quiver.{v} V] (w : Weight V) {a b : V}
    (p : Quiver.Path a b) : Prop :=
  ∀ q : Quiver.Path a b, p.addWeight w ≤ q.addWeight w

/-- A directed cycle, including a self-loop, with only the endpoint repeated. -/
def IsCycle {V : Type u} [Quiver.{v} V] {a : V} (p : Quiver.Path a a) : Prop :=
  0 < p.length ∧ p.vertices.dropLast.Nodup

/-- Existence of a directed cycle of strictly negative total weight. -/
def HasNegativeCycle {V : Type u} [Quiver.{v} V] (w : Weight V) : Prop :=
  ∃ (a : V) (p : Quiver.Path a a), IsCycle p ∧ p.addWeight w < 0

/-- The data of price reweighting on a directed graph with real edge weights `w`, each item fixed by
its defining equation: the reduced weight `w e + φ a - φ b` of an edge `e` from `a` to `b` under a
price function `φ` (reweighting by `φ` and then by `ψ` is reweighting by `φ + ψ`); nonnegative
(`0 ≤ w e`) and negative (`w e < 0`) edges; feasible prices (every reduced weight nonnegative),
valid prices (reduced weights nonnegative on the originally nonnegative edges) and prices that
neutralize an edge (the edge is negative and its reduced weight is nonnegative); and equivalence of
weightings (the same shortest walks and the same total weight on every directed cycle) and weak
equivalence (the same shortest walks, and a negative cycle under both or neither), under which `w`
is weakly equivalent to `c * w` for every `c > 0`.

Sources: Donald B. Johnson (JACM 1977); Bernstein, Nanongkai and Wulff-Nilsen (FOCS 2022,
arXiv:2203.03456); Bringmann, Cassis and Fischer (FOCS 2023, arXiv:2304.05279); Huang, Jin and
Quanrud (SODA 2025, arXiv:2407.04872). -/
structure PriceFunctionDefinitions (V : Type u) [Quiver.{v} V] where
  reweight : Weight V → (V → ℝ) → Weight V
  reweight_eq : ∀ (w : Weight V) (φ : V → ℝ) {a b : V} (e : a ⟶ b),
    reweight w φ e = w e + φ a - φ b
  reweight_add : ∀ (w : Weight V) (φ ψ : V → ℝ) {a b : V} (e : a ⟶ b),
    reweight (reweight w φ) ψ e = reweight w (fun a => φ a + ψ a) e
  nonnegativeEdge : ∀ {a b : V}, Weight V → (a ⟶ b) → Prop
  nonnegativeEdge_iff : ∀ (w : Weight V) {a b : V} (e : a ⟶ b),
    nonnegativeEdge w e ↔ 0 ≤ w e
  negativeEdge : ∀ {a b : V}, Weight V → (a ⟶ b) → Prop
  negativeEdge_iff : ∀ (w : Weight V) {a b : V} (e : a ⟶ b),
    negativeEdge w e ↔ w e < 0
  feasible : Weight V → (V → ℝ) → Prop
  feasible_iff : ∀ (w : Weight V) (φ : V → ℝ),
    feasible w φ ↔ ∀ {a b : V} (e : a ⟶ b), 0 ≤ reweight w φ e
  valid : Weight V → (V → ℝ) → Prop
  valid_iff : ∀ (w : Weight V) (φ : V → ℝ),
    valid w φ ↔ ∀ {a b : V} (e : a ⟶ b), nonnegativeEdge w e → 0 ≤ reweight w φ e
  neutralizes : ∀ {a b : V}, Weight V → (V → ℝ) → (a ⟶ b) → Prop
  neutralizes_iff : ∀ (w : Weight V) (φ : V → ℝ) {a b : V} (e : a ⟶ b),
    neutralizes w φ e ↔ negativeEdge w e ∧ 0 ≤ reweight w φ e
  equivalent : Weight V → Weight V → Prop
  equivalent_iff : ∀ w w' : Weight V,
    equivalent w w' ↔
      (∀ {a b : V} (p : Quiver.Path a b), IsShortest w p ↔ IsShortest w' p) ∧
      (∀ {a : V} (p : Quiver.Path a a), IsCycle p → p.addWeight w = p.addWeight w')
  weaklyEquivalent : Weight V → Weight V → Prop
  weaklyEquivalent_iff : ∀ w w' : Weight V,
    weaklyEquivalent w w' ↔
      (∀ {a b : V} (p : Quiver.Path a b), IsShortest w p ↔ IsShortest w' p) ∧
      (HasNegativeCycle w ↔ HasNegativeCycle w')
  positive_scaling : ∀ (w : Weight V) (c : ℝ),
    0 < c → weaklyEquivalent w (fun e => c * w e)

/-- **Price functions, reduced weights, and valid reweightings.** For any directed graph
with real edge weights, a price function is an arbitrary map from vertices to real numbers.
The reduced weight of an edge from `a` to `b` is `w e + φ a - φ b`; successive reweightings
add their prices. Feasibility requires every reduced weight to be nonnegative. Validity
requires this only for originally nonnegative edges (including zero); neutralization requires
an originally negative edge to become nonnegative. The original edge classes use `0 ≤ w e`
and `w e < 0`.

Bringmann–Cassis–Fischer equivalence means exactly the same shortest paths and the same total
weight on every directed cycle. Bernstein–Nanongkai–Wulff-Nilsen equivalence instead preserves
shortest paths and existence of a negative cycle, and permits positive scaling of all weights.
Shortest paths minimize total weight among finite directed walks with fixed endpoints; they
need not exist. Quivers also allow parallel edges and self-loops. No extra finiteness or
nonemptiness hypothesis is imposed.

Sources: Donald B. Johnson, "Efficient Algorithms for Shortest Paths in Sparse Networks",
JACM 24(1), 1977; Aaron Bernstein, Danupon Nanongkai, Christian Wulff-Nilsen,
"Negative-Weight Single-Source Shortest Paths in Near-linear Time", FOCS 2022,
arXiv:2203.03456; Karl Bringmann, Alejandro Cassis, Nick Fischer,
"Negative-Weight Single-Source Shortest Paths in Near-Linear Time: Now Faster!", FOCS 2023,
arXiv:2304.05279; Yufan Huang, Peter Jin, Kent Quanrud,
"Faster single-source shortest paths with negative real weights via proper hop distance",
SODA 2025, arXiv:2407.04872. -/
def_wanted priceFunctionDefinitions (V : Type u) [Quiver.{v} V] : PriceFunctionDefinitions V

end MathlibExt.ComputerScience.PriceFunctionsWanted
