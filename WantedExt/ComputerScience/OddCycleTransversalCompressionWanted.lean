/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DynamicProgramming.IterativeCompression
public import MathlibExt.Combinatorics.Graph.MengerVertex
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OddCycleTransversal.Compression

open Finset
open MathlibExt.Combinatorics.SimpleGraph.MengerVertexWanted

noncomputable section

/-- Vertices of the graph outside the supplied transversal. -/
abbrev Outside (i : OddCycleTransversalInstance) (Z : Finset (Fin i.1)) :=
  {v : Fin i.1 // v ∉ Z}

/-- The graph obtained by deleting `Z`. -/
abbrev Remaining (i : OddCycleTransversalInstance) (Z : Finset (Fin i.1)) :=
  (Graph i).induce {v | v ∉ Z}

/-- A guess is any function from the vertices of `Z` to `Fin 3`: it labels each vertex of `Z`
with `0` (kept in the transversal), `1` or `2` (the two coloured parts). -/
abbrev Guess (i : OddCycleTransversalInstance) (Z : Finset (Fin i.1)) :=
  {v : Fin i.1 // v ∈ Z} → Fin 3

open Classical in
/-- `part g c = {v ∈ Z | g ⟨v, _⟩ = c}`, the vertices of `Z` that the guess labels `c`.
Label `0` is the kept part `Z₀`, and labels `1` and `2` are the coloured parts `Z₁` and `Z₂`. -/
def part {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (g : Guess i Z) (c : Fin 3) : Finset (Fin i.1) :=
  Z.filter fun v => ∃ h : v ∈ Z, g ⟨v, h⟩ = c

/-- The two coloured parts must be independent in the original graph. -/
def IsValidGuess {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (g : Guess i Z) : Prop :=
  (Graph i).IsIndepSet (↑(part g 1) : Set (Fin i.1)) ∧
    (Graph i).IsIndepSet (↑(part g 2) : Set (Fin i.1))

open Classical in
/-- Outside neighbours of a specified guessed part, taken in the original graph. -/
def neighbours {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (g : Guess i Z) (c : Fin 3) : Finset (Outside i Z) :=
  univ.filter fun v => ∃ z ∈ part g c, v.val ∈ (Graph i).neighborSet z

open Classical in
/-- The outside neighbours of part `2` of the guess with colour `1` under `f`,
together with the outside neighbours of part `1` with colour `0` under `f`. -/
def change {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (g : Guess i Z) (f : (Remaining i Z).Coloring (Fin 2)) :
    Finset (Outside i Z) :=
  (neighbours g 2 ∩ (f.colorClass 1).toFinset) ∪
    (neighbours g 1 ∩ (f.colorClass 0).toFinset)

open Classical in
/-- The outside neighbours of part `2` of the guess with colour `0` under `f`,
together with the outside neighbours of part `1` with colour `1` under `f`. -/
def retain {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (g : Guess i Z) (f : (Remaining i Z).Coloring (Fin 2)) :
    Finset (Outside i Z) :=
  (neighbours g 2 ∩ (f.colorClass 0).toFinset) ∪
    (neighbours g 1 ∩ (f.colorClass 1).toFinset)

open Classical in
/-- `X` separates `C` from `R` in `G - Z`: for every `c ∈ C \ X` and `r ∈ R \ X`,
`X` is a `c`–`r` vertex cut of `G - Z` (`IsSTVertexCut`). -/
def Separates {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (C R X : Finset (Outside i Z)) : Prop :=
  ∀ c ∈ C \ X, ∀ r ∈ R \ X, IsSTVertexCut (Remaining i Z) c r X

/-- A bounded transversal with the guessed intersection and prescribed colours: `X'.card ≤ k`
(where `k` is `i.2.2`), `X' ∩ Z = part g 0`, and some proper `Fin 2` colouring `f` of `G - X'`
with `f v = 0` on `part g 1` and `f v = 1` on `part g 2` (the page's colours `1` and `2`).
The palette `Fin 2` uses `0`, `1` for the page's colours `1`, `2`. -/
def IsCompression {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (g : Guess i Z) (X' : Finset (Fin i.1)) : Prop :=
  X'.card ≤ i.2.2 ∧ X' ∩ Z = part g 0 ∧
    ∃ f : ((Graph i).induce {v | v ∉ X'}).Coloring (Fin 2),
      ∀ v : {v : Fin i.1 // v ∉ X'},
        (v.val ∈ part g 1 → f v = 0) ∧ (v.val ∈ part g 2 → f v = 1)

/-- Split network vertices: `(Outside i Z × Bool) ⊕ Bool`. Only vertices outside `Z` are split:
`.inl (v, false)` and `.inl (v, true)` are the entry and exit of `v`, while `.inr false` and
`.inr true` are the source and the sink. -/
abbrev SplitVertex (i : OddCycleTransversalInstance) (Z : Finset (Fin i.1)) :=
  (Outside i Z × Bool) ⊕ Bool

open Classical in
/-- Capacities of the vertex-split network: entry to exit of the same outside vertex with
capacity `1`; exit of `u` to entry of `v` with capacity `i.1 + 1` when `u` and `v` are adjacent
in `G - Z` (`Remaining i Z`); source to entry of `v` with capacity `i.1 + 1` when `v ∈ C`; and
exit of `v` to sink with capacity `i.1 + 1` when `v ∈ R`. Every other pair has capacity `0`. -/
def splitCapacity (i : OddCycleTransversalInstance) (Z : Finset (Fin i.1))
    (C R : Finset (Outside i Z)) : SplitVertex i Z → SplitVertex i Z → ℕ
  | .inl (u, false), .inl (v, true) => if u = v then 1 else 0
  | .inl (u, true), .inl (v, false) => if (Remaining i Z).Adj u v then i.1 + 1 else 0
  | .inr false, .inl (v, false) => if v ∈ C then i.1 + 1 else 0
  | .inl (v, true), .inr true => if v ∈ R then i.1 + 1 else 0
  | _, _ => 0

/-- Integral flows respect capacities, conserve flow at split vertices, and have
no inflow to the source or outflow from the sink. -/
def IsFlow {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (C R : Finset (Outside i Z)) (f : SplitVertex i Z → SplitVertex i Z → ℕ) : Prop :=
  (∀ a b, f a b ≤ splitCapacity i Z C R a b) ∧
    (∀ v : Outside i Z × Bool,
      ∑ a, f a (.inl v) = ∑ b, f (.inl v) b) ∧
    (∀ a, f a (.inr false) = 0) ∧ (∀ b, f (.inr true) b = 0)

/-- Flow value is total outflow from the source. -/
def flowValue {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (f : SplitVertex i Z → SplitVertex i Z → ℕ) : ℕ :=
  ∑ b, f (.inr false) b

/-- Maximum integral flow in the network specified by `C` and `R`: `IsFlow C R f` holds and
every feasible integral flow `f'` satisfies `flowValue f' ≤ flowValue f`. -/
def IsMaximumFlow {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (C R : Finset (Outside i Z)) (f : SplitVertex i Z → SplitVertex i Z → ℕ) : Prop :=
  IsFlow C R f ∧ ∀ f', IsFlow C R f' → flowValue f' ≤ flowValue f

/-- Reachability from the source along forward unused capacity or backward used flow. -/
def ResidualReachable {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (C R : Finset (Outside i Z)) (f : SplitVertex i Z → SplitVertex i Z → ℕ)
    (v : SplitVertex i Z) : Prop :=
  Relation.ReflTransGen
    (fun a b => f a b < splitCapacity i Z C R a b ∨ 0 < f b a) (.inr false) v

open Classical in
/-- Extract the vertices whose entry is residual-reachable but whose exit is not. -/
def flowSeparator {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (C R : Finset (Outside i Z)) (f : SplitVertex i Z → SplitVertex i Z → ℕ) :
    Finset (Outside i Z) :=
  univ.filter fun v =>
    ResidualReachable C R f (.inl (v, false)) ∧
      ¬ ResidualReachable C R f (.inl (v, true))

open Classical in
/-- **Odd cycle transversal compression via minimum vertex separators.**
For the finite simple graph of an odd cycle transversal instance, a transversal `Z`
of size `k + 1` and a proper two-colouring of its complement, there are at most
`3^(k+1)` independent three-way guesses. For each guess, a size-at-most-`k`
transversal with the guessed intersection and colours exists exactly when the
change and retain sets have a separator `X` with `|Z₀| + |X| ≤ k`.
Every such separator reconstructs the transversal `Z₀ ∪ X`, certifying the
existing feasibility predicate. The additive budget avoids truncated natural
subtraction when `|Z₀| > k`; when `|Z₀| ≤ k` it is the page's `|X| ≤ k - |Z₀|`.
Separators may delete terminals, including intersections of the two terminal sets.
A maximum integral flow exists, and every maximum flow yields a minimum separator
by residual reachability, with cardinality equal to its value. This specifies the
flow reduction used for the compression oracle of `iterativeCompression`.

Sources: Reed, Smith and Vetta, "Finding Odd Cycle Transversals", Operations
Research Letters 32(4), 2004; Hüffner, "Algorithm Engineering for Optimal Graph
Bipartization", Journal of Graph Algorithms and Applications 13(2), 2009;
Cygan et al., *Parameterized Algorithms*, Springer, 2015, §4.1.1 (p. 80) and
§4.4, Lemmas 4.15 and 4.16 (pp. 92–94), with `W = Z₁ ∪ Z₂` in `G - Z₀`.
https://www.mimuw.edu.pl/~malcin/book/parameterized-algorithms.pdf
-/
theorem_wanted oddCycleTransversalCompression
    (i : OddCycleTransversalInstance) (Z : Finset (Fin i.1))
    (hZ : Z.card = i.2.2 + 1) (fstar : (Remaining i Z).Coloring (Fin 2)) :
    Fintype.card {g : Guess i Z // IsValidGuess g} ≤ 3 ^ (i.2.2 + 1) ∧
      ∀ g : Guess i Z, IsValidGuess g →
        let C := change g fstar
        let R := retain g fstar
        ((∃ X', IsCompression g X') ↔
          ∃ X : Finset (Outside i Z),
            (part g 0).card + X.card ≤ i.2.2 ∧ Separates C R X) ∧
        (∀ X : Finset (Outside i Z),
          (part g 0).card + X.card ≤ i.2.2 → Separates C R X →
            IsCompression g (part g 0 ∪ X.image Subtype.val) ∧
              OddCycleTransversalFeasible i) ∧
        (∃ f : SplitVertex i Z → SplitVertex i Z → ℕ, IsMaximumFlow C R f) ∧
        (∀ f : SplitVertex i Z → SplitVertex i Z → ℕ, IsMaximumFlow C R f →
          let X := flowSeparator C R f
          Separates C R X ∧ X.card = flowValue f ∧
            ∀ Y : Finset (Outside i Z), Separates C R Y → X.card ≤ Y.card)

end

end MetaMathlibExt.Complexity.NPComplete.OddCycleTransversal.Compression
