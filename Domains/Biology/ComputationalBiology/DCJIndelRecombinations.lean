/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Count
public import Mathlib.Data.Nat.Find

/-!
# Indel-potential and deducting recombinations

The part of the DCJ-indel distance of singular genomes that depends on the relational diagram
`R(A, B)` only through numbers, after L. Bohnenkämper, M. D. V. Braga, D. Doerr and J. Stoye,
"Computing the rearrangement distance of natural genomes", Journal of Computational Biology 28
(2021), Section 3 (following M. D. V. Braga, E. Willing and J. Stoye, Journal of Computational
Biology 18 (2011)).

* **Indel-potential.** A *run* of a component of `R(A, B)` is a maximal subpath whose first and
  last edges are indel edges and whose indel edges all belong to the same genome. A component
  with `r` runs has indel-potential `0` if `r = 0` and `⌈(r + 1) / 2⌉` otherwise
  (`indelPotentialOfRuns`).
* **Path types.** A path of `R(A, B)` is an `AA`-, `BB`- or `AB`-path by the genomes of its two
  ends, and an `AB`-path is read from its end in `A`. For recombinations, DCJs that cut two
  paths, only the parity of a path's number of runs and the genome of its first run matter. The
  source writes `𝒜` (resp. `ℬ`) for an odd number of runs that starts and ends with a run in `A`
  (resp. in `B`), `𝒜ℬ` and `ℬ𝒜` for an even, nonzero number of runs that starts with a run in `A`
  and in `B` respectively, and `ε` for no run. `PathType` lists the eight types that the deducting
  recombinations use: `AA𝒜ℬ` (`≡ AAℬ𝒜`), `AA𝒜`, `AAℬ`, `BB𝒜ℬ` (`≡ BBℬ𝒜`), `BB𝒜`, `BBℬ`, `AB𝒜ℬ`
  and `ABℬ𝒜`, which Table 3 writes `W`, `W̄`, `W̲`, `M`, `M̄`, `M̲`, `Z` and `N`.
* **Deducting recombinations.** Table 3 lists the groups of chained recombinations whose sources
  are paths of the diagram and whose total DCJ-indel cost `Δd` is negative, so that they lower
  the upper bound of the DCJ-indel distance (`RecombinationGroup`, `table3`). They come in six
  families `𝒫, 𝒬, 𝒯, 𝒮, ℳ, 𝒩` (`Family`), whose groups have `Δd = -2, -3, -2, -1, -2, -1`
  respectively. The groups are applied greedily, in the order of the table, each as often as the
  paths that the groups before it leave allow (`greedyCopies`). This gives the numbers
  `P, Q, T, S, M, N` of groups of each family (`familyCount`) and the deduction
  `δ = 2P + 3Q + 2T + S + 2M + N` of the source's Theorem 1 (`deduction`).

The source prints the label of the last group of family `𝒮`, which uses two `BB𝒜ℬ`-paths, as `S`;
it is the counterpart `MM` of the group `WW`, and its sources and deduction are read from the
table.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.DCJIndelRecombinations

/-- The indel-potential of a component of the relational diagram with `r` runs: `0` if `r = 0`,
and `⌈(r + 1) / 2⌉ = ⌊(r + 2) / 2⌋` otherwise (Bohnenkämper, Braga, Doerr and Stoye 2021,
Section 3.2). -/
def indelPotentialOfRuns (r : ℕ) : ℕ :=
  if r = 0 then 0 else (r + 2) / 2

/-- The types of paths of the relational diagram that the deducting recombinations of Table 3
use, by the genomes of the path's ends and by its runs, an `AB`-path being read from its end in
`A`. -/
inductive PathType
  /-- `AA𝒜ℬ` (`≡ AAℬ𝒜`, written `W`): an `AA`-path with an even, nonzero number of runs. -/
  | aaAB
  /-- `AA𝒜` (`W̄`): an `AA`-path with an odd number of runs, its first and last runs in `A`. -/
  | aaA
  /-- `AAℬ` (`W̲`): an `AA`-path with an odd number of runs, its first and last runs in `B`. -/
  | aaB
  /-- `BB𝒜ℬ` (`≡ BBℬ𝒜`, written `M`): a `BB`-path with an even, nonzero number of runs. -/
  | bbAB
  /-- `BB𝒜` (`M̄`): a `BB`-path with an odd number of runs, its first and last runs in `A`. -/
  | bbA
  /-- `BBℬ` (`M̲`): a `BB`-path with an odd number of runs, its first and last runs in `B`. -/
  | bbB
  /-- `AB𝒜ℬ` (`Z`): an `AB`-path with an even, nonzero number of runs whose run at its end in
  `A` is in `A`. -/
  | abAB
  /-- `ABℬ𝒜` (`N`): an `AB`-path with an even, nonzero number of runs whose run at its end in
  `A` is in `B`. -/
  | abBA
  deriving DecidableEq

instance : Fintype PathType where
  elems := ⟨↑[PathType.aaAB, .aaA, .aaB, .bbAB, .bbA, .bbB, .abAB, .abBA], by decide⟩
  complete := fun x => by cases x <;> decide

/-- The six families `𝒫, 𝒬, 𝒯, 𝒮, ℳ, 𝒩` of groups of chained recombinations of Table 3. -/
inductive Family
  /-- `𝒫`: the group `WM`, one recombination with `Δd = -2`. -/
  | P
  /-- `𝒬`: groups with `Δd = -3`. -/
  | Q
  /-- `𝒯`: groups with `Δd = -2`. -/
  | T
  /-- `𝒮`: groups with `Δd = -1`. -/
  | S
  /-- `ℳ`: groups with `Δd = -2`. -/
  | M
  /-- `𝒩`: groups with `Δd = -1`. -/
  | N
  deriving DecidableEq

/-- A group of chained recombinations of Table 3: its family, and the paths it uses (its
sources), listed by type with repetition. -/
structure RecombinationGroup where
  /-- The family of the group. -/
  family : Family
  /-- The types of the source paths, with repetition. -/
  sources : List PathType

/-- The groups of chained recombinations of Table 3 of Bohnenkämper, Braga, Doerr and Stoye
(2021), in the order of the table, each with its family and its source paths; the comments give
the table's labels. -/
def table3 : List RecombinationGroup :=
  [⟨.P, [.aaAB, .bbAB]⟩, -- `WM`
    ⟨.Q, [.aaAB, .aaAB, .bbA, .bbB]⟩, -- `WWM̄M̲`
    ⟨.Q, [.aaA, .aaB, .bbAB, .bbAB]⟩, -- `MMW̄W̲`
    ⟨.T, [.aaAB, .bbA, .abAB]⟩, -- `WZM̄`
    ⟨.T, [.aaAB, .aaAB, .bbA]⟩, -- `WWM̄`
    ⟨.T, [.aaAB, .bbB, .abBA]⟩, -- `WNM̲`
    ⟨.T, [.aaAB, .aaAB, .bbB]⟩, -- `WWM̲`
    ⟨.T, [.aaA, .bbAB, .abBA]⟩, -- `MNW̄`
    ⟨.T, [.aaA, .bbAB, .bbAB]⟩, -- `MMW̄`
    ⟨.T, [.aaB, .bbAB, .abAB]⟩, -- `MZW̲`
    ⟨.T, [.aaB, .bbAB, .bbAB]⟩, -- `MMW̲`
    ⟨.S, [.abAB, .abBA]⟩, -- `ZN`
    ⟨.S, [.aaA, .bbA]⟩, -- `W̄M̄`
    ⟨.S, [.aaB, .bbB]⟩, -- `W̲M̲`
    ⟨.S, [.aaAB, .bbA]⟩, -- `WM̄`
    ⟨.S, [.aaAB, .bbB]⟩, -- `WM̲`
    ⟨.S, [.aaAB, .abAB]⟩, -- `WZ`
    ⟨.S, [.aaAB, .abBA]⟩, -- `WN`
    ⟨.S, [.aaAB, .aaAB]⟩, -- `WW`
    ⟨.S, [.aaA, .bbAB]⟩, -- `MW̄`
    ⟨.S, [.aaB, .bbAB]⟩, -- `MW̲`
    ⟨.S, [.bbAB, .abAB]⟩, -- `MZ`
    ⟨.S, [.bbAB, .abBA]⟩, -- `MN`
    ⟨.S, [.bbAB, .bbAB]⟩, -- `MM` (printed `S` in the source)
    ⟨.M, [.aaB, .bbA, .abAB, .abAB]⟩, -- `ZZW̲M̄`
    ⟨.M, [.aaA, .bbB, .abBA, .abBA]⟩, -- `NNW̄M̲`
    ⟨.N, [.aaB, .bbA, .abAB]⟩, -- `ZW̲M̄`
    ⟨.N, [.aaB, .abAB, .abAB]⟩, -- `ZZW̲`
    ⟨.N, [.bbA, .abAB, .abAB]⟩, -- `ZZM̄`
    ⟨.N, [.aaA, .bbB, .abBA]⟩, -- `NW̄M̲`
    ⟨.N, [.aaA, .abBA, .abBA]⟩, -- `NNW̄`
    ⟨.N, [.bbB, .abBA, .abBA]⟩] -- `NNM̲`

/-- The greatest number of copies of the group `g` that `avail` paths of each type allow: the
greatest `k` such that, for each type, `k` times the number of sources of that type is at most
the number of paths of that type. -/
def RecombinationGroup.maxCopies (g : RecombinationGroup) (avail : PathType → ℕ) : ℕ :=
  Nat.findGreatest (fun k => ∀ τ, k * g.sources.count τ ≤ avail τ) (∑ τ, avail τ)

/-- The groups of the list applied greedily, in order, to `avail` paths of each type: each group
as often as the paths left by the groups before it allow (`maxCopies`). The result lists the
number of copies of each group. -/
def greedyCopies : List RecombinationGroup → (PathType → ℕ) → List ℕ
  | [], _ => []
  | g :: gs, avail =>
    g.maxCopies avail :: greedyCopies gs fun τ => avail τ - g.maxCopies avail * g.sources.count τ

/-- The number of groups of the family `f` used when the groups of `table3` are applied greedily
(`greedyCopies`) to `avail` paths of each type: the source's `P`, `Q`, `T`, `S`, `M` or `N`. -/
def familyCount (avail : PathType → ℕ) (f : Family) : ℕ :=
  (((table3.zip (greedyCopies table3 avail)).filter fun x => x.1.family = f).map (·.2)).sum

/-- The deduction `δ = 2P + 3Q + 2T + S + 2M + N` of Theorem 1 of Bohnenkämper, Braga, Doerr and
Stoye (2021), for `avail` paths of each type, where `P, Q, T, S, M, N` count the groups of each
family of Table 3 applied greedily (`familyCount`). -/
def deduction (avail : PathType → ℕ) : ℕ :=
  2 * familyCount avail .P + 3 * familyCount avail .Q + 2 * familyCount avail .T +
    familyCount avail .S + 2 * familyCount avail .M + familyCount avail .N

end Domains.Biology.ComputationalBiology.DCJIndelRecombinations
