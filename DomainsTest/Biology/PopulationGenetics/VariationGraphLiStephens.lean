/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.VariationGraphLiStephens
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the Li–Stephens recombination likelihood on variation graphs

The main model has oriented nodes `0, 1, 2` with `1, 2, 1` base pairs, the haplotype
`h = 0, 1, 2, …` and three reference paths `[0, 1, 2]`, `[1, 1, 2]` (which visits node `1`
twice) and `[2]`:

* node `0` carries the position `(0, 0)`; node `1` carries `(0, 1)`, `(1, 0)`, `(1, 1)`; node `2`
  carries `(0, 2)`, `(1, 2)`, `(2, 0)`;
* the classes are `S^0_1 = {(0, 1)}`, `S^1_1 = {(1, 0), (1, 1)}`, and `S^0_2 = {(0, 2)}`,
  `S^1_2 = {(1, 2)}`, `S^2_2 = {(2, 0)}`;
* with `ρ = 2`, the prefix weights at node `1` are `1 + 2ρ² = 9` on `(0, 1)` and
  `2ρ + ρ² = 8` on `(1, 0)` and `(1, 1)`; at node `2` the class weights are `41`, `42`, `50`.

A second cohort without the path `[2]` has no new class at node `2`, a third model with two
positions on a node of two base pairs tests the first node, the label lengths `1, 2, 3` give node
`2` three base pairs (class weights `1105`, `1106`, `1114` at `ρ = 2`, equal to the mosaic sums),
and a path of five nodes tests the previous position.
-/

@[expose] public section

namespace DomainsTest.Biology.PopulationGenetics.VariationGraphLiStephens

open Domains.Biology.PopulationGenetics.VariationGraphLiStephens

/-- Three reference paths over the oriented nodes `0, 1, 2`. -/
def cohort : Fin 3 → List (Fin 3) := ![[0, 1, 2], [1, 1, 2], [2]]

/-- The haplotype `0, 1, 2, 0, 1, …`. -/
def hap : ℕ → Fin 3 := fun i => ⟨i % 3, Nat.mod_lt _ (by decide)⟩

/-- Label lengths: `1`, `2` and `1` base pairs. -/
def lens : Fin 3 → ℕ := ![1, 2, 1]

/-- A cohort position of `cohort`. -/
def pos (p : Fin 3) (k : ℕ) (hk : k < posBound cohort := by decide) : Pos cohort := (p, ⟨k, hk⟩)

/-- The cohort without the path `[2]`. -/
def cohort₂ : Fin 2 → List (Fin 3) := ![[0, 1, 2], [1, 1, 2]]

/-- Two reference paths that both start on node `0`. -/
def cohort₃ : Fin 2 → List (Fin 3) := ![[0, 1], [0, 2]]

/-- Label lengths `2, 1, 1`. -/
def lens₃ : Fin 3 → ℕ := ![2, 1, 1]

/-- Label lengths `1, 2, 3`: node `2` has three base pairs. -/
def lens₄ : Fin 3 → ℕ := ![1, 2, 3]

/-- One reference path of five nodes. -/
def cohort₅ : Fin 1 → List (Fin 3) := ![[0, 1, 2, 0, 1]]

/-- A cohort position of `cohort₃`. -/
def pos₃ (p : Fin 2) (k : ℕ) (hk : k < posBound cohort₃ := by decide) : Pos cohort₃ :=
  (p, ⟨k, hk⟩)

/-- A map from the three base pairs of `h_1` to positions of `cohort`. -/
def mos1 (a b c : Pos cohort) : Fin ((baseSteps hap lens 1).length + 1) → Pos cohort :=
  fun t => ![a, b, c] (Fin.cast (by decide) t)

/-! ## Positions -/

example : posBound cohort = 3 := by decide

/-- The bound is the largest length, not the total length `3`. -/
example : posBound (![[0], [1, 2]] : Fin 2 → List (Fin 3)) = 2 := by decide

example : nodeAt cohort (pos 1 0) = some 1 := by decide

/-- Past the end of the path `[2]` there is no node. -/
example : nodeAt cohort (pos 2 1) = none := by decide

example : positionsOn cohort 1 = {pos 0 1, pos 1 0, pos 1 1} := by decide

example : positionsOn cohort 2 = {pos 0 2, pos 1 2, pos 2 0} := by decide

example : positionsOn cohort 0 = {pos 0 0} := by decide

example : prevPos cohort (pos 1 2) = pos 1 1 := by decide

example : prevPos cohort (pos 2 0) = pos 2 0 := by decide

/-- The previous position of `(0, 4)` is `(0, 3)`. -/
example : prevPos cohort₅ (0, ⟨4, by decide⟩) = (0, ⟨3, by decide⟩) := by decide

/-- At the first base pair of a node, copying advances along the same path. -/
example : Continues cohort true (pos 0 0) (pos 0 1) := by decide

example : ¬ Continues cohort true (pos 0 0) (pos 1 1) := by decide

example : ¬ Continues cohort true (pos 0 1) (pos 0 1) := by decide

/-- Inside a node, copying stays on the same position. -/
example : Continues cohort false (pos 1 1) (pos 1 1) := by decide

example : ¬ Continues cohort false (pos 1 0) (pos 1 1) := by decide

example : ¬ Continues cohort false (pos 1 1) (pos 0 1) := by decide

/-! ## Base pairs and mosaics -/

example : baseSteps hap lens 0 = [] := by decide

example : baseSteps hap lens 1 = [(1, true), (1, false)] := by decide

example : baseSteps hap lens 2 = [(1, true), (1, false), (2, true)] := by decide

example : baseSteps hap lens₃ 0 = [(0, false)] := by decide

example : baseSteps hap lens₃ 1 = [(0, false), (1, true)] := by decide

example : IsMosaic cohort hap lens 1 (mos1 (pos 0 0) (pos 1 0) (pos 1 1)) := by decide

/-- The first base pair must lie on `h 0 = 0`. -/
example : ¬ IsMosaic cohort hap lens 1 (mos1 (pos 1 0) (pos 0 1) (pos 0 1)) := by decide

/-- The second base pair must lie on `h 1 = 1`. -/
example : ¬ IsMosaic cohort hap lens 1 (mos1 (pos 0 0) (pos 0 2) (pos 0 1)) := by decide

example : recombinations cohort hap lens 1 (mos1 (pos 0 0) (pos 0 1) (pos 0 1)) = 0 := by decide

/-- One recombination inside node `1`. -/
example : recombinations cohort hap lens 1 (mos1 (pos 0 0) (pos 0 1) (pos 1 1)) = 1 := by decide

/-- One recombination at the entry of node `1`. -/
example : recombinations cohort hap lens 1 (mos1 (pos 0 0) (pos 1 1) (pos 1 1)) = 1 := by decide

/-- Moving to the second visit of node `1` by the same path is a recombination. -/
example : recombinations cohort hap lens 1 (mos1 (pos 0 0) (pos 1 0) (pos 1 1)) = 2 := by decide

example : recombinations cohort hap lens 1 (mos1 (pos 0 0) (pos 1 1) (pos 0 1)) = 2 := by decide

example : (mosaics cohort hap lens 1).card = 9 := by decide +kernel

example : (endingAt cohort hap lens 1 (pos 1 0)).card = 3 := by decide +kernel

example : mos1 (pos 0 0) (pos 0 1) (pos 1 0) ∈ endingAt cohort hap lens 1 (pos 1 0) := by
  decide +kernel

example : mos1 (pos 0 0) (pos 0 1) (pos 1 0) ∉ endingAt cohort hap lens 1 (pos 0 1) := by
  decide +kernel

/-! ## Probabilities -/

/-- With three haplotypes, `π_c = 1 - 2 π_r`. -/
example : stayProb 3 (3 : ℤ) = -5 := by decide

/-- With two haplotypes, `π_c = 1 - π_r`. -/
example : stayProb 2 (3 : ℤ) = -2 := by decide

/-- Two recombinations among three base pairs: `π_r² π_c`. -/
example :
    mosaicProb cohort hap lens (3 : ℤ) (-5) 1 (mos1 (pos 0 0) (pos 1 1) (pos 0 1)) = -45 := by
  decide

example :
    mosaicProb cohort hap lens (3 : ℤ) (-5) 1 (mos1 (pos 0 0) (pos 0 1) (pos 0 1)) = -125 := by
  decide

/-- With `π_r = 3` and `π_c = -5`: one mosaic with no recombination, four with one and four with
two give `(-5)³ + 4 · 3 · 25 + 4 · 9 · (-5) = -5`. -/
example : likelihood cohort hap lens (3 : ℤ) 1 = -5 := by decide +kernel

/-- The weights `ρ ^ R(x)` of the mosaics of `h_1` ending at `(0, 1)`: `1 + 2 · 2² = 9`. -/
example : prefixWeight cohort hap lens (2 : ℕ) 1 (pos 0 1) = 9 := by decide +kernel

/-- Ending at `(1, 0)`: `2 · 2 + 2² = 8`. -/
example : prefixWeight cohort hap lens (2 : ℕ) 1 (pos 1 0) = 8 := by decide +kernel

example : prefixWeight cohort hap lens (2 : ℕ) 1 (pos 1 1) = 8 := by decide +kernel

/-- No mosaic of `h_1` ends on node `2`. -/
example : prefixWeight cohort hap lens (2 : ℕ) 1 (pos 0 2) = 0 := by decide +kernel

/-- On a first node of two base pairs with two positions: `1 + ρ = 3`. -/
example : prefixWeight cohort₃ hap lens₃ (2 : ℕ) 0 (pos₃ 0 0) = 3 := by decide +kernel

/-! ## Classes -/

example : MatchesBack cohort hap 2 2 (pos 0 2) := by decide

/-- The path `[1, 1, 2]` does not match `0, 1, 2`. -/
example : ¬ MatchesBack cohort hap 2 2 (pos 1 2) := by decide

example : MatchesBack cohort hap 2 1 (pos 1 2) := by decide

/-- A match of two nodes cannot end at the first position of a path. -/
example : ¬ MatchesBack cohort hap 2 1 (pos 2 0) := by decide

example : ¬ MatchesBack cohort hap 1 2 (pos 0 1) := by decide

example : classSet cohort hap 1 1 = {pos 1 0, pos 1 1} := by decide

example : classSet cohort hap 0 1 = {pos 0 1} := by decide

example : classSet cohort hap 0 2 = {pos 0 2} := by decide

example : classSet cohort hap 1 2 = {pos 1 2} := by decide

example : classSet cohort hap 2 2 = {pos 2 0} := by decide

example : pos 0 2 ∉ classSet cohort hap 1 2 := by decide

example : matchCount cohort hap 0 2 = 1 := by decide

example : matchCount cohort hap 1 2 = 2 := by decide

example : matchCount cohort hap 2 2 = 3 := by decide

example : activeClasses cohort hap 2 = {0, 1, 2} := by decide

/-- Without the path `[2]`, node `2` has no new class. -/
example : activeClasses cohort₂ hap 2 = {0, 1} := by decide

example : classOf cohort hap 2 (pos 0 2) = 0 := by decide

example : classOf cohort hap 2 (pos 1 2) = 1 := by decide

example : classOf cohort hap 2 (pos 2 0) = 2 := by decide

example : classOf cohort hap 1 (pos 1 1) = 1 := by decide

/-! ## Class weights -/

example : classWeight cohort hap lens (2 : ℤ) 1 0 = 9 := by decide

example : classWeight cohort hap lens (2 : ℤ) 1 1 = 8 := by decide

/-- `ρ (A + B) - [a ≠ 2] R_1(a)` with `A + B = 9 + 8 + 8 = 25`. -/
example : classWeight cohort hap lens (2 : ℤ) 2 0 = 41 := by decide

example : classWeight cohort hap lens (2 : ℤ) 2 1 = 42 := by decide

/-- The new class at node `2`: `ρ (A + B) = 50`. -/
example : classWeight cohort hap lens (2 : ℤ) 2 2 = 50 := by decide

/-- With three base pairs on node `2` (`n = 2`, `w = 3`, `c₂ = 8`): the mosaic weights at node `2`
are `1105`, `1106` and `1114`, that is `ρ (1 + 2ρ)² · 25 - (8 · 17 + [a ≠ 2] R_1(a))`. -/
example : classWeight cohort hap lens₄ (2 : ℤ) 2 0 = 1105 := by decide

example : classWeight cohort hap lens₄ (2 : ℤ) 2 1 = 1106 := by decide

example : classWeight cohort hap lens₄ (2 : ℤ) 2 2 = 1114 := by decide

/-- The first node with two positions and two base pairs: `(1 - ρ + 2ρ)¹ = 3`. -/
example : classWeight cohort₃ hap lens₃ (2 : ℤ) 0 0 = 3 := by decide

/-! ## The main results on the test model -/

example : prefixWeight cohort hap lens (2 : ℤ) 2 (pos 1 2) = 42 := by
  rw [prefixWeight_eq_classWeight cohort hap lens (2 : ℤ) 2 1 _ (by decide)]
  decide

example : prefixWeight cohort hap lens (2 : ℤ) 2 (pos 2 0) = 50 := by
  rw [prefixWeight_eq_classWeight cohort hap lens (2 : ℤ) 2 2 _ (by decide)]
  decide

example : prefixWeight cohort hap lens₄ (2 : ℤ) 2 (pos 0 2) = 1105 := by
  rw [prefixWeight_eq_classWeight cohort hap lens₄ (2 : ℤ) 2 0 _ (by decide)]
  decide

example : (classSet cohort hap 1 2).card = matchCount cohort hap 1 2 - matchCount cohort hap 0 2 :=
  card_classSet_eq_sub cohort hap (by decide) (by decide)

example : ∃ e : endingAt cohort hap lens 1 (pos 1 0) ≃ endingAt cohort hap lens 1 (pos 1 1),
    ∀ x, recombinations cohort hap lens 1 (e x).1 = recombinations cohort hap lens 1 x.1 :=
  exists_recombinations_equiv cohort hap lens (a := 1) (by decide) (by decide)

/-! ## Boundary cases and a weight with `1 - ρ ≠ ±1` -/

/-- A backward match is no longer than the prefix: on the path `[0, 0]` both entries up to
`(0, 1)` agree with `h 0`, but `h` has no node before `h 0`. -/
example : ¬ MatchesBack (![[0, 0]] : Fin 1 → List (Fin 3)) hap 0 1 (0, ⟨1, by decide⟩) := by
  decide

/-- A backward match cannot start before the first position of a path, even when the
haplotype repeats a node. -/
example :
    ¬ MatchesBack (![[0]] : Fin 1 → List (Fin 3)) (fun _ => 0) 1 1 (0, ⟨0, by decide⟩) := by
  decide

/-- There is no class `S^a_b` with `a > b`. -/
example : classSet cohort hap 2 1 = ∅ := by decide

/-- At the first position of a path the match starts at the current node, even when the
haplotype repeats it. -/
example : classOf (![[0]] : Fin 1 → List (Fin 3)) (fun _ => 0) 1 (0, ⟨0, by decide⟩) = 1 := by
  decide

/-- With `ρ = 3` the powers of `1 - ρ = -2` differ for all exponents: the weight on `(0, 1)` is
`19`, equal to the mosaic sum. -/
example : classWeight cohort hap lens (3 : ℤ) 1 0 = 19 := by decide

example : prefixWeight cohort hap lens (3 : ℕ) 1 (pos 0 1) = 19 := by decide +kernel

end DomainsTest.Biology.PopulationGenetics.VariationGraphLiStephens
