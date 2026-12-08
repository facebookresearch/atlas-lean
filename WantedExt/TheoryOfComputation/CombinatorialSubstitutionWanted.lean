/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Zip
public import Mathlib.Data.Set.Finite.Basic

/-!
# Combinatorial substitutions

A specification of the substitution operations, consistency, and non-overlapping.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.CombinatorialSubstitutionWanted

/-- Positions in the integer lattice. -/
abbrev Vector (d : ℕ) := Fin d → ℤ

/-- A lattice position and a cell type. -/
abbrev Cell (d : ℕ) (A : Type u) := Vector d × A

/-- A finite set of cells with at most one cell at each position. -/
structure Pattern (d : ℕ) (A : Type u) where
  cells : Set (Cell d A)
  finite : cells.Finite
  distinct : Set.InjOn Prod.fst cells

/-- The occupied lattice positions of a pattern. -/
def support {d : ℕ} {A : Type u} (P : Pattern d A) : Set (Vector d) :=
  Prod.fst '' P.cells

/-- Translation changes positions and preserves cell types. -/
def translateCells {d : ℕ} {A : Type u} (v : Vector d)
    (P : Set (Cell d A)) : Set (Cell d A) :=
  (fun c => (v + c.1, c.2)) '' P

/-- A concatenation rule `(source, target, input) ↦ output`. -/
structure Rule (d : ℕ) (A : Type u) where
  source : A
  target : A
  input : Vector d
  output : Vector d

/-- Base patterns and finitely many deterministic, singly oriented concatenation rules. -/
structure Substitution (d : ℕ) (A : Type u) where
  base : A → Pattern d A
  rules : Set (Rule d A)
  finite : rules.Finite
  startingDistinct : ∀ r ∈ rules,
    Set.InjOn Prod.fst ({(0, r.source), (r.input, r.target)} : Set (Cell d A))
  deterministic : ∀ r ∈ rules, ∀ s ∈ rules,
    r.source = s.source → r.target = s.target → r.input = s.input → r.output = s.output
  noReverse : ∀ r ∈ rules, ∀ s ∈ rules,
    ¬(s.source = r.target ∧ s.target = r.source ∧ s.input = -r.input)

/-- A rule displacement, with the output negated when the rule is traversed backwards. -/
def RuleVector {d : ℕ} {A : Type u} (σ : Substitution d A)
    (c c' : Cell d A) (v : Vector d) : Prop :=
  (∃ r ∈ σ.rules,
    r.source = c.2 ∧ r.target = c'.2 ∧ r.input = c'.1 - c.1 ∧ v = r.output) ∨
  (∃ r ∈ σ.rules,
    r.source = c'.2 ∧ r.target = c.2 ∧ r.input = c.1 - c'.1 ∧ v = -r.output)

/-- A path with specified endpoints whose cells all belong to the pattern. -/
def Joins {d : ℕ} {A : Type u} (isPath : List (Cell d A) → Prop)
    (P : Pattern d A) (γ : List (Cell d A)) (c c' : Cell d A) : Prop :=
  isPath γ ∧ γ.head? = some c ∧ γ.getLast? = some c' ∧ ∀ a ∈ γ, a ∈ P.cells

/-- A signed coordinate unit vector; in dimension two these are the four domino offsets. -/
def UnitOffset {d : ℕ} (v : Vector d) : Prop :=
  ∃ i : Fin d, v = Pi.single i 1 ∨ v = -Pi.single i 1

/-- The operations of a combinatorial substitution, with their defining specifications.
The predicates on individual patterns include coveredness; the global predicates quantify over
all covered patterns. Rule and image vectors are partial, with no displacement for a missing rule.
-/
structure Semantics {d : ℕ} {A : Type u} (σ : Substitution d A) where
  translate : Vector d → Pattern d A → Pattern d A
  translate_spec : ∀ v P, (translate v P).cells = translateCells v P.cells
  baseOnCell : Cell d A → Pattern d A
  baseOnCell_spec : ∀ c, baseOnCell c = σ.base c.2
  ruleVector : Cell d A → Cell d A → Option (Vector d)
  ruleVector_spec : ∀ c c' v, ruleVector c c' = some v ↔ RuleVector σ c c' v
  startingPatterns : Set (Pattern d A)
  startingPatterns_spec : ∀ P, P ∈ startingPatterns ↔
    ∃ r ∈ σ.rules, P.cells = {(0, r.source), (r.input, r.target)}
  isPath : List (Cell d A) → Prop
  isPath_spec : ∀ γ, isPath γ ↔
    γ ≠ [] ∧
    (∀ c ∈ γ, ∀ c' ∈ γ, c.1 = c'.1 → c = c') ∧
    (∀ e ∈ γ.zip γ.tail, ∃ P ∈ startingPatterns, ∃ v,
      ({e.1, e.2} : Set (Cell d A)) = (translate v P).cells)
  imageVector : List (Cell d A) → Option (Vector d)
  imageVector_spec : ∀ γ, imageVector γ =
    (γ.zip γ.tail).foldlM (fun w e => (ruleVector e.1 e.2).map (w + ·)) 0
  imageVector_defined : ∀ γ, isPath γ → ∃ v, imageVector γ = some v
  covered : Pattern d A → Prop
  covered_spec : ∀ P, covered P ↔
    ∀ c ∈ P.cells, ∀ c' ∈ P.cells, ∃ γ, Joins isPath P γ c c'
  consistentOn : Pattern d A → Prop
  consistentOn_spec : ∀ P, consistentOn P ↔ covered P ∧
    ∀ c ∈ P.cells, ∀ c' ∈ P.cells, ∀ γ δ,
      Joins isPath P γ c c' → Joins isPath P δ c c' → imageVector γ = imageVector δ
  nonOverlappingOn : Pattern d A → Prop
  nonOverlappingOn_spec : ∀ P, nonOverlappingOn P ↔ covered P ∧
    ∀ c ∈ P.cells, ∀ c' ∈ P.cells, c ≠ c' → ∀ γ,
      Joins isPath P γ c c' → ∀ v, imageVector γ = some v →
        Disjoint (support (baseOnCell c))
          ((fun w => v + w) '' support (baseOnCell c'))
  consistent : Prop
  consistent_spec : consistent ↔ ∀ P, covered P → consistentOn P
  nonOverlapping : Prop
  nonOverlapping_spec : nonOverlapping ↔ ∀ P, covered P → nonOverlappingOn P
  domino : Prop
  domino_spec : domino ↔ d = 2 ∧ ∀ r ∈ σ.rules, UnitOffset r.input
  dominoToDomino : Prop
  dominoToDomino_spec : dominoToDomino ↔ domino ∧ ∀ r ∈ σ.rules,
    UnitOffset r.output ∧
      (∃ t : A, (σ.base r.source).cells = {(0, t)}) ∧
      (∃ t : A, (σ.base r.target).cells = {(0, t)})

/-- **Combinatorial substitutions, consistency and non-overlapping.** For an arbitrary
alphabet `A` and dimension `d ≥ 1`, construct the semantics of every substitution with finite
base patterns at distinct positions and finitely many deterministic concatenation rules excluding
reversed left-hand sides. The requirement that starting pairs are patterns is explicit in
`Substitution.startingDistinct`, applying the source's distinct-position condition to left-hand
sides as well as base patterns. The base image of a cell ignores its position. Rules give signed
image displacements, starting pairs generate paths, and path image vectors sum those displacements.
Paths may revisit cells, but cells at the same position must agree. Covered patterns connect every
pair of cells. Consistency compares all paths with the same endpoints; non-overlapping requires
disjoint translated base supports for every path between distinct cells, without assuming
consistency. Both global properties range over all covered patterns. Domino substitutions have
dimension two and signed unit source offsets. Domino-to-domino substitutions also have signed unit
output offsets and singleton base images at the origin for both types in each rule; types in no
rule are unrestricted. The alphabet need not be finite or inhabited.

The image construction up to translation and the domino-complete decidability results are
background results, rather than additional assertions of this definition.

Source: T. Jolivet and J. Kari, "Consistency of multidimensional combinatorial substitutions",
Theoretical Computer Science 454 (2012), 178–188, doi:10.1016/j.tcs.2012.03.050;
arXiv:1112.1841v2, Section 2 (definitions), Section 4 (background decidability results). -/
def_wanted combinatorialSubstitution (d : ℕ) (hd : 1 ≤ d) (A : Type u)
    (σ : Substitution d A) : Semantics σ

end Cslib.CombinatorialSubstitutionWanted
