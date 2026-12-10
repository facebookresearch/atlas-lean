/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.PCPUndecidable
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Disjoint

@[expose] public section

namespace Cslib.Decidability.ArrayInsertionPSystem

/-- A nonblank cell: its integer position and its alphabet symbol. -/
abbrev Cell := ℤ × ℕ

/-- A finite array representative. Valid representatives have at most one symbol per position. -/
abbrev ArrayRep := Finset Cell

/-- Translate every occupied position by the same integer. -/
def translate (t : ℤ) (a : ArrayRep) : ArrayRep :=
  a.image fun c => (t + c.1, c.2)

theorem translate_zero (a : ArrayRep) : translate 0 a = a := by
  simp [translate]

theorem translate_add (s t : ℤ) (a : ArrayRep) :
    translate s (translate t a) = translate (s + t) a := by
  simp [translate, Finset.image_image, Function.comp_def, add_assoc]

/-- Arrays are identified under translation; the finite set forgets the order of cells. -/
def translationSetoid : Setoid ArrayRep where
  r a b := ∃ t : ℤ, b = translate t a
  iseqv := ⟨fun a => ⟨0, (translate_zero a).symm⟩,
    fun {a b} ⟨t, h⟩ => ⟨-t, by simp [h, translate_add, translate_zero]⟩,
    fun {a b c} ⟨s, h₁⟩ ⟨t, h₂⟩ => ⟨t + s, by simp [h₂, h₁, translate_add]⟩⟩

/-- A one-dimensional array up to translation, with all unlisted positions blank. -/
abbrev Array1D := Quotient translationSetoid

/-- A cell in a finite rule domain; `none` denotes the blank symbol. -/
abbrev RuleCell := ℤ × Option ℕ

/-- The full domain of a rule array, including positions assigned the blank symbol. -/
def domain (a : List RuleCell) : Finset ℤ := (a.map Prod.fst).toFinset

/-- The nonblank shape and symbols of a rule array. -/
def occupied (a : List RuleCell) : ArrayRep :=
  (a.filterMap fun c => c.2.map fun x => (c.1, x)).toFinset

/-- Routing targets: `none` is here, `some none` is out, and `some (some h)` is into `h`.
The untargeted `in` is omitted; Lemma 3 uses only named inner targets and `out`. -/
abbrev Target := Option (Option ℕ)

/-- An insertion rule `((W₁, A₁), (W₂, A₂))`, its source membrane, and its target.
Both finite domains retain blank cells, with `Aᵢ` valued in the alphabet plus blank. -/
abbrev Rule := (List RuleCell × List RuleCell) × ℕ × Target

/-- Finite system data: alphabet size, terminal symbols, membrane parents, axiom, rules,
and initial membrane. Membrane `0` is the skin, and parents precede their children.
Lists, products, integers, naturals and options use Mathlib's primitive recursive encodings. -/
abbrev System := ℕ × List ℕ × List ℕ × List Cell × List Rule × ℕ

/-- The parent of a membrane; the skin is its own parent. -/
def parent (parents : List ℕ) (h : ℕ) : ℕ := parents.getD h 0

/-- Valid finite rule domains over the alphabet `0, …, n - 1`, including blank positions. -/
def ValidCells (n : ℕ) (a : List RuleCell) : Prop :=
  (a.map Prod.fst).Nodup ∧ ∀ c ∈ a, ∀ x ∈ c.2, x < n

/-- Valid finite-map syntax for the axiom's nonblank cells. -/
def ValidArrayCells (n : ℕ) (a : List Cell) : Prop :=
  (a.map Prod.fst).Nodup ∧ ∀ c ∈ a, c.2 < n

/-- Legal routing in the membrane tree. Out moves from a nonskin membrane to its parent;
named `in_h` moves to an immediate child. Untargeted `in` is omitted as in `Target`. -/
def Routes (parents : List ℕ) (h : ℕ) (target : Target) (h' : ℕ) : Prop :=
  match target with
  | none => h' = h
  | some none => h ≠ 0 ∧ h' = parent parents h
  | some (some j) => j < parents.length ∧ j ≠ 0 ∧ parent parents j = h ∧ h' = j

/-- Well-formed insertion-only systems: a finite nonempty alphabet and terminal subset,
a rooted membrane tree, a finite axiom, and finite rules with disjoint full domains `W₁`, `W₂`
and nonempty union of nonblank shapes. The parent numbering labels finite rooted trees. -/
def WellFormed : System → Prop
  | (n, terminals, parents, seed, rules, initial) =>
    0 < n ∧ (∀ x ∈ terminals, x < n) ∧ parents ≠ [] ∧ parent parents 0 = 0 ∧
      (∀ h, 0 < h → h < parents.length → parent parents h < h) ∧
      initial < parents.length ∧ ValidArrayCells n seed ∧
      ∀ r ∈ rules, ValidCells n r.1.1 ∧ ValidCells n r.1.2 ∧
        Disjoint (domain r.1.1) (domain r.1.2) ∧
        (occupied r.1.1 ∪ occupied r.1.2).Nonempty ∧
        r.2.1 < parents.length ∧ ∃ h', Routes parents r.2.1 r.2.2 h'

/-- Height counts nesting edges: the skin has depth zero and its children have depth one. -/
def HeightAtMost (k : ℕ) : System → Prop
  | (_, _, parents, _, _, _) =>
    ∀ h, h < parents.length → (parent parents)^[k] h = 0

/-- On a nonempty array, match every translated context cell, including required blanks,
require the full translated insertion domain to be blank, and insert its nonblank cells.
Occupied cells outside the rule are preserved. -/
def Inserts (r : List RuleCell × List RuleCell) (a b : ArrayRep) : Prop :=
  a.Nonempty ∧ ∃ t : ℤ,
    (∀ c ∈ r.1, match c.2 with
      | none => t + c.1 ∉ a.image Prod.fst
      | some x => (t + c.1, x) ∈ a) ∧
    Disjoint ((domain r.2).image fun i => t + i) (a.image Prod.fst) ∧
    b = a ∪ translate t (occupied r.2)

/-- A configuration contains one current membrane and one current array. -/
abbrev Configuration := ℕ × ArrayRep

/-- A sequential computation step applies one insertion rule in the current membrane,
then routes the resulting array. -/
def Step : System → Configuration → Configuration → Prop
  | (_, _, parents, _, rules, _), c, c' =>
    ∃ r ∈ rules, r.2.1 = c.1 ∧ Inserts r.1 c.2 c'.2 ∧
      Routes parents c.1 r.2.2 c'.1

/-- Terminal results of halting computations, taken up to translation. A zero-step
computation contributes only when its initial configuration is already terminal and halted. -/
def terminalLanguage : System → Set Array1D
  | p@(_, terminals, _, seed, _, initial) =>
    {a | ∃ c : Configuration,
      Relation.ReflTransGen (Step p) (initial, seed.toFinset) c ∧
      (¬∃ c', Step p c c') ∧ (∀ x ∈ c.2, x.2 ∈ terminals) ∧
      Quotient.mk translationSetoid c.2 = a}

/-- **Emptiness of one-dimensional array insertion P systems is undecidable.** For every
height bound `k ≥ 1`, no multi-stack-machine-decidable predicate agrees with terminal-language
emptiness on all well-formed sequential insertion-only systems of height at most `k`.
The input is finite system syntax with its standard primitive recursive encoding; correctness
is required only on valid inputs within the height bound. Arrays are finite maps on `ℤ`
modulo translation, and acceptance requires a terminal array and a halted computation.
The alphabet is nonempty. Rules use the full `((W₁, A₁), (W₂, A₂))` form, including blank
context cells, disjoint domains and `shape(A₁) ∪ shape(A₂) ≠ ∅`; steps require nonempty arrays.
Only `here`, `out` and named `in_h` are modeled, since Lemma 3 uses only named targets.

Source: R. Freund, S. Ivanov, M. Oswald and K. G. Subramanian,
"One-dimensional Array Grammars and P Systems with Array Insertion and Deletion Rules",
EPTCS 128 (2013), pp. 62–75, doi:10.4204/EPTCS.128.14, arXiv:1309.1268v1,
Sections 2–3 and Lemma 3. The abstract and Lemma 3 give insertion-only undecidability;
Corollary 4 states the variant also allowing deletion. Lemma 3 reduces PCP to nonemptiness
using a skin with immediate children. Its undecidable source problem is
`Cslib.Decidability.exists_not_tm2Decidable_pcp`. -/
public theorem_wanted arrayInsertionPSystem_emptiness_undecidable (k : ℕ) (hk : 1 ≤ k) :
    ¬∃ p : System → Prop, TM2Decidable p ∧
      ∀ s : System, WellFormed s → HeightAtMost k s → (p s ↔ terminalLanguage s = ∅)

end Cslib.Decidability.ArrayInsertionPSystem
