/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Algebraic.Strictification.Strings

/-!
# Associations with arbitrary inserted units

A binary term carries its original endpoints. Its flattening discards unit
leaves but retains every generating arrow in order. Associations of a fixed
string are the terms having precisely that flattening. In particular, units
may be repeated at any boundary, including both ends and the empty string.

The standard term has no unit leaves for a nonempty string. It is right
associated in chronological order, hence left associated in Gurski's
reversed tensor order. A singleton evaluates to its given arrow, and only
the empty string evaluates to the unit object.
-/

@[expose] public section

namespace CategoryTheory.Gurski.StringStrictification

universe u v u' v'

variable {B : Type u} [Quiver.{v} B]

/-- Binary association syntax, retaining arbitrary inserted unit objects. -/
inductive Term : B → B → Type max u v
  /-- A given arrow occurs as a single generating leaf. -/
  | atom {a b : B} (f : a ⟶ b) : Term a b
  /-- A unit leaf at its exact boundary object. -/
  | unit (a : B) : Term a a
  /-- A binary composition with its genuine middle endpoint. -/
  | comp {a b c : B} (p : Term a b) (q : Term b c) : Term a c

namespace Term

open Quiver

variable {a b c d : B}

/-- Forget parentheses and inserted units while retaining the ordered arrows. -/
def flatten : ∀ {a b : B}, Term a b → Word a b
  | _, _, .atom f => f.toPath
  | _, _, .unit _ => Path.nil
  | _, _, .comp p q => p.flatten.comp q.flatten

/-- The number of generating arrows, independent of inserted units. -/
def atoms : ∀ {a b : B}, Term a b → Nat
  | _, _, .atom _ => 1
  | _, _, .unit _ => 0
  | _, _, .comp p q => p.atoms + q.atoms

/-- The number of retained unit leaves. -/
def units : ∀ {a b : B}, Term a b → Nat
  | _, _, .atom _ => 0
  | _, _, .unit _ => 1
  | _, _, .comp p q => p.units + q.units

/-- The number of binary composition nodes. -/
def nodes : ∀ {a b : B}, Term a b → Nat
  | _, _, .atom _ => 0
  | _, _, .unit _ => 0
  | _, _, .comp p q => p.nodes + q.nodes + 1

/-- Flattening loses exactly the units and parentheses. -/
@[simp] theorem length_flatten (p : Term a b) : p.flatten.length = p.atoms := by
  induction p with
  | atom f => rfl
  | unit a => rfl
  | comp p q ihp ihq => simp [flatten, atoms, ihp, ihq]

/-- Every term is a nonempty binary tree, including unit-only terms. -/
theorem leaves_eq_nodes_add_one (p : Term a b) : p.atoms + p.units = p.nodes + 1 := by
  induction p with
  | atom f => rfl
  | unit a => rfl
  | comp p q ihp ihq =>
    simp only [atoms, units, nodes]
    calc
      (p.atoms + q.atoms) + (p.units + q.units) =
          (p.atoms + p.units) + (q.atoms + q.units) := by
        simp only [Nat.add_assoc, Nat.add_left_comm]
      _ = (p.nodes + 1) + (q.nodes + 1) := congrArg₂ Nat.add ihp ihq
      _ = (p.nodes + q.nodes + 1) + 1 := by
        simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Prefix a final term by a path with Gurski's fixed leftward tensor bias. -/
def standardAux : ∀ {a b c : B}, Word a b → Term b c → Term a c
  | _, _, _, .nil, q => q
  | _, _, _, .cons p f, q => standardAux p (.comp (.atom f) q)

/-- The exact standard association, with the empty and singleton cases separated. -/
def standard : ∀ {a b : B}, Word a b → Term a b
  | a, _, .nil => .unit a
  | _, _, .cons p f => standardAux p (.atom f)

@[simp] theorem standard_nil (a : B) : standard (Path.nil : Word a a) = .unit a := rfl

@[simp] theorem standard_singleton (f : a ⟶ b) : standard f.toPath = .atom f := by
  simp only [Quiver.Hom.toPath, standard, standardAux]

/-- The standard term for two arrows is their one binary composite. -/
@[simp] theorem standard_pair (f : a ⟶ b) (g : b ⟶ c) :
    standard (f.toPath.cons g) = .comp (.atom f) (.atom g) := by
  simp only [Quiver.Hom.toPath, standard, standardAux]

/-- Three chronological arrows have the source's left-associated tensor value. -/
@[simp] theorem standard_triple (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    standard ((f.toPath.cons g).cons h) =
      .comp (.atom f) (.comp (.atom g) (.atom h)) := by
  simp only [Quiver.Hom.toPath, standard, standardAux]

/-- Prefix evaluation respects the existing path concatenation. -/
theorem standardAux_comp (p : Word a b) (q : Word b c) (r : Term c d) :
    standardAux (p.comp q) r = standardAux p (standardAux q r) := by
  induction q generalizing d with
  | nil => simp only [Path.comp_nil, standardAux]
  | cons q f ih =>
      simpa only [Path.comp_cons, standardAux] using ih (.comp (.atom f) r)

/-- Standard prefixing preserves the literal flattened order. -/
@[simp] theorem flatten_standardAux (p : Word a b) (q : Term b c) :
    (standardAux p q).flatten = p.comp q.flatten := by
  induction p generalizing c with
  | nil => simp [standardAux]
  | cons p f ih =>
    rw [standardAux, ih]
    simp [flatten, ← Path.comp_assoc]

/-- Standard evaluation is an association of the original string. -/
@[simp] theorem flatten_standard (p : Word a b) : (standard p).flatten = p := by
  cases p with
  | nil => rfl
  | cons p f => simp [standard, flatten]

/-- Prefixing adds precisely the generating arrows in that prefix. -/
@[simp] theorem atoms_standardAux (p : Word a b) (q : Term b c) :
    (standardAux p q).atoms = p.length + q.atoms := by
  induction p generalizing c with
  | nil => simp only [standardAux, Path.length_nil, Nat.zero_add]
  | cons p f ih => simp [standardAux, atoms, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Standard evaluation retains every arrow exactly once. -/
@[simp] theorem atoms_standard (p : Word a b) : (standard p).atoms = p.length := by
  rw [← length_flatten, flatten_standard]

/-- Prefixing uses no inserted units. -/
@[simp] theorem units_standardAux (p : Word a b) (q : Term b c) :
    (standardAux p q).units = q.units := by
  induction p generalizing c with
  | nil => simp only [standardAux]
  | cons p f ih => simpa [standardAux, units] using ih (.comp (.atom f) q)

/-- No unit is appended to a nonempty standard string. -/
@[simp] theorem units_standard_cons (p : Word a b) (f : b ⟶ c) :
    (standard (p.cons f)).units = 0 := by simp [standard, units]

/-- The empty standard string has one specified unit leaf. -/
theorem units_standard_nil (a : B) :
    (standard (Path.nil : Word a a)).units = 1 := rfl

/-- An arbitrary positive number of units can be retained at one boundary. -/
def unitCopies (a : B) : Nat → Term a a
  | 0 => .unit a
  | n + 1 => .comp (.unit a) (unitCopies a n)

@[simp] theorem flatten_unitCopies (a : B) (n : Nat) :
    (unitCopies a n).flatten = Path.nil := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unitCopies, flatten, ih]

@[simp] theorem units_unitCopies (a : B) (n : Nat) :
    (unitCopies a n).units = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unitCopies, units, ih, Nat.add_comm]

/-- Insert an arbitrary unit-only term before a given association. -/
def insertInitialUnits (n : Nat) (p : Term a b) : Term a b :=
  .comp (unitCopies a n) p

/-- Insert an arbitrary unit-only term after a given association. -/
def insertFinalUnits (p : Term a b) (n : Nat) : Term a b :=
  .comp p (unitCopies b n)

@[simp] theorem flatten_insertInitialUnits (n : Nat) (p : Term a b) :
    (p.insertInitialUnits n).flatten = p.flatten := by simp [insertInitialUnits, flatten]

@[simp] theorem flatten_insertFinalUnits (p : Term a b) (n : Nat) :
    (p.insertFinalUnits n).flatten = p.flatten := by simp [insertFinalUnits, flatten]

/-- Relabeling uses the given arrow map and preserves every unit and binary node. -/
def map {C : Type u'} [Quiver.{v'} C] (F : Prefunctor B C) :
    ∀ {a b : B}, Term a b → Term (F.obj a) (F.obj b)
  | _, _, .atom f => .atom (F.map f)
  | _, _, .unit a => .unit (F.obj a)
  | _, _, .comp p q => .comp (map F p) (map F q)

/-- Relabeling does not change the number of generating leaves. -/
@[simp] theorem atoms_map {C : Type u'} [Quiver.{v'} C] (F : Prefunctor B C)
    (p : Term a b) : (map F p).atoms = p.atoms := by
  induction p with
  | atom f => rfl
  | unit a => rfl
  | comp p q ihp ihq => simp [map, atoms, ihp, ihq]

/-- Relabeling does not silently normalize away the unit choices. -/
@[simp] theorem units_map {C : Type u'} [Quiver.{v'} C] (F : Prefunctor B C)
    (p : Term a b) : (map F p).units = p.units := by
  induction p with
  | atom f => rfl
  | unit a => rfl
  | comp p q ihp ihq => simp [map, units, ihp, ihq]

/-- Relabeling preserves the actual chosen binary tree. -/
@[simp] theorem nodes_map {C : Type u'} [Quiver.{v'} C] (F : Prefunctor B C)
    (p : Term a b) : (map F p).nodes = p.nodes := by
  induction p with
  | atom f => rfl
  | unit a => rfl
  | comp p q ihp ihq => simp [map, nodes, ihp, ihq]

end Term

/-- A source association is a binary term with precisely the required underlying string. -/
def Association {a b : B} (s : Word a b) := {p : Term a b // p.flatten = s}

namespace Association

open Quiver

variable {a b c : B} {s : Word a b}

/-- The prescribed standard association exists for every string, including the empty one. -/
def standard (s : Word a b) : Association s :=
  ⟨Term.standard s, Term.flatten_standard s⟩

/-- Every association uses exactly the original number of arrows. -/
theorem atoms_eq (p : Association s) : p.val.atoms = s.length := by
  rw [← Term.length_flatten, p.property]

/-- Unit insertion at the initial boundary gives another association of the same string. -/
def insertInitialUnits (n : Nat) (p : Association s) : Association s :=
  ⟨p.val.insertInitialUnits n, by simp [p.property]⟩

/-- Unit insertion at the final boundary gives another association of the same string. -/
def insertFinalUnits (p : Association s) (n : Nat) : Association s :=
  ⟨p.val.insertFinalUnits n, by simp [p.property]⟩

/-- Associations compose without choosing a new association for the concatenated word. -/
def comp {t : Word b c} (p : Association s) (q : Association t) : Association (s.comp t) :=
  ⟨.comp p.val q.val, by simp [Term.flatten, p.property, q.property]⟩

@[simp] theorem standard_val (s : Word a b) : (standard s).val = Term.standard s := rfl

@[simp] theorem comp_val {t : Word b c} (p : Association s) (q : Association t) :
    (p.comp q).val = .comp p.val q.val := rfl

end Association

end CategoryTheory.Gurski.StringStrictification

#print axioms CategoryTheory.Gurski.StringStrictification.Term.flatten_standard
#print axioms CategoryTheory.Gurski.StringStrictification.Term.units_standard_cons
#print axioms CategoryTheory.Gurski.StringStrictification.Association.standard
