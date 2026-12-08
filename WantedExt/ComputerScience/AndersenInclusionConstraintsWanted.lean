/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LambdaCalculus.ZeroCFA.Constraints
public import Mathlib.Data.Fintype.Sum

@[expose] public section

noncomputable section

namespace Cslib.Languages.PointerAnalysis.Andersen

open Cslib.Languages.LambdaCalculus.ZeroCFA (Constraint IsSolution leastSolution)

/-- Program-variable cells and distinct allocation-site cells. -/
abbrev Cell (Var Site : Type*) := Var ⊕ Site

/-- The six normalized pointer operations. In `alloc`, `none` denotes null and `some n`
denotes an integer initializer. -/
inductive Operation (Var Site : Type*) where
  | alloc (x : Var) (i : Site) (initial : Option Int)
  | addr (x₁ x₂ : Var)
  | copy (x₁ x₂ : Var)
  | load (x₁ x₂ : Var)
  | store (x₁ x₂ : Var)
  | null (x : Var)
  deriving DecidableEq

/-- Normalize an allocation initialized with the pointer value of `y`. -/
def normalizePointerAlloc {Var Site : Type*} (x : Var) (i : Site) (y : Var) :
    List (Operation Var Site) :=
  [.alloc x i none, .store x y]

/-- Enumerate the finite abstract-cell domain. -/
def allCells (Var Site : Type*) [Fintype Var] [Fintype Site] : List (Cell Var Site) :=
  (Finset.univ : Finset (Cell Var Site)).toList

/-- An operation's constraint generator, parameterized by the dereference-guard cells. -/
abbrev ConstraintGenerator (Var Site : Type*) :=
  List (Cell Var Site) → Operation Var Site →
    List (Constraint (Cell Var Site) (Cell Var Site))

/-- Collect every operation's constraints, irrespective of control flow. -/
def constraints {Var Site : Type*} (generate : ConstraintGenerator Var Site)
    (P : List (Operation Var Site)) (cells : List (Cell Var Site)) :
    List (Constraint (Cell Var Site) (Cell Var Site)) :=
  P.flatMap (generate cells)

/-- Whether `&x` occurs in the normalized program. -/
def addressTaken {Var Site : Type*} [DecidableEq Var]
    (P : List (Operation Var Site)) (x : Var) : Bool :=
  P.any fun op => match op with
    | .addr _ y => y == x
    | _ => false

/-- Dereference guards retain allocation cells and variables whose address is taken. -/
def dereferenceCells {Var Site : Type*} [Fintype Var] [Fintype Site] [DecidableEq Var]
    (P : List (Operation Var Site)) : List (Cell Var Site) :=
  (allCells Var Site).filter fun c => match c with
    | .inl x => addressTaken P x
    | .inr _ => true

/-- The points-to set of an abstract cell in the least solution. -/
def pointsTo {Var Site : Type*} [Fintype Var] [Fintype Site]
    (generate : ConstraintGenerator Var Site) (P : List (Operation Var Site))
    (p : Cell Var Site) : Set (Cell Var Site) :=
  leastSolution (constraints generate P (allCells Var Site)) p

/-- Satisfaction of the six normalized pointer operations. -/
def SatisfiesOperations {Var Site : Type*} (P : List (Operation Var Site))
    (σ : Cell Var Site → Set (Cell Var Site)) : Prop :=
  ∀ op ∈ P, match op with
    | .alloc x i _ => .inr i ∈ σ (.inl x)
    | .addr x₁ x₂ => .inl x₂ ∈ σ (.inl x₁)
    | .copy x₁ x₂ => σ (.inl x₂) ⊆ σ (.inl x₁)
    | .load x₁ x₂ => ∀ c, c ∈ σ (.inl x₂) → σ c ⊆ σ (.inl x₁)
    | .store x₁ x₂ => ∀ c, c ∈ σ (.inl x₁) → σ (.inl x₂) ⊆ σ c
    | .null _ => True

/-- The defining equations and solution semantics of an inclusion-constraint generator.
Copy inclusion uses all possible pointees, even when dereference guards are restricted. -/
def DefinesInclusionConstraints {Var Site : Type*}
    [Fintype Var] [Fintype Site] [DecidableEq Var]
    (generate : ConstraintGenerator Var Site) : Prop :=
  (∀ cells x i initial, generate cells (.alloc x i initial) = [.mem (.inr i) (.inl x)]) ∧
  (∀ cells x₁ x₂, generate cells (.addr x₁ x₂) = [.mem (.inl x₂) (.inl x₁)]) ∧
  (∀ cells x₁ x₂, generate cells (.copy x₁ x₂) =
    (allCells Var Site).map fun c => .cond c (.inl x₂) (.inl x₂) (.inl x₁)) ∧
  (∀ cells x₁ x₂, generate cells (.load x₁ x₂) =
    cells.map fun c => .cond c (.inl x₂) c (.inl x₁)) ∧
  (∀ cells x₁ x₂, generate cells (.store x₁ x₂) =
    cells.map fun c => .cond c (.inl x₁) (.inl x₂) c) ∧
  (∀ cells x, generate cells (.null x) = []) ∧
  (∀ (P : List (Operation Var Site)) (σ : Cell Var Site → Set (Cell Var Site)),
    IsSolution (constraints generate P (allCells Var Site)) σ ↔ SatisfiesOperations P σ) ∧
  (∀ (x : Var) (i : Site) (y : Var) (σ : Cell Var Site → Set (Cell Var Site)),
    IsSolution (constraints generate (normalizePointerAlloc x i y) (allCells Var Site)) σ ↔
      .inr i ∈ σ (.inl x) ∧ ∀ c, c ∈ σ (.inl x) → σ (.inl y) ⊆ σ c) ∧
  (∀ P : List (Operation Var Site),
    IsLeast {σ : Cell Var Site → Set (Cell Var Site) |
      IsSolution (constraints generate P (allCells Var Site)) σ} (pointsTo generate P)) ∧
  (∀ P : List (Operation Var Site),
    leastSolution (constraints generate P (dereferenceCells P)) = pointsTo generate P) ∧
  (∀ P Q : List (Operation Var Site), P.Perm Q →
    (∀ σ : Cell Var Site → Set (Cell Var Site),
      IsSolution (constraints generate P (allCells Var Site)) σ ↔
        IsSolution (constraints generate Q (allCells Var Site)) σ) ∧
    pointsTo generate P = pointsTo generate Q)

/-- **Andersen's inclusion constraints.** The operation-to-constraint generator, bundled with
its defining conditions, for finite program-variable and allocation-site domains. Abstract
cells are `Cell Var Site = Var ⊕ Site`, and each constraint variable ranges over sets of these
cells. The six operation equations in `DefinesInclusionConstraints` specify allocation-site
and address membership, copy inclusion, conditional load and store inclusions, and no
constraint for null. Allocation initializers are null or integer constants; a pointer-valued
initializer supplied by a variable is normalized into allocation followed by store.

`constraints` collects all operations irrespective of control flow, and `pointsTo` reads the
assignment in their least solution. The defining conditions include that least-solution
semantics, omission of variables whose address is never taken from dereference guards, and
invariance under reordering operations. The inclusions follow the direction of dataflow.
Copy inclusion is represented using every abstract cell as a possible pointee guard.

Source: A. Møller and M. I. Schwartzbach, *Static Program Analysis*, Aarhus University,
October 15, 2026 edition, §§11.1–11.2, https://cs.au.dk/~amoeller/spa/.
The constraint representation and least solution reuse the closure-analysis infrastructure;
no unproved cubic-algorithm result is assumed. -/
def_wanted andersen_inclusionConstraints {Var Site : Type*}
    [Fintype Var] [Fintype Site] [DecidableEq Var] :
    {generate : ConstraintGenerator Var Site // DefinesInclusionConstraints generate}

end Cslib.Languages.PointerAnalysis.Andersen
