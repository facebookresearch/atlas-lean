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

/-- **Abstract cells of a pointer program.** Program-variable cells and distinct allocation-site
cells. -/
abbrev Cell (Var Site : Type*) := Var ⊕ Site

/-- **Normalized pointer operations.** The six normalized pointer operations, over program variables
`Var` and allocation sites `Site`: $\mathrm{alloc}\ x\ i\ p$ is $x = \mathrm{alloc}\ p$ at site `i`,
where the initial content `p` is null (`none`) or an integer constant `n` ($\mathrm{some}\ n$);
$\mathrm{addr}\ x_1\ x_2$ is $x_1 = \&x_2$; $\mathrm{copy}\ x_1\ x_2$ is $x_1 = x_2$;
$\mathrm{load}\ x_1\ x_2$ is $x_1 = {*}x_2$; $\mathrm{store}\ x_1\ x_2$ is ${*}x_1 = x_2$; and
$\mathrm{null}\ x$ is $x = \mathrm{null}$. -/
inductive Operation (Var Site : Type*) where
  | alloc (x : Var) (i : Site) (initial : Option Int)
  | addr (x₁ x₂ : Var)
  | copy (x₁ x₂ : Var)
  | load (x₁ x₂ : Var)
  | store (x₁ x₂ : Var)
  | null (x : Var)
  deriving DecidableEq

/-- **Normalization of a pointer-initialized allocation.** Normalization of the allocation
$x = \mathrm{alloc}\ y$ at site `i`, whose initial content is the pointer value of the variable `y`:
the two operations $[\mathrm{alloc}\ x\ i\ \mathrm{none}, \mathrm{store}\ x\ y]$, that is,
$x = \mathrm{alloc}\ \mathrm{null}$ at site `i` followed by ${*}x = y$. -/
def normalizePointerAlloc {Var Site : Type*} (x : Var) (i : Site) (y : Var) :
    List (Operation Var Site) :=
  [.alloc x i none, .store x y]

/-- **Enumeration of the abstract cells.** Enumerate the finite abstract-cell domain. -/
def allCells (Var Site : Type*) [Fintype Var] [Fintype Site] : List (Cell Var Site) :=
  (Finset.univ : Finset (Cell Var Site)).toList

/-- **Constraint generator for pointer operations.** An operation's constraint generator,
parameterized by the dereference-guard cells. -/
abbrev ConstraintGenerator (Var Site : Type*) :=
  List (Cell Var Site) → Operation Var Site →
    List (Constraint (Cell Var Site) (Cell Var Site))

/-- **Constraints of a pointer program.** Collect every operation's constraints, irrespective of
control flow. -/
def constraints {Var Site : Type*} (generate : ConstraintGenerator Var Site)
    (P : List (Operation Var Site)) (cells : List (Cell Var Site)) :
    List (Constraint (Cell Var Site) (Cell Var Site)) :=
  P.flatMap (generate cells)

/-- **Address-taken variables.** Whether $\&x$ occurs in the normalized program. -/
def addressTaken {Var Site : Type*} [DecidableEq Var]
    (P : List (Operation Var Site)) (x : Var) : Bool :=
  P.any fun op => match op with
    | .addr _ y => y == x
    | _ => false

/-- **Dereference-guard cells.** Dereference guards retain allocation cells and variables whose
address is taken. -/
def dereferenceCells {Var Site : Type*} [Fintype Var] [Fintype Site] [DecidableEq Var]
    (P : List (Operation Var Site)) : List (Cell Var Site) :=
  (allCells Var Site).filter fun c => match c with
    | .inl x => addressTaken P x
    | .inr _ => true

/-- **Points-to sets in the least solution.** The points-to set of the cell `p` for the program `P`
and the constraint generator `generate`, for finite `Var` and `Site`: the value at `p` of the least
solution of
$\mathrm{constraints}\ \mathit{generate}\ P\ (\mathrm{allCells}\ \mathit{Var}\ \mathit{Site})$, the
constraints that `generate` gives for the operations of `P` with every cell as a guard. -/
def pointsTo {Var Site : Type*} [Fintype Var] [Fintype Site]
    (generate : ConstraintGenerator Var Site) (P : List (Operation Var Site))
    (p : Cell Var Site) : Set (Cell Var Site) :=
  leastSolution (constraints generate P (allCells Var Site)) p

/-- **Satisfaction of the pointer operations.** An assignment `σ` of sets of cells to cells
satisfies the operations of `P` when every operation of `P` holds: $\mathrm{alloc}\ x\ i\ p$ gives
$i \in \sigma\,x$; $\mathrm{addr}\ x_1\ x_2$ gives $x_2 \in \sigma\,x_1$; $\mathrm{copy}\ x_1\ x_2$
gives $\sigma\,x_2 \subseteq \sigma\,x_1$; $\mathrm{load}\ x_1\ x_2$ gives
$\sigma\,c \subseteq \sigma\,x_1$ for every cell $c \in \sigma\,x_2$; $\mathrm{store}\ x_1\ x_2$
gives $\sigma\,x_2 \subseteq \sigma\,c$ for every cell $c \in \sigma\,x_1$; and $\mathrm{null}\ x$
imposes nothing. A variable `x` and a site `i` stand here for their cells $\mathrm{inl}\ x$ and
$\mathrm{inr}\ i$. -/
def SatisfiesOperations {Var Site : Type*} (P : List (Operation Var Site))
    (σ : Cell Var Site → Set (Cell Var Site)) : Prop :=
  ∀ op ∈ P, match op with
    | .alloc x i _ => .inr i ∈ σ (.inl x)
    | .addr x₁ x₂ => .inl x₂ ∈ σ (.inl x₁)
    | .copy x₁ x₂ => σ (.inl x₂) ⊆ σ (.inl x₁)
    | .load x₁ x₂ => ∀ c, c ∈ σ (.inl x₂) → σ c ⊆ σ (.inl x₁)
    | .store x₁ x₂ => ∀ c, c ∈ σ (.inl x₁) → σ (.inl x₂) ⊆ σ c
    | .null _ => True

/-- **Defining conditions of an inclusion-constraint generator.** A constraint generator `generate`,
for finite `Var` and `Site`, defines the inclusion constraints when, for every guard list `cells`:
$\mathrm{alloc}\ x\ i\ p$ gives $[\mathrm{mem}\ i\ x]$ ($i \in x$); $\mathrm{addr}\ x_1\ x_2$ gives
$[\mathrm{mem}\ x_2\ x_1]$ ($x_2 \in x_1$); $\mathrm{copy}\ x_1\ x_2$ gives
$\mathrm{cond}\ c\ x_2\ x_2\ x_1$ ($c \in x_2 \Rightarrow x_2 \subseteq x_1$) for every cell `c`, in
the order of `allCells`, whatever `cells` is; $\mathrm{load}\ x_1\ x_2$ gives
$\mathrm{cond}\ c\ x_2\ c\ x_1$ ($c \in x_2 \Rightarrow c \subseteq x_1$) and
$\mathrm{store}\ x_1\ x_2$ gives $\mathrm{cond}\ c\ x_1\ x_2\ c$
($c \in x_1 \Rightarrow x_2 \subseteq c$) for each `c` of `cells`, in order; $\mathrm{null}\ x$
gives no constraint; and, for every program `P`, with every cell as a guard: an assignment solves
the constraints of `P` exactly when it satisfies the operations of `P` (`SatisfiesOperations`); an
assignment `σ` solves those of $\mathrm{normalizePointerAlloc}\ x\ i\ y$ exactly when
$i \in \sigma\,x$ and $\sigma\,y \subseteq \sigma\,c$ for every $c \in \sigma\,x$;
$\mathrm{pointsTo}\ \mathit{generate}\ P$ is their least solution; the least solution with the
guards $\mathrm{dereferenceCells}\ P$ equals $\mathrm{pointsTo}\ \mathit{generate}\ P$; and every
permutation `Q` of `P` has the same solutions and the same `pointsTo`. A variable `x` and a site `i`
stand here for their cells $\mathrm{inl}\ x$ and $\mathrm{inr}\ i$. -/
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
