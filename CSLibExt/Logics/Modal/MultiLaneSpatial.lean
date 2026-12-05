/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Multi-lane spatial logic

A view consists of a possibly empty interval of lanes, a closed real interval
and its owner. Horizontal chop splits the real interval at a shared endpoint;
vertical chop partitions the lanes in lower-to-upper order. Formulas have
separate sorts for car identifiers, real quantities and lane quantities.

The lane constants and lane variables range over the actual lanes of the road.
Width and sums are evaluated in `ℕ`: there are `N + 1` lanes on a road from
`0` to `N`, and this width and sums need not be lane indices.

## Source

S. Linker and M. Hilscher, *Proof Theory of a Multi-Lane Spatial Logic*,
[LMCS 11(3), paper 4 (2015)](https://doi.org/10.2168/LMCS-11(3:4)2015),
[arXiv:1504.06986v2, §2](https://arxiv.org/abs/1504.06986v2), especially
Definitions 2.1, 2.5–2.6, 2.10–2.15 and Remark 2.7. Only the spatial language
is formalized here, not the transition modalities or the proof calculus.
-/

@[expose] public section

namespace Cslib.Modal.MLSL

/-- The lanes of a road numbered `0` through `N`, inclusive. -/
abbrev Lane (N : ℕ) := Fin (N + 1)

/-- A snapshot of the reservation, claim, position, speed and acceleration functions.

The road has at least two lanes (`0 < N` for lanes `0` through `N`). The sanity conditions
require disjoint reservations and claims, at least one reserved lane, at most one claimed lane
and at most two lanes in total. A car that has a claim uses a pair of adjacent lanes. Only
finitely many cars reserve two lanes or have a claim. -/
structure TrafficSnapshot (N : ℕ) (Car : Type) where
  positive : 0 < N
  res : Car → Finset (Lane N)
  clm : Car → Finset (Lane N)
  pos : Car → ℝ
  speed : Car → ℝ
  accel : Car → ℝ
  disjoint : ∀ c, Disjoint (res c) (clm c)
  res_nonempty : ∀ c, 1 ≤ (res c).card
  clm_bound : ∀ c, (clm c).card ≤ 1
  total_bound : ∀ c, (res c).card + (clm c).card ≤ 2
  clm_adjacent : ∀ c, (clm c).Nonempty →
    ∃ l r : Lane N, l.val + 1 = r.val ∧ res c ∪ clm c = {l, r}
  finite_changing : {c | (res c).card = 2 ∨ (clm c).card = 1}.Finite

/-- The strictly positive perceived length of a car, as seen by the first car in a snapshot. -/
abbrev Sensor (N : ℕ) (Car : Type) :=
  Car → Car → TrafficSnapshot N Car → {length : ℝ // 0 < length}

/-- A finite interval of lanes (possibly empty), a nonempty closed real interval and an owner. -/
structure View (N : ℕ) (Car : Type) where
  lanes : Finset (Lane N)
  laneInterval : Set.OrdConnected (lanes : Set (Lane N))
  left : ℝ
  right : ℝ
  ordered : left ≤ right
  owner : Car

namespace View

variable {N : ℕ} {Car : Type}

/-- The closed real interval seen in a view. -/
def extension (V : View N Car) : Set ℝ := Set.Icc V.left V.right

/-- The part of a car's reservation visible in the view. -/
def visibleReservation (V : View N Car) (S : TrafficSnapshot N Car) (c : Car) : Finset (Lane N) :=
  S.res c ∩ V.lanes

/-- The part of a car's claim visible in the view. -/
def visibleClaim (V : View N Car) (S : TrafficSnapshot N Car) (c : Car) : Finset (Lane N) :=
  S.clm c ∩ V.lanes

/-- The part of a car's perceived length interval visible to the view's owner. -/
def visibleLength (V : View N Car) (S : TrafficSnapshot N Car) (Ω : Sensor N Car)
    (c : Car) : Set ℝ :=
  Set.Icc (S.pos c) (S.pos c + (Ω V.owner c S).val) ∩ V.extension

/-- A horizontal chop preserves lanes and owner and splits at a shared endpoint. -/
def HorizontalChop (V A B : View N Car) : Prop :=
  A.lanes = V.lanes ∧ B.lanes = V.lanes ∧ A.owner = V.owner ∧ B.owner = V.owner ∧
    A.left = V.left ∧ A.right = B.left ∧ B.right = V.right

/-- The vertical chop preserves owner and endpoints and splits into ordered, disjoint lane sets.

Both parts are themselves lane intervals. Either part may be empty; otherwise every lower
lane is strictly below every upper lane. -/
def VerticalChop (V A B : View N Car) : Prop :=
  A.left = V.left ∧ B.left = V.left ∧ A.right = V.right ∧ B.right = V.right ∧
    A.owner = V.owner ∧ B.owner = V.owner ∧ A.lanes ∪ B.lanes = V.lanes ∧
    Disjoint A.lanes B.lanes ∧ ∀ a ∈ A.lanes, ∀ b ∈ B.lanes, a < b

/-- The reservation atom needs a singleton lane, a positive length, and coverage of the view. -/
def Reserved (V : View N Car) (S : TrafficSnapshot N Car) (Ω : Sensor N Car) (c : Car) : Prop :=
  V.lanes.card = 1 ∧ V.left < V.right ∧ V.visibleReservation S c = V.lanes ∧
    V.extension = V.visibleLength S Ω c

/-- The claim atom needs a singleton lane, a positive length, and coverage of the view. -/
def Claimed (V : View N Car) (S : TrafficSnapshot N Car) (Ω : Sensor N Car) (c : Car) : Prop :=
  V.lanes.card = 1 ∧ V.left < V.right ∧ V.visibleClaim S c = V.lanes ∧
    V.extension = V.visibleLength S Ω c

end View

/-- The three sorts of variables in spatial MLSL. -/
inductive Kind where
  | car | real | lane

/-- Values bound by quantifiers: car identifiers, reals and actual lane indices. -/
abbrev Kind.Domain (k : Kind) (N : ℕ) (Car : Type) : Type :=
  match k with
  | .car => Car
  | .real => ℝ
  | .lane => Lane N

/-- A well-scoped de Bruijn variable, indexed by its sort. -/
inductive Var : List Kind → Kind → Type where
  | here {Γ : List Kind} {k : Kind} : Var (k :: Γ) k
  | there {Γ : List Kind} {k k' : Kind} : Var Γ k → Var (k' :: Γ) k

/-- A sort-respecting assignment for a context, not including the view-dependent `ego`. -/
abbrev Assignment (N : ℕ) (Car : Type) (Γ : List Kind) :=
  ∀ {k}, Var Γ k → k.Domain N Car

/-- Assign the newest variable and leave all older variables unchanged. -/
def Assignment.cons {N : ℕ} {Car : Type} {Γ : List Kind} {k : Kind}
    (a : k.Domain N Car) (ρ : Assignment N Car Γ) : Assignment N Car (k :: Γ)
  | _, .here => a
  | _, .there v => ρ v

/-- The terms of spatial MLSL. Only real and lane terms have addition. -/
inductive Term (N : ℕ) (Γ : List Kind) : Kind → Type where
  | var {k : Kind} : Var Γ k → Term N Γ k
  | ego : Term N Γ .car
  | realConst : ℝ → Term N Γ .real
  | laneConst : Lane N → Term N Γ .lane
  | length : Term N Γ .real
  | width : Term N Γ .lane
  | addReal : Term N Γ .real → Term N Γ .real → Term N Γ .real
  | addLane : Term N Γ .lane → Term N Γ .lane → Term N Γ .lane

/-- Values of terms: lane quantities are natural numbers so that addition never wraps. -/
abbrev Kind.Value (k : Kind) (Car : Type) : Type :=
  match k with
  | .car => Car
  | .real => ℝ
  | .lane => ℕ

/-- Evaluate a term in a view under an assignment. -/
def Term.eval {N : ℕ} {Γ : List Kind} {Car : Type}
    (V : View N Car) (ρ : Assignment N Car Γ) : {k : Kind} → Term N Γ k → k.Value Car
  | .car, .var v => ρ v
  | .real, .var v => ρ v
  | .lane, .var v => ((ρ v : Lane N)).val
  | _, .ego => V.owner
  | _, .realConst r => r
  | _, .laneConst l => l.val
  | _, .length => V.right - V.left
  | _, .width => V.lanes.card
  | _, .addReal a b => a.eval V ρ + b.eval V ρ
  | _, .addLane a b => a.eval V ρ + b.eval V ρ

/-- The spatial MLSL formulas: equality, reservation and claim atoms, falsity, implication,
sorted quantification, horizontal chop and lower-then-upper vertical chop. -/
inductive Formula (N : ℕ) : List Kind → Type where
  | bot {Γ : List Kind} : Formula N Γ
  | eq {Γ : List Kind} {k : Kind} : Term N Γ k → Term N Γ k → Formula N Γ
  | reserve {Γ : List Kind} : Term N Γ .car → Formula N Γ
  | claim {Γ : List Kind} : Term N Γ .car → Formula N Γ
  | imp {Γ : List Kind} : Formula N Γ → Formula N Γ → Formula N Γ
  | all {Γ : List Kind} (k : Kind) : Formula N (k :: Γ) → Formula N Γ
  | horizontal {Γ : List Kind} : Formula N Γ → Formula N Γ → Formula N Γ
  | vertical {Γ : List Kind} : Formula N Γ → Formula N Γ → Formula N Γ

/-- Truth at a view uses the snapshot and sensor unchanged after either chop. A quantifier
ranges over its own sort, and the two subformulas of a chop are evaluated in order. -/
def Formula.Satisfies {N : ℕ} {Car : Type} (S : TrafficSnapshot N Car) (Ω : Sensor N Car) :
    {Γ : List Kind} → Formula N Γ → View N Car → Assignment N Car Γ → Prop
  | _, .bot, _, _ => False
  | _, .eq a b, V, ρ => a.eval V ρ = b.eval V ρ
  | _, .reserve c, V, ρ => V.Reserved S Ω (c.eval V ρ)
  | _, .claim c, V, ρ => V.Claimed S Ω (c.eval V ρ)
  | _, .imp φ ψ, V, ρ => φ.Satisfies S Ω V ρ → ψ.Satisfies S Ω V ρ
  | _, .all k φ, V, ρ => ∀ a : k.Domain N Car, φ.Satisfies S Ω V (Assignment.cons a ρ)
  | _, .horizontal φ ψ, V, ρ =>
    ∃ A B, V.HorizontalChop A B ∧ φ.Satisfies S Ω A ρ ∧ ψ.Satisfies S Ω B ρ
  | _, .vertical φ ψ, V, ρ =>
    ∃ A B, V.VerticalChop A B ∧ φ.Satisfies S Ω A ρ ∧ ψ.Satisfies S Ω B ρ

/-- Satisfiability over a fixed sensor with countably infinitely many car identifiers (`ℕ`).
A formula must hold in some snapshot and view under some assignment of its free variables. -/
def Satisfiable {N : ℕ} {Γ : List Kind} (Ω : Sensor N ℕ) (φ : Formula N Γ) : Prop :=
  ∃ S : TrafficSnapshot N ℕ, ∃ V : View N ℕ, ∃ ρ : Assignment N ℕ Γ, φ.Satisfies S Ω V ρ

end Cslib.Modal.MLSL
