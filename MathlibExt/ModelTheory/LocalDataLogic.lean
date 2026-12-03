/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.ModelTheory.Semantics

/-!
# Local first-order logic with data

A finite nonempty data structure carries unary predicates and a tuple of natural numbers at each
node. A choice of pairs of coordinates determines which data equalities the language can test and
which directed edges they induce. A local modality restricts the carrier to the radius view of its
anchor. Coordinates inside the ball keep their values; all others get distinct fresh values.

Ordinary first-order logic with data also allows zero data coordinates. We define local formulas
at positive widths, where the data graph has a coordinate over every node and the anchor is in
its own view. This file does not prove decidability or complexity results.

See Bollig, Sangnier, and Stietel, [*On the Satisfiability of Local First-Order Logics with
Data*](https://arxiv.org/abs/2307.00831v4), Sections 2.1–2.3 and the opening of Section 4
(including Remark 4.1).
-/

@[expose] public section

open FirstOrder

namespace LocalDataLogic

universe u v

/-- Unary predicate names and the selected data-equality symbols. -/
inductive DataRelation (Label : Type u) {d : ℕ} (Γ : Set (Fin d × Fin d)) : ℕ → Type u where
  | unary (p : Label) : DataRelation Label Γ 1
  | dataEq (ij : Γ) : DataRelation Label Γ 2

/-- The first-order language of data structures has no function symbols. -/
def language (Label : Type u) {d : ℕ} (Γ : Set (Fin d × Fin d)) : Language.{0, u} :=
  ⟨fun _ ↦ Empty, DataRelation Label Γ⟩

/-- A finite nonempty carrier, with unary predicates and `d` natural-number data fields. -/
structure DataStructure (Label : Type u) (d : ℕ) where
  /-- The type of nodes. -/
  Node : Type v
  /-- Only finite structures are allowed. -/
  finite_node : Finite Node
  /-- The universe is nonempty. -/
  nonempty_node : Nonempty Node
  /-- The elements carrying each unary label. -/
  label : Label → Set Node
  /-- The value of each data field. -/
  data : Node → Fin d → ℕ

variable {Label : Type u} {d : ℕ} {Γ : Set (Fin d × Fin d)}

/-- Interpret the relation symbols using unary labels and equality of the selected data fields. -/
@[instance_reducible]
def dataStructureOn {X : Type v} (Γ : Set (Fin d × Fin d)) (label : Label → Set X)
    (data : X → Fin d → ℕ) : (language Label Γ).Structure X where
  funMap f := Empty.elim f
  RelMap
    | .unary p, xs => xs 0 ∈ label p
    | .dataEq ij, xs => data (xs 0) ij.val.1 = data (xs 1) ij.val.2

namespace DataStructure

/-- Interpret the full, unrestricted data structure as a Mathlib first-order structure. -/
@[instance_reducible]
def toStructure (A : DataStructure Label d) (Γ : Set (Fin d × Fin d)) :
    (language Label Γ).Structure A.Node := dataStructureOn Γ A.label A.data

/-- The value at a data-graph vertex, consisting of a node and a field index. -/
def vertexValue (A : DataStructure Label d) (x : A.Node × Fin d) : ℕ := A.data x.1 x.2

/-- The directed data graph. Coordinate switches within a node are always allowed, while an
inter-node equality edge uses an ordered pair in `Γ`. -/
def Edge (A : DataStructure Label d) (Γ : Set (Fin d × Fin d))
    (x y : A.Node × Fin d) : Prop :=
  (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ ((x.2, y.2) ∈ Γ ∧ A.vertexValue x = A.vertexValue y)

/-- Give the data graph its directed path API. An edge carries only its admissibility proof. -/
@[instance_reducible]
def quiver (A : DataStructure Label d) (Γ : Set (Fin d × Fin d)) : Quiver (A.Node × Fin d) :=
  ⟨fun x y ↦ PLift (A.Edge Γ x y)⟩

/-- The radius ball consists of vertices reached by at most `r` arrows from an anchor field. -/
def ball (A : DataStructure Label d) (Γ : Set (Fin d × Fin d)) (r : ℕ) (a : A.Node) :
    Set (A.Node × Fin d) :=
  letI := A.quiver Γ
  {x | ∃ i : Fin d, ∃ p : Quiver.Path (a, i) x, p.length ≤ r}

/-- Each anchor field is in its own radius ball by the empty path. -/
theorem mem_ball_self (A : DataStructure Label d) (Γ : Set (Fin d × Fin d))
    (r : ℕ) (a : A.Node) (i : Fin d) : (a, i) ∈ A.ball Γ r a := by
  let _ := A.quiver Γ
  exact ⟨i, Quiver.Path.nil, Nat.zero_le _⟩

/-- At radius one, a field is over the anchor or is the target of one allowed edge. -/
theorem mem_ball_one_iff (A : DataStructure Label d) (Γ : Set (Fin d × Fin d))
    (a : A.Node) (x : A.Node × Fin d) : x ∈ A.ball Γ 1 a ↔
      x.1 = a ∨ ∃ i : Fin d, A.Edge Γ (a, i) x := by
  let _ := A.quiver Γ
  constructor
  · rintro ⟨i, p, hp⟩
    cases p with
    | nil => exact Or.inl rfl
    | cons p e =>
      right
      refine ⟨i, ?_⟩
      have hlen : p.length = 0 := Nat.eq_zero_of_le_zero (Nat.succ_le_succ_iff.mp hp)
      rw [p.eq_of_length_zero hlen]
      exact (show PLift (A.Edge Γ _ _) from e).down
  · rintro (h | ⟨i, e⟩)
    · have he : x = (a, x.2) := Prod.ext h rfl
      rw [he]
      exact A.mem_ball_self Γ 1 a x.2
    · exact ⟨i, Quiver.Path.nil.cons (PLift.up e), Nat.le_refl 1⟩

/-- The carrier of the view contains precisely the nodes with some field in the ball. -/
def View (A : DataStructure Label d) (Γ : Set (Fin d × Fin d)) (r : ℕ) (a : A.Node) :=
  {b : A.Node // ∃ i : Fin d, (b, i) ∈ A.ball Γ r a}

/-- An anchor belongs to its view when there is at least one field per node. -/
def anchor (A : DataStructure Label (d + 1)) (Γ : Set (Fin (d + 1) × Fin (d + 1)))
    (r : ℕ) (a : A.Node) : A.View Γ r a :=
  ⟨a, 0, A.mem_ball_self Γ r a 0⟩

/-- A fresh value supply assigns distinct natural numbers, disjoint from all original values. -/
structure FreshValues (A : DataStructure Label d) where
  /-- The injective assignment of new numbers to vertices. -/
  assign : (A.Node × Fin d) ↪ ℕ
  /-- No fresh value occurs anywhere in the original structure. -/
  avoids (x y : A.Node × Fin d) : assign x ≠ A.vertexValue y

/-- The finite vertex set admits an injection into naturals larger than every old value. -/
noncomputable def freshValues (A : DataStructure Label d) : A.FreshValues := by
  classical
  letI : Finite A.Node := A.finite_node
  letI : Fintype (A.Node × Fin d) := Fintype.ofFinite _
  let e := Fintype.equivFin (A.Node × Fin d)
  let cap := Finset.univ.sup A.vertexValue
  refine ⟨⟨fun x ↦ cap + 1 + (e x).val, ?_⟩, ?_⟩
  · intro x y h
    exact e.injective (Fin.ext (Nat.add_left_cancel h))
  · intro x y h
    have hy : A.vertexValue y ≤ cap := Finset.le_sup (Finset.mem_univ y)
    change cap + 1 + (e x).val = A.vertexValue y at h
    omega

/-- The view keeps values inside the ball and replaces all other coordinates with fresh ones. -/
noncomputable def viewData (A : DataStructure Label d) (Γ : Set (Fin d × Fin d))
    (r : ℕ) (a : A.Node) (F : A.FreshValues) (b : A.View Γ r a) (i : Fin d) : ℕ := by
  classical
  exact if (b.val, i) ∈ A.ball Γ r a then A.data b.val i else F.assign (b.val, i)

/-- The first-order model of the view restricts the labels and uses its updated fields. -/
@[instance_reducible]
noncomputable def viewStructure (A : DataStructure Label d) (Γ : Set (Fin d × Fin d))
    (r : ℕ) (a : A.Node) (F : A.FreshValues) : (language Label Γ).Structure (A.View Γ r a) :=
  dataStructureOn Γ (fun p ↦ Subtype.val ⁻¹' A.label p) (A.viewData Γ r a F)

end DataStructure

/-- An ordinary first-order data sentence is satisfiable if it holds in a data structure
with a finite carrier in `Type`. -/
def DataSat (Γ : Set (Fin d × Fin d)) (φ : (language Label Γ).Sentence) : Prop :=
  ∃ A : DataStructure.{u, 0} Label d, letI := A.toStructure Γ; φ.Realize A.Node

/-- Local formulas over a positive-width data language, indexed by the number of scoped variables.
A formula under a local modality has at most one free variable, interpreted as the anchor. -/
inductive LocalFormula (Label : Type u) {d : ℕ} (Γ : Set (Fin (d + 1) × Fin (d + 1))) :
    ℕ → Type u where
  | atView {n : ℕ} (x : Fin n) (φ : (language Label Γ).Formula Unit) : LocalFormula Label Γ n
  | equal {n : ℕ} (x y : Fin n) : LocalFormula Label Γ n
  | or {n : ℕ} (φ ψ : LocalFormula Label Γ n) : LocalFormula Label Γ n
  | neg {n : ℕ} (φ : LocalFormula Label Γ n) : LocalFormula Label Γ n
  | ex {n : ℕ} (φ : LocalFormula Label Γ (n + 1)) : LocalFormula Label Γ n

namespace LocalFormula

variable {Γ : Set (Fin (d + 1) × Fin (d + 1))}

/-- Conjunction, derived from disjunction and negation. -/
def and {n : ℕ} (φ ψ : LocalFormula Label Γ n) : LocalFormula Label Γ n :=
  .neg (.or (.neg φ) (.neg ψ))

/-- The existential fragment allows unrestricted ordinary formulas under a local modality.
Outside modalities it allows equality, inequality, existential binding and binary Boolean
combination by conjunction and disjunction. -/
inductive IsExistential : {n : ℕ} → LocalFormula Label Γ n → Prop where
  | atView {n : ℕ} (x : Fin n) (φ : (language Label Γ).Formula Unit) : IsExistential (.atView x φ)
  | equal {n : ℕ} (x y : Fin n) : IsExistential (.equal x y)
  | ne {n : ℕ} (x y : Fin n) : IsExistential (.neg (.equal x y))
  | or {n : ℕ} {φ ψ : LocalFormula Label Γ n} :
      IsExistential φ → IsExistential ψ → IsExistential (.or φ ψ)
  | and {n : ℕ} {φ ψ : LocalFormula Label Γ n} :
      IsExistential φ → IsExistential ψ → IsExistential (and φ ψ)
  | ex {n : ℕ} {φ : LocalFormula Label Γ (n + 1)} : IsExistential φ → IsExistential (.ex φ)

/-- Satisfaction at a given assignment. Outer existential quantifiers range over all nodes;
the Mathlib formula under `atView` is realized only in the updated view of its anchor. -/
def Realize (A : DataStructure Label (d + 1)) (r : ℕ) :
    {n : ℕ} → LocalFormula Label Γ n → (Fin n → A.Node) → Prop
  | _, .atView x φ, s =>
    letI := A.viewStructure Γ r (s x) A.freshValues
    φ.Realize (fun _ ↦ A.anchor Γ r (s x))
  | _, .equal x y, s => s x = s y
  | _, .or φ ψ, s => φ.Realize A r s ∨ ψ.Realize A r s
  | _, .neg φ, s => ¬ φ.Realize A r s
  | _, .ex φ, s => ∃ x, φ.Realize A r (Fin.snoc s x)

/-- A local sentence is satisfiable at radius `r` if it holds in a data structure
with a finite carrier in `Type`. -/
def Satisfiable (r : ℕ) (φ : LocalFormula Label Γ 0) : Prop :=
  ∃ A : DataStructure.{u, 0} Label (d + 1), φ.Realize A r Fin.elim0

end LocalFormula

end LocalDataLogic
