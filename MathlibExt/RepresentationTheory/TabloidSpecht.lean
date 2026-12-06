/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file adapt `lean/ComparatorChallenges/OccupiedOverlap.lean` (lines 9–231)
from `openai/math` at revision `3344da59991ed94f9ba711217b29c1d760badfa6`.
The project authors are OpenAI, as listed in `lean/formalization.yaml`; the adapted source file
has no separate copyright notice. Licensed under the Apache License, Version 2.0.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Subrepresentation
public import MathlibExt.GroupTheory.Perm.FiberSubgroup

/-!
# Tabloid Specht modules on occupied boards

A tabloid is the row assignment of a labeling: different permutations of labels in the same
row give the same assignment. The complex Hilbert space has one orthonormal vector for each
*tabloid*, rather than one for each permutation of the cells. Relabeling acts by permuting that
basis. The column alternator applied to the base tabloid gives the polytabloid, whose invariant
span inherits the tabloid inner product.

A bijection transports the cell action to a finite set of occupied squares of a board. Its row
and column groups preserve the corresponding fibers of the *occupied* squares. An all-copy
family consists of isometric equivariant embeddings with mutually orthogonal images whose sum
contains the image of every intertwiner from the specified representation. Orthogonality is
required separately in each family, not across row and column copies. The overlap of a pair
is measured using the operator norm of the second embedding followed by the first adjoint.

## References

* James, *The Representation Theory of the Symmetric Groups*, Lecture Notes in Mathematics 682,
  "Diagrams, tableaux and tabloids" and "Specht modules", pp. 8–17.
* Sagan, *The Symmetric Group*, GTM 203, Ch. 2.
* OpenAI, `OccupiedOverlap.lean`, lines 9–231 at `3344da59991ed94f9ba711217b29c1d760badfa6`.
  The tabloid action is realized directly in `EuclideanSpace`, and completeness uses Mathlib's
  bundled intertwiners. No overlap bound or multiplicity decomposition theorem is asserted.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace

namespace TabloidSpecht

/-- The cells of the Young diagram, used as the labels of its base tableau. -/
abbrev Cell (μ : YoungDiagram) := {x : ℕ × ℕ // x ∈ μ.cells}

/-- The row of a cell, numbered from zero. -/
@[expose] def rowIndex {μ : YoungDiagram} (x : Cell μ) : Fin (μ.colLen 0) :=
  ⟨x.val.1, (YoungDiagram.mem_iff_lt_colLen.mp x.property).trans_le
    (μ.colLen_anti 0 x.val.2 (Nat.zero_le _))⟩

/-- The row assignments obtained by relabeling the cells. -/
abbrev Tabloid (μ : YoungDiagram) :=
  {f : Cell μ → Fin (μ.colLen 0) // ∃ p : Equiv.Perm (Cell μ), f = rowIndex ∘ p}

instance (μ : YoungDiagram) : Fintype (Tabloid μ) := Fintype.ofFinite _

/-- The base tabloid places each label in the cell's original row. -/
@[expose] def baseTabloid (μ : YoungDiagram) : Tabloid μ := ⟨rowIndex, 1, rfl⟩

/-- Relabel a tabloid by pulling back its row assignment along the inverse permutation. -/
@[expose] def tabloidPerm {μ : YoungDiagram} (p : Equiv.Perm (Cell μ)) :
    Equiv.Perm (Tabloid μ) where
  toFun t := ⟨fun x ↦ t.val (p⁻¹ x), by
    obtain ⟨q, hq⟩ := t.property
    refine ⟨q * p⁻¹, ?_⟩
    funext x
    simp only [hq, Function.comp_apply, Equiv.Perm.mul_apply]⟩
  invFun t := ⟨fun x ↦ t.val (p x), by
    obtain ⟨q, hq⟩ := t.property
    refine ⟨q * p, ?_⟩
    funext x
    simp only [hq, Function.comp_apply, Equiv.Perm.mul_apply]⟩
  left_inv t := by apply Subtype.ext; funext x; simp
  right_inv t := by apply Subtype.ext; funext x; simp

/-- The row assignment after relabeling is the inverse pullback. -/
@[simp] theorem tabloidPerm_apply {μ : YoungDiagram} (p : Equiv.Perm (Cell μ))
    (t : Tabloid μ) (x : Cell μ) : (tabloidPerm p t).val x = t.val (p⁻¹ x) := rfl

/-- Relabeling by the identity fixes every tabloid. -/
@[simp] theorem tabloidPerm_one (μ : YoungDiagram) : tabloidPerm (1 : Equiv.Perm (Cell μ)) = 1 := by
  apply Equiv.ext
  intro t
  apply Subtype.ext
  funext x
  simp

/-- The relabeling of a product acts in the same order as the product. -/
@[simp] theorem tabloidPerm_mul {μ : YoungDiagram} (p q : Equiv.Perm (Cell μ)) :
    tabloidPerm (p * q) = tabloidPerm p * tabloidPerm q := by
  apply Equiv.ext
  intro t
  apply Subtype.ext
  funext x
  simp only [tabloidPerm_apply, mul_inv_rev, Equiv.Perm.mul_apply]

/-- Relabeling by the inverse acts by the inverse permutation of tabloids. -/
@[simp] theorem tabloidPerm_inv {μ : YoungDiagram} (p : Equiv.Perm (Cell μ)) :
    tabloidPerm p⁻¹ = (tabloidPerm p)⁻¹ := by
  apply Equiv.ext
  intro t
  apply Subtype.ext
  funext x
  change t.val (p⁻¹⁻¹ x) = t.val (p x)
  simp

/-- Complex functions on the tabloids with their counting inner product. -/
abbrev TabloidSpace (μ : YoungDiagram) := EuclideanSpace ℂ (Tabloid μ)

/-- Relabeling the tabloids permutes the orthonormal coordinates by a linear isometry. -/
@[expose] def tabloidIsometry {μ : YoungDiagram} (p : Equiv.Perm (Cell μ)) :
    TabloidSpace μ ≃ₗᵢ[ℂ] TabloidSpace μ :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (tabloidPerm p)

/-- The action on a vector's coefficients is the pullback by the inverse tabloid permutation. -/
@[simp] theorem tabloidIsometry_apply {μ : YoungDiagram} (p : Equiv.Perm (Cell μ))
    (v : TabloidSpace μ) (t : Tabloid μ) : tabloidIsometry p v t = v (tabloidPerm p⁻¹ t) := by
  rw [tabloidPerm_inv]
  rfl

/-- The permutation representation on the Hilbert space of tabloids. -/
@[expose] def tabloidRepresentation (μ : YoungDiagram) :
    Representation ℂ (Equiv.Perm (Cell μ)) (TabloidSpace μ) where
  toFun p := (tabloidIsometry p).toLinearEquiv.toLinearMap
  map_one' := by
    ext v t
    exact (tabloidIsometry_apply 1 v t).trans (by simp)
  map_mul' p q := by
    ext v t
    change tabloidIsometry (p * q) v t = tabloidIsometry p (tabloidIsometry q v) t
    simp [mul_inv_rev, Equiv.Perm.mul_apply]

/-- A tabloid coefficient is evaluated at the inversely relabeled tabloid. -/
@[simp] theorem tabloidRepresentation_apply {μ : YoungDiagram} (p : Equiv.Perm (Cell μ))
    (v : TabloidSpace μ) (t : Tabloid μ) :
    tabloidRepresentation μ p v t = v (tabloidPerm p⁻¹ t) := tabloidIsometry_apply p v t

/-- The permutations of diagram cells that preserve each column. -/
def diagramColumnGroup (μ : YoungDiagram) : Subgroup (Equiv.Perm (Cell μ)) :=
  Equiv.Perm.fiberSubgroup (fun x : Cell μ ↦ x.val.2)

/-- Membership in the diagram column group means that every cell keeps its column. -/
@[simp] theorem mem_diagramColumnGroup {μ : YoungDiagram} (p : Equiv.Perm (Cell μ)) :
    p ∈ diagramColumnGroup μ ↔ ∀ x, (p x).val.2 = x.val.2 := by
  unfold diagramColumnGroup
  rfl

/-- Alternate the column orbit of the base tabloid with the sign of the column permutation. -/
@[expose] def polytabloid (μ : YoungDiagram) : TabloidSpace μ := by
  classical
  exact ∑ p : diagramColumnGroup μ,
    (((Equiv.Perm.sign (p : Equiv.Perm (Cell μ)) : ℤˣ) : ℤ) : ℂ) •
      EuclideanSpace.single (tabloidPerm (p : Equiv.Perm (Cell μ)) (baseTabloid μ)) 1

/-- The subrepresentation spanned by the orbit of the polytabloid. -/
@[expose] def spechtSubrepresentation (μ : YoungDiagram) :
    Subrepresentation (tabloidRepresentation μ) where
  toSubmodule := Submodule.span ℂ (Set.range (fun p ↦ tabloidRepresentation μ p (polytabloid μ)))
  apply_mem_toSubmodule := by
    intro p v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨q, rfl⟩ := hv
      apply Submodule.subset_span
      refine ⟨p * q, ?_⟩
      simp [map_mul]
    | zero => simp
    | add v w hv hw ihv ihw => simpa only [map_add] using Submodule.add_mem _ ihv ihw
    | smul a v hv ih => simpa only [map_smul] using Submodule.smul_mem _ a ih

/-- The Specht space with the inner product inherited from its tabloid space. -/
abbrev Specht (μ : YoungDiagram) := (spechtSubrepresentation μ).toSubmodule

/-- The action on the invariant Specht span. -/
@[expose] def spechtRepresentation (μ : YoungDiagram) :
    Representation ℂ (Equiv.Perm (Cell μ)) (Specht μ) :=
  (spechtSubrepresentation μ).toRepresentation

/-- The action on the Specht span preserves its inherited inner product. -/
theorem spechtRepresentation_inner (μ : YoungDiagram) (p : Equiv.Perm (Cell μ))
    (v w : Specht μ) :
    inner ℂ (spechtRepresentation μ p v) (spechtRepresentation μ p w) = inner ℂ v w := by
  change inner ℂ (tabloidIsometry p v.val) (tabloidIsometry p w.val) = inner ℂ v.val w.val
  exact (tabloidIsometry p).inner_map_map v.val w.val

/-- Transfer the Specht representation to a specified set of labels by a bijection. -/
@[expose] def relabel (μ : YoungDiagram) {A : Type*} (e : A ≃ Cell μ) :
    Representation ℂ (Equiv.Perm A) (Specht μ) :=
  (spechtRepresentation μ).comp e.permCongrHom.toMonoidHom

/-- The rectangular board with zero-based row and column coordinates. -/
abbrev Board (m n : ℕ) := Fin m × Fin n

/-- The permutations of the occupied squares that preserve each occupied row. -/
def rowGroup {m n : ℕ} (Ω : Finset (Board m n)) : Subgroup (Equiv.Perm Ω) :=
  Equiv.Perm.fiberSubgroup (fun x : Ω ↦ x.val.1)

/-- The permutations of the occupied squares that preserve each occupied column. -/
def columnGroup {m n : ℕ} (Ω : Finset (Board m n)) : Subgroup (Equiv.Perm Ω) :=
  Equiv.Perm.fiberSubgroup (fun x : Ω ↦ x.val.2)

/-- Membership in the occupied row group is pointwise row preservation. -/
@[simp] theorem mem_rowGroup {m n : ℕ} (Ω : Finset (Board m n)) (p : Equiv.Perm Ω) :
    p ∈ rowGroup Ω ↔ ∀ x, (p x).val.1 = x.val.1 := by
  unfold rowGroup
  rfl

/-- Membership in the occupied column group is pointwise column preservation. -/
@[simp] theorem mem_columnGroup {m n : ℕ} (Ω : Finset (Board m n)) (p : Equiv.Perm Ω) :
    p ∈ columnGroup Ω ↔ ∀ x, (p x).val.2 = x.val.2 := by
  unfold columnGroup
  rfl

section Copies

variable {G V W X : Type*} [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]

/-- Isometric, orthogonal copies spanning the images of all intertwiners from the source
representation. When that source is irreducible, these are all its multiplicity copies. -/
structure CompleteCopies (ρ : Representation ℂ G V) (τ : Representation ℂ G X)
    {u : ℕ} (I : Fin u → V →ₗᵢ[ℂ] X) : Prop where
  /-- Every embedding intertwines the two actions. -/
  equivariant : ∀ i g x, I i (ρ g x) = τ g (I i x)
  /-- The images of different embeddings are orthogonal. -/
  orthogonal : ∀ i j, i ≠ j → ∀ x y, inner ℂ (I i x) (I j y) = 0
  /-- Every intertwiner lands in the sum of the copy images. -/
  complete : ∀ J : Representation.IntertwiningMap ρ τ,
    LinearMap.range J.toLinearMap ≤ ⨆ i, LinearMap.range (I i).toLinearMap

/-- The operator from the second copy to the first copy: include and take the first adjoint. -/
@[expose] def overlapOperator (I : V →ₗᵢ[ℂ] X) (J : W →ₗᵢ[ℂ] X) : W →L[ℂ] V :=
  letI : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  letI : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  I.toContinuousLinearMap.adjoint.comp J.toContinuousLinearMap

/-- Sum the squared operator norms of the overlap operators over all pairs from the two families. -/
@[expose] def allCopyOverlap {u v : ℕ} (I : Fin u → V →ₗᵢ[ℂ] X)
    (J : Fin v → W →ₗᵢ[ℂ] X) : ℝ :=
  ∑ i, ∑ j, ‖overlapOperator (I i) (J j)‖ ^ 2

/-- The all-copy overlap is nonnegative. -/
theorem allCopyOverlap_nonneg {u v : ℕ} (I : Fin u → V →ₗᵢ[ℂ] X)
    (J : Fin v → W →ₗᵢ[ℂ] X) : 0 ≤ allCopyOverlap I J :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end Copies

end TabloidSpecht
