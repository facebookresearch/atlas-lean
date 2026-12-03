/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from the OpenAI math repository (`openai/math`):
`lean/ComparatorChallenges/SignedSweepMoment.lean`,
revision `3344da59991ed94f9ba711217b29c1d760badfa6`, lines 11–156.
Project authors (formalization catalog preamble): OpenAI.
The source file has no separate copyright notice.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.EReal.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Subrepresentation

/-!
# Signed occurrences in Hilbert Specht sweeps

We use the counting inner product on the complex regular representation of the finite
symmetric group. In that space the signed column sum of the row indicator spans, under
left translation, the Hilbert model used here. We do not change to a tabloid metric.

The signed occurrence is an injective intertwiner from the outer tensor product of three
Specht spaces, transposing the middle diagram, into the restriction along consecutive
blocks. A separate labeling identifies the binary cube with the points of the permutation
group. Each coordinate operator is Mathlib's uniform group average for the subgroup
preserving all the other coordinates. Composition in increasing coordinate order acts
with the first layer first. The weighted moment is the dimension times the real trace of
a natural power of the adjoint square. The log convention sends zero to `⊥`.

This formalizes the model, not a branching criterion, a physical Thorp shuffle identity,
or a bound on these moments.

## Reference

* OpenAI, [`SignedSweepMoment.lean`, definitions on lines 11–156]
  (https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SignedSweepMoment.lean#L11-L156).
  We retain the cell and cube bijections as inputs rather than choose them noncomputably.
-/

@[expose] public section

namespace ProbabilityTheory.SignedSpechtSweep

open scoped BigOperators TensorProduct
open Module

/-- A Young diagram with its cells bijectively labeled by `Fin n`. -/
structure LabeledDiagram (n : ℕ) where
  /-- The underlying Young diagram. -/
  shape : YoungDiagram
  /-- The labeling of its cells. -/
  label : {p // p ∈ shape.cells} ≃ Fin n

namespace LabeledDiagram

/-- Choose a labeling of a diagram with the specified number of cells. -/
noncomputable def ofCard {n : ℕ} (shape : YoungDiagram) (hn : shape.card = n) :
    LabeledDiagram n :=
  ⟨shape, Fintype.equivFinOfCardEq (by simpa using hn)⟩

/-- The row index of a label. -/
def rowOf {n : ℕ} (lam : LabeledDiagram n) (x : Fin n) : ℕ := (lam.label.symm x).val.1

/-- The column index of a label. -/
def colOf {n : ℕ} (lam : LabeledDiagram n) (x : Fin n) : ℕ := (lam.label.symm x).val.2

/-- Transpose the diagram, transporting each label to the cell with coordinates swapped. -/
def transpose {n : ℕ} (lam : LabeledDiagram n) : LabeledDiagram n where
  shape := lam.shape.transpose
  label := (show {p // p ∈ lam.shape.transpose.cells} ≃ {p // p ∈ lam.shape.cells} from
    { toFun := fun p ↦ ⟨p.val.swap, YoungDiagram.mem_transpose.mp p.property⟩
      invFun := fun p ↦ ⟨p.val.swap, by
        apply YoungDiagram.mem_transpose.mpr
        simpa only [Prod.swap_swap] using (YoungDiagram.mem_cells _).mp p.property⟩
      left_inv := fun p ↦ Subtype.ext (Prod.swap_swap p.val)
      right_inv := fun p ↦ Subtype.ext (Prod.swap_swap p.val) }).trans lam.label

/-- Transposing the labeled diagram exchanges its row and column indices. -/
@[simp] theorem rowOf_transpose {n : ℕ} (lam : LabeledDiagram n) (x : Fin n) :
    lam.transpose.rowOf x = lam.colOf x := rfl

/-- Transposing the labeled diagram exchanges its column and row indices. -/
@[simp] theorem colOf_transpose {n : ℕ} (lam : LabeledDiagram n) (x : Fin n) :
    lam.transpose.colOf x = lam.rowOf x := rfl

end LabeledDiagram

/-- The symmetric group on `Fin n`. -/
abbrev SymmetricGroup (n : ℕ) := Equiv.Perm (Fin n)

/-- The subgroup of permutations preserving each fiber of a function. -/
def fiberSubgroup {A C : Type*} (f : A → C) : Subgroup (Equiv.Perm A) where
  carrier := {g | ∀ x, f (g x) = f x}
  one_mem' := fun _ ↦ rfl
  mul_mem' := by
    intro g h hg hh x
    exact (hg (h x)).trans (hh x)
  inv_mem' := fun {g} hg x ↦ by simpa using (hg (g⁻¹ x)).symm

/-- Membership in the fiber subgroup is pointwise preservation of the function. -/
@[simp] theorem mem_fiberSubgroup {A C : Type*} (f : A → C) (g : Equiv.Perm A) :
    g ∈ fiberSubgroup f ↔ ∀ x, f (g x) = f x := Iff.rfl

/-- The subgroup preserving each individual row of the diagram. -/
def rowSubgroup {n : ℕ} (lam : LabeledDiagram n) : Subgroup (SymmetricGroup n) :=
  fiberSubgroup lam.rowOf

/-- The subgroup preserving each individual column of the diagram. -/
def colSubgroup {n : ℕ} (lam : LabeledDiagram n) : Subgroup (SymmetricGroup n) :=
  fiberSubgroup lam.colOf

/-- A permutation preserving every row and every column fixes every label. -/
theorem rowSubgroup_inf_colSubgroup {n : ℕ} (lam : LabeledDiagram n) :
    rowSubgroup lam ⊓ colSubgroup lam = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro g hg
  have h := Subgroup.mem_inf.mp hg
  rw [Subgroup.mem_bot]
  apply Equiv.ext
  intro x
  change g x = x
  apply lam.label.symm.injective
  apply Subtype.ext
  exact Prod.ext ((mem_fiberSubgroup lam.rowOf g).mp h.1 x)
    ((mem_fiberSubgroup lam.colOf g).mp h.2 x)

/-- Complex functions on the symmetric group with the counting inner product. -/
abbrev RegularSpace (n : ℕ) := EuclideanSpace ℂ (SymmetricGroup n)

/-- Left translation as a linear isometry of the counting Hilbert space. -/
noncomputable def regularIsometry {n : ℕ} (g : SymmetricGroup n) :
    RegularSpace n ≃ₗᵢ[ℂ] RegularSpace n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mulLeft g)

/-- Left translation acts by pulling back along multiplication by the inverse. -/
@[simp] theorem regularIsometry_apply {n : ℕ} (g : SymmetricGroup n)
    (f : RegularSpace n) (x : SymmetricGroup n) :
    regularIsometry g f x = f (g⁻¹ * x) := rfl

/-- The left regular representation on the counting Hilbert space. -/
noncomputable def regularRepresentation (n : ℕ) :
    Representation ℂ (SymmetricGroup n) (RegularSpace n) where
  toFun g := (regularIsometry g).toLinearEquiv.toLinearMap
  map_one' := by ext f x; simp
  map_mul' := by
    intro g h
    ext f x
    simp [mul_assoc]

/-- The regular representation uses left translation, not conjugation or right translation. -/
@[simp] theorem regularRepresentation_apply {n : ℕ} (g : SymmetricGroup n)
    (f : RegularSpace n) (x : SymmetricGroup n) :
    regularRepresentation n g f x = f (g⁻¹ * x) := rfl

/-- The signing vector in the regular Hilbert space: the sum of delta functions at `c * a`
for a column permutation `c` and a row permutation `a`, weighted by the sign of `c`. -/
noncomputable def polytabloid {n : ℕ} (lam : LabeledDiagram n) : RegularSpace n := by
  classical
  exact ∑ c : colSubgroup lam, ∑ a : rowSubgroup lam,
    (((Equiv.Perm.sign (c : SymmetricGroup n) : ℤˣ) : ℤ) : ℂ) •
      EuclideanSpace.single ((c : SymmetricGroup n) * (a : SymmetricGroup n)) 1

/-- The identity coefficient of the signing vector is one; only the identities contribute. -/
theorem polytabloid_one {n : ℕ} (lam : LabeledDiagram n) : polytabloid lam 1 = 1 := by
  classical
  have identityPair (c : colSubgroup lam) (a : rowSubgroup lam)
      (h : (c : SymmetricGroup n) * (a : SymmetricGroup n) = 1) : c = 1 ∧ a = 1 := by
    have heq : (c : SymmetricGroup n) = (a : SymmetricGroup n)⁻¹ := by
      calc
        (c : SymmetricGroup n) = ((c : SymmetricGroup n) * (a : SymmetricGroup n)) *
            (a : SymmetricGroup n)⁻¹ := by simp [mul_assoc]
        _ = (a : SymmetricGroup n)⁻¹ := by rw [h, one_mul]
    have hr : (c : SymmetricGroup n) ∈ rowSubgroup lam :=
      heq.symm ▸ (rowSubgroup lam).inv_mem a.property
    have hc : (c : SymmetricGroup n) = 1 := by
      apply Subgroup.mem_bot.mp
      rw [← rowSubgroup_inf_colSubgroup lam]
      exact ⟨hr, c.property⟩
    exact ⟨Subtype.ext hc, Subtype.ext (by simpa only [Subgroup.coe_one, hc, one_mul] using h)⟩
  let eval : RegularSpace n →ₗ[ℂ] ℂ :=
    PiLp.projₗ 2 (β := fun _ : SymmetricGroup n ↦ ℂ) (1 : SymmetricGroup n)
  change eval (polytabloid lam) = 1
  simp only [polytabloid, map_sum, map_smul]
  have zeroTerm (c : colSubgroup lam) (a : rowSubgroup lam)
      (h : (c : SymmetricGroup n) * (a : SymmetricGroup n) ≠ 1) :
      (((Equiv.Perm.sign (c : SymmetricGroup n) : ℤˣ) : ℤ) : ℂ) •
        eval (EuclideanSpace.single ((c : SymmetricGroup n) * (a : SymmetricGroup n)) 1) = 0 := by
    have hz :
        eval (EuclideanSpace.single ((c : SymmetricGroup n) * (a : SymmetricGroup n)) 1) = 0 :=
      PiLp.single_eq_of_ne' 2 h 1
    rw [hz, smul_zero]
  rw [Finset.sum_eq_single (1 : colSubgroup lam)]
  · rw [Finset.sum_eq_single (1 : rowSubgroup lam)]
    · simp [eval, EuclideanSpace.single]
    · intro a _ ha
      exact zeroTerm 1 a (fun h ↦ ha (identityPair 1 a h).2)
    · simp
  · intro c _ hc
    exact Finset.sum_eq_zero (fun a _ ↦ zeroTerm c a (fun h ↦ hc (identityPair c a h).1))
  · simp

/-- The subrepresentation spanned by all left translates of the signing vector. -/
noncomputable def spechtSubrepresentation {n : ℕ} (lam : LabeledDiagram n) :
    Subrepresentation (regularRepresentation n) where
  toSubmodule := Submodule.span ℂ (Set.range (fun g ↦ regularRepresentation n g (polytabloid lam)))
  apply_mem_toSubmodule := by
    intro g f hf
    induction hf using Submodule.span_induction with
    | mem v hv =>
        obtain ⟨h, rfl⟩ := hv
        apply Submodule.subset_span
        refine ⟨g * h, ?_⟩
        simp [map_mul]
    | zero => simp
    | add x y hx hy ihx ihy =>
        simpa only [map_add] using Submodule.add_mem _ ihx ihy
    | smul a x hx ih =>
        simpa only [map_smul] using Submodule.smul_mem _ a ih

/-- The Hilbert Specht space, inheriting the inner product of the regular representation. -/
noncomputable abbrev Specht {n : ℕ} (lam : LabeledDiagram n) :=
  (spechtSubrepresentation lam).toSubmodule

/-- The restriction of the regular action to the Hilbert Specht space. -/
noncomputable def spechtRepresentation {n : ℕ} (lam : LabeledDiagram n) :
    Representation ℂ (SymmetricGroup n) (Specht lam) :=
  (spechtSubrepresentation lam).toRepresentation

/-- Read the disjoint union of the three blocks as the consecutive slots in `Fin n`. -/
def blockLabels {u v l n : ℕ} (h : u + v + l = n) : (Fin u ⊕ Fin v) ⊕ Fin l ≃ Fin n :=
  ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin l))).trans finSumFinEquiv).trans (finCongr h)

/-- The group homomorphism acting by each input permutation on its own consecutive block. -/
def blockEmbedding {u v l n : ℕ} (h : u + v + l = n) :
    SymmetricGroup u × SymmetricGroup v × SymmetricGroup l →* SymmetricGroup n where
  toFun p := (blockLabels h).permCongr ((p.1.sumCongr p.2.1).sumCongr p.2.2)
  map_one' := by
    apply Equiv.ext
    intro x
    let e := blockLabels h
    let p : SymmetricGroup u × SymmetricGroup v × SymmetricGroup l := 1
    change e (((p.1.sumCongr p.2.1).sumCongr p.2.2) (e.symm x)) = x
    calc
      _ = e (e.symm x) := by
        congr 1
        generalize e.symm x = y
        rcases y with (a | c)
        · rcases a with (a | b) <;> rfl
        · rfl
      _ = x := e.apply_symm_apply x
  map_mul' p q := by
    apply Equiv.ext
    intro x
    simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    congr 1
    generalize (blockLabels h).symm x = y
    rcases y with (a | c)
    · rcases a with (a | b) <;> rfl
    · rfl

/-- The outer tensor product with the middle Specht factor taken on the transposed diagram. -/
noncomputable def signedTensorRepresentation {u v l : ℕ}
    (α : LabeledDiagram u) (β : LabeledDiagram v) (γ : LabeledDiagram l) :
    Representation ℂ (SymmetricGroup u × SymmetricGroup v × SymmetricGroup l)
      ((Specht α ⊗[ℂ] Specht β.transpose) ⊗[ℂ] Specht γ) :=
  Representation.tprod
    (Representation.tprod ((spechtRepresentation α).comp (MonoidHom.fst _ _))
      ((spechtRepresentation β.transpose).comp ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _))))
    ((spechtRepresentation γ).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))

/-- The signed tensor product embeds equivariantly in the restriction to the consecutive blocks. -/
def SignedOccurrence {u v l n : ℕ} (h : u + v + l = n)
    (α : LabeledDiagram u) (β : LabeledDiagram v) (γ : LabeledDiagram l)
    (lam : LabeledDiagram n) : Prop :=
  ∃ f : Representation.IntertwiningMap (signedTensorRepresentation α β γ)
      ((spechtRepresentation lam).comp (blockEmbedding h)), Function.Injective f

/-- Permutations of the labeled cube preserving the word on every coordinate other than `i`. -/
def coordinateSubgroup {d : ℕ} (e : (Fin d → Bool) ≃ Fin (2 ^ d)) (i : Fin d) :
    Subgroup (SymmetricGroup (2 ^ d)) :=
  fiberSubgroup (fun x (j : {j : Fin d // j ≠ i}) ↦ e.symm x j.val)

open scoped Classical in
/-- Average the Specht action over all permutations in the coordinate-fiber subgroup. -/
noncomputable def layerOperator {d : ℕ} (lam : LabeledDiagram (2 ^ d))
    (e : (Fin d → Bool) ≃ Fin (2 ^ d)) (i : Fin d) : Specht lam →ₗ[ℂ] Specht lam := by
  let H := coordinateSubgroup e i
  letI : Invertible (Fintype.card H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos))
  exact Representation.averageMap ((spechtRepresentation lam).comp H.subtype)

open scoped Classical in
/-- The coordinate average projects onto the subspace fixed by the coordinate-fiber subgroup. -/
theorem layerOperator_isProj {d : ℕ} (lam : LabeledDiagram (2 ^ d))
    (e : (Fin d → Bool) ≃ Fin (2 ^ d)) (i : Fin d) :
    LinearMap.IsProj
      (Representation.invariants ((spechtRepresentation lam).comp (coordinateSubgroup e i).subtype))
      (layerOperator lam e i) := by
  let H := coordinateSubgroup e i
  let _ : Invertible (Fintype.card H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos))
  exact Representation.isProj_averageMap ((spechtRepresentation lam).comp H.subtype)

/-- Apply the layers in a prescribed list order, with the earliest operator acting first. -/
noncomputable def orderedOperator {d : ℕ} (lam : LabeledDiagram (2 ^ d))
    (e : (Fin d → Bool) ≃ Fin (2 ^ d)) (order : List (Fin d)) : Specht lam →ₗ[ℂ] Specht lam :=
  order.foldl (fun p i ↦ layerOperator lam e i * p) 1

/-- The full sweep applies the coordinate averages in order `0, …, d - 1`. -/
noncomputable def sweepOperator {d : ℕ} (lam : LabeledDiagram (2 ^ d))
    (e : (Fin d → Bool) ≃ Fin (2 ^ d)) : Specht lam →ₗ[ℂ] Specht lam :=
  orderedOperator lam e (List.finRange d)

/-- The adjoint square of the full sweep in the inherited counting Hilbert norm. -/
noncomputable def sweepSquare {d : ℕ} (lam : LabeledDiagram (2 ^ d))
    (e : (Fin d → Bool) ≃ Fin (2 ^ d)) : Specht lam →ₗ[ℂ] Specht lam :=
  LinearMap.adjoint (𝕜 := ℂ) (E := Specht lam) (F := Specht lam) (sweepOperator lam e) *
    sweepOperator lam e

/-- The dimension times the real part of the trace of the `r`-th power of the adjoint square. -/
noncomputable def weightedMoment {d : ℕ} (lam : LabeledDiagram (2 ^ d))
    (e : (Fin d → Bool) ≃ Fin (2 ^ d)) (r : ℕ) : ℝ :=
  (finrank ℂ (Specht lam) : ℝ) * (LinearMap.trace ℂ (Specht lam) (sweepSquare lam e ^ r)).re

/-- The extended-real log of the weighted moment, with value `⊥` when the moment is zero. -/
noncomputable def logWeightedMoment {d : ℕ} (lam : LabeledDiagram (2 ^ d))
    (e : (Fin d → Bool) ≃ Fin (2 ^ d)) (r : ℕ) : EReal :=
  if weightedMoment lam e r = 0 then ⊥ else (Real.log (weightedMoment lam e r) : EReal)

end ProbabilityTheory.SignedSpechtSweep
