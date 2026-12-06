/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Relation

/-! Fibre readbacks for a chosen evaluated comparison of two exchanged rails.
All class spaces and projections are supplied; no quotient is constructed. -/

set_option autoImplicit false

namespace ChosenEvaluatedFibre

universe u

variable {B L R A Z QA QZ X Q : Type u}

/-- The two endpoints of a generating edge use the same boundary class. -/
def SameBoundary (dL : B → L) (dR : B → R) (v w : L ⊕ R) : Prop :=
  ∃ b : B, v = .inl (dL b) ∧ w = .inr (dR b)

abbrev GraphEq (dL : B → L) (dR : B → R) :=
  Relation.EqvGen (SameBoundary dL dR)

/-- Coverage and equality reflection are hypotheses on the chosen evaluated latch. -/
structure LatchHypotheses
    (dL : B → L) (dR : B → R) (attach : L ⊕ R → A) : Prop where
  coverage : Function.Surjective attach
  reflection : ∀ v w, attach v = attach w → GraphEq dL dR v w

/-- Soundness needs only the chosen lower equations, not coverage or reflection. -/
theorem graph_sound (dL : B → L) (dR : B → R) (attach : L ⊕ R → A)
    (glue : ∀ b, attach (.inl (dL b)) = attach (.inr (dR b)))
    {v w : L ⊕ R} (path : GraphEq dL dR v w) : attach v = attach w := by
  induction path with
  | rel _ _ edge =>
    obtain ⟨b, rfl, rfl⟩ := edge
    exact glue b
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem latch_eq_iff_graph (dL : B → L) (dR : B → R) (attach : L ⊕ R → A)
    (glue : ∀ b, attach (.inl (dL b)) = attach (.inr (dR b)))
    (latch : LatchHypotheses dL dR attach) (v w : L ⊕ R) :
    attach v = attach w ↔ GraphEq dL dR v w :=
  ⟨latch.reflection v w, graph_sound dL dR attach glue⟩

/-- Exact fibres of a supplied orbit projection for a two-element action. -/
def OrbitProjectionSpec (swap : X → X) (project : X → Q) : Prop :=
  Function.Surjective project ∧
  ∀ x y, project x = project y ↔ x = y ∨ swap x = y

def swapTag (crossed : L ≃ R) : L ⊕ R → L ⊕ R
  | .inl x => .inr (crossed x)
  | .inr y => .inl (crossed.symm y)

/-- The chosen legs, weighted comparison, exchanges, and outer projections. -/
structure Comparison (L R A Z QA QZ : Type u) where
  latchL : L → A
  latchR : R → A
  upperL : L → Z
  upperR : R → Z
  weighted : A → Z
  swapA : A → A
  swapZ : Z → Z
  crossed : L ≃ R
  projectA : A → QA
  projectZ : Z → QZ
  outgoing : QA → QZ
  left_upper (x : L) : weighted (latchL x) = upperL x
  right_upper (y : R) : weighted (latchR y) = upperR y
  left_crossed (x : L) : swapA (latchL x) = latchR (crossed x)
  right_crossed (y : R) : swapA (latchR y) = latchL (crossed.symm y)
  equivariant (a : A) : weighted (swapA a) = swapZ (weighted a)
  project_square (a : A) : outgoing (projectA a) = projectZ (weighted a)

namespace Comparison

variable (D : Comparison L R A Z QA QZ)

def attach : L ⊕ R → A := Sum.elim D.latchL D.latchR

def upper : L ⊕ R → Z := Sum.elim D.upperL D.upperR

theorem upper_eq (v : L ⊕ R) : D.weighted (D.attach v) = D.upper v := by
  cases v with
  | inl x => exact D.left_upper x
  | inr y => exact D.right_upper y

theorem swap_attach (v : L ⊕ R) : D.attach (swapTag D.crossed v) = D.swapA (D.attach v) := by
  cases v with
  | inl x => exact (D.left_crossed x).symm
  | inr y => exact (D.right_crossed y).symm

variable (dL : B → L) (dR : B → R)

/-- Both lower legs are read through the same chosen attaching map. -/
structure LowerReadback (lower : B → A) : Prop where
  left : ∀ b, D.latchL (dL b) = lower b
  right : ∀ b, D.latchR (dR b) = lower b

theorem lower_glue {lower : B → A} (h : D.LowerReadback dL dR lower) (b : B) :
    D.attach (.inl (dL b)) = D.attach (.inr (dR b)) :=
  (h.left b).trans (h.right b).symm

/-- All edges, and hence every path, stay over their original upper image. -/
theorem upper_eq_of_graph {lower : B → A} (h : D.LowerReadback dL dR lower)
    {v w : L ⊕ R} (path : GraphEq dL dR v w) : D.upper v = D.upper w :=
  (D.upper_eq v).symm.trans <|
    (congrArg D.weighted (graph_sound dL dR D.attach (D.lower_glue dL dR h) path)).trans
      (D.upper_eq w)

/-- Orbit equality on one upper fibre is closure under lower edges and, only at a
fixed target, under the actual crossed exchange. -/
def OrbitFibreSpec (z : Z) : Prop :=
  (∀ q, D.outgoing q = D.projectZ z ↔
    ∃ v, D.upper v = z ∧ D.projectA (D.attach v) = q) ∧
  (∀ v w, D.upper v = z → D.upper w = z →
    (D.projectA (D.attach v) = D.projectA (D.attach w) ↔
      GraphEq dL dR v w ∨
        (D.swapZ z = z ∧ GraphEq dL dR (swapTag D.crossed v) w)))

theorem orbit_fibre {lower : B → A} (hLower : D.LowerReadback dL dR lower)
    (hLatch : LatchHypotheses dL dR D.attach)
    (hA : OrbitProjectionSpec D.swapA D.projectA)
    (hZ : OrbitProjectionSpec D.swapZ D.projectZ) (z : Z) :
    D.OrbitFibreSpec dL dR z := by
  have eqGraph := latch_eq_iff_graph dL dR D.attach (D.lower_glue dL dR hLower) hLatch
  refine ⟨?_, ?_⟩
  · intro q
    constructor
    · intro hq
      obtain ⟨a, ha⟩ := hA.1 q
      have hz' : D.projectZ (D.weighted a) = D.projectZ z :=
        (D.project_square a).symm.trans ((congrArg D.outgoing ha).trans hq)
      rcases (hZ.2 (D.weighted a) z).mp hz' with hz | hz
      · obtain ⟨v, hv⟩ := hLatch.coverage a
        exact ⟨v, (D.upper_eq v).symm.trans ((congrArg D.weighted hv).trans hz),
          (congrArg D.projectA hv).trans ha⟩
      · obtain ⟨v, hv⟩ := hLatch.coverage (D.swapA a)
        have ha' := (hA.2 a (D.swapA a)).mpr (Or.inr rfl)
        refine ⟨v, ?_, (congrArg D.projectA hv).trans (ha'.symm.trans ha)⟩
        exact (D.upper_eq v).symm.trans <|
          (congrArg D.weighted hv).trans ((D.equivariant a).trans hz)
    · rintro ⟨v, hv, hq⟩
      exact (congrArg D.outgoing hq.symm).trans <|
        (D.project_square (D.attach v)).trans (congrArg D.projectZ ((D.upper_eq v).trans hv))
  · intro v w hv hw
    constructor
    · intro hp
      rcases (hA.2 (D.attach v) (D.attach w)).mp hp with h | h
      · exact Or.inl ((eqGraph v w).mp h)
      · refine Or.inr ⟨?_, (eqGraph (swapTag D.crossed v) w).mp ((D.swap_attach v).trans h)⟩
        calc
          D.swapZ z = D.swapZ (D.weighted (D.attach v)) :=
            congrArg D.swapZ ((D.upper_eq v).trans hv).symm
          _ = D.weighted (D.swapA (D.attach v)) := (D.equivariant (D.attach v)).symm
          _ = D.weighted (D.attach w) := congrArg D.weighted h
          _ = z := (D.upper_eq w).trans hw
    · rintro (h | ⟨_, h⟩)
      · exact congrArg D.projectA ((eqGraph v w).mpr h)
      · exact (hA.2 (D.attach v) (D.attach w)).mpr <| Or.inr <|
          (D.swap_attach v).symm.trans ((eqGraph (swapTag D.crossed v) w).mpr h)

/-- The actual lower root, its chosen latch class, and its chosen all-cell class. -/
structure RootReadback (root : B) (baseA : A) (baseZ : Z) : Prop where
  left : D.latchL (dL root) = baseA
  right : D.latchR (dR root) = baseA
  weighted_base : D.weighted baseA = baseZ
  fixed : D.swapA baseA = baseA

/-- The named root tags already agree in the graph, and the image is fixed before orbits. -/
theorem root_readbacks {root : B} {baseA : A} {baseZ : Z}
    (hRoot : D.RootReadback dL dR root baseA baseZ) :
    GraphEq dL dR (.inl (dL root)) (.inr (dR root)) ∧
    D.attach (.inl (dL root)) = baseA ∧ D.attach (.inr (dR root)) = baseA ∧
    D.swapZ baseZ = baseZ := by
  refine ⟨Relation.EqvGen.rel _ _ ⟨root, rfl, rfl⟩, hRoot.left, hRoot.right, ?_⟩
  calc
    D.swapZ baseZ = D.swapZ (D.weighted baseA) := congrArg D.swapZ hRoot.weighted_base.symm
    _ = D.weighted (D.swapA baseA) := (D.equivariant baseA).symm
    _ = D.weighted baseA := congrArg D.weighted hRoot.fixed
    _ = baseZ := hRoot.weighted_base

/-- Basepoint reflection is equivalent to root connectivity in the inner fibre. -/
def PointedFibreSpec (root : B) (baseA : A) (baseZ : Z) : Prop :=
  let rootTag : L ⊕ R := .inl (dL root)
  (∀ v, D.projectA (D.attach v) = D.projectA baseA ↔ GraphEq dL dR v rootTag) ∧
  ((∀ q, D.outgoing q = D.projectZ baseZ ↔ q = D.projectA baseA) ↔
    ∀ v, D.upper v = baseZ → GraphEq dL dR v rootTag)

theorem pointed_fibre {lower : B → A} (hLower : D.LowerReadback dL dR lower)
    (hLatch : LatchHypotheses dL dR D.attach)
    (hA : OrbitProjectionSpec D.swapA D.projectA)
    (hZ : OrbitProjectionSpec D.swapZ D.projectZ)
    {root : B} {baseA : A} {baseZ : Z}
    (hRoot : D.RootReadback dL dR root baseA baseZ) :
    D.PointedFibreSpec dL dR root baseA baseZ := by
  let rootTag : L ⊕ R := .inl (dL root)
  have hTag : D.attach rootTag = baseA := hRoot.left
  have eqGraph := latch_eq_iff_graph dL dR D.attach (D.lower_glue dL dR hLower) hLatch
  have hRootClass (v : L ⊕ R) :
      D.projectA (D.attach v) = D.projectA baseA ↔ GraphEq dL dR v rootTag := by
    constructor
    · intro hp
      have he : baseA = D.attach v := by
        rcases (hA.2 baseA (D.attach v)).mp hp.symm with h | h
        · exact h
        · exact hRoot.fixed.symm.trans h
      exact (eqGraph v rootTag).mp (he.symm.trans hTag.symm)
    · intro h
      exact congrArg D.projectA (((eqGraph v rootTag).mpr h).trans hTag)
  obtain ⟨hRepr, _⟩ := D.orbit_fibre dL dR hLower hLatch hA hZ baseZ
  refine ⟨hRootClass, ?_⟩
  constructor
  · intro h v hv
    exact (hRootClass v).mp <| (h _).mp <| (hRepr _).mpr ⟨v, hv, rfl⟩
  · intro h q
    constructor
    · intro hq
      obtain ⟨v, hv, hp⟩ := (hRepr q).mp hq
      exact hp.symm.trans ((hRootClass v).mpr (h v hv))
    · intro hq
      exact (congrArg D.outgoing hq).trans <|
        (D.project_square baseA).trans (congrArg D.projectZ hRoot.weighted_base)

end Comparison

end ChosenEvaluatedFibre
