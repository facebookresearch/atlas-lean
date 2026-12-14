/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SemiSimplicialObject.SecondSubdivision
import MathlibExt.AlgebraicTopology.SemiSimplicialObject.OneLoopSubdivision

/-! # Ordinary-import checks for the two barycentric subdivisions -/

noncomputable section

open CategoryTheory Opposite Function SemiSimplicialSubdivision
open scoped Simplicial

universe u

variable {X : SemiSimplicialObject (Type u)} {k l : ℕ}

example (p : Flag X l) (e : Fin (k + 1) ↪o Fin (l + 1)) (i : Fin (k + 1)) :
    (p.restrict e).chain.obj i = p.chain.obj (e i) := p.obj_restrict e i

example (p : Flag X k) : StrictMono fun i ↦ dim (p.chain.obj i) := p.increasing
example : DistinctVertices (subdivision X) := subdivision_vertices X
example : (subdivision X) _⦋0⦌ₛ ≃ X.Elementsᵒᵖ := barycenterEquiv X

example (p : Flag X 0) : barycenterEquiv X p = CategoryTheory.nerveEquiv p.chain := rfl
example (a : X.Elementsᵒᵖ) : ((barycenterEquiv X).symm a).chain =
    CategoryTheory.nerveEquiv.symm a := rfl

example (p : Flag X k) (i : Fin (k + 1)) :
    barycenterEquiv X (vertex (X := subdivision X) (a := ⦋k⦌ₛ) p i) = p.chain.obj i :=
  selected_barycenter p i
example {a b : X.Elementsᵒᵖ} (f g : a ⟶ b) (h : DistinctVertices X) : f = g :=
  incidence_unique h f g
example {a b : (subdivision X).Elementsᵒᵖ} (f g : a ⟶ b) : f = g :=
  incidence_unique (subdivision_vertices X) f g

example (p : Flag X k) : StrictMono p.parentSupport := p.parentSupport_nested
example (p : Flag X k) : p.parentSupport (Fin.last k) = Finset.univ := p.parentSupport_last
example (p : Flag X k) (i : Fin (k + 1)) :
    (p.parentSupport i).card = dim (p.chain.obj i) + 1 := p.parentSupport_card i
example (p : Flag X k) :
    Flag.fromParent p.shape p.increasing (p.chain.obj (Fin.last k)).unop.val = p := p.rebuild

example (s : Finset X.Elementsᵒᵖ) : s ∈ orderComplex X ↔
    s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, Below a b ∨ Below b a := face_iff s
example (p : OrderedFace X k) : p.support ∈ orderComplex X := p.face
example (p : OrderedFace X k) : p.support.card = k + 1 := p.support_card
example (p q : OrderedFace X k) (h : p.support = q.support) : p = q :=
  OrderedFace.support_injective h
example (s : Finset X.Elementsᵒᵖ) (hs : s ∈ orderComplex X) (hc : s.card = k + 1) :
    ∃ p : OrderedFace X k, p.support = s := OrderedFace.support_onto s hs hc

example (h : DistinctVertices X) : subdivision X ≅ faceDiagram X := subdivisionIso h
example : subdivision (subdivision X) ≅ faceDiagram (subdivision X) := secondSubdivisionIso X
example : (subdivision (subdivision X)) _⦋k⦌ₛ ≃
    {s : Finset (subdivision X).Elementsᵒᵖ // s ∈ orderComplex (subdivision X) ∧
      s.card = k + 1} := secondFaces X k

open Classical in
example (p : Flag (subdivision X) k) :
    (secondFaces X k p).val = Finset.univ.image p.chain.obj := secondFaces_apply p
open Classical in
example (p : Flag (subdivision X) l) (e : Fin (k + 1) ↪o Fin (l + 1)) :
    (secondFaces X k (p.restrict e)).val = Finset.univ.image (fun i ↦ p.chain.obj (e i)) :=
  secondFaces_restrict p e

example : Nonempty (oneLoop _⦋1⦌ₛ) := (loop_size 1).mpr le_rfl
example : ¬ Nonempty (oneLoop _⦋2⦌ₛ) := fun h ↦ (by decide : ¬ 2 ≤ 1) ((loop_size 2).mp h)
example : halfEdge 0 ≠ halfEdge 1 := halfEdge_ne
example : ∃ p q : (subdivision oneLoop) _⦋1⦌ₛ, p ≠ q ∧
    ∀ j, vertex (a := ⦋1⦌ₛ) p j = vertex (a := ⦋1⦌ₛ) q j := loop_first_not_abstract
