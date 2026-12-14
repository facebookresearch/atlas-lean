/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.IncidenceFlagSubdivision
public import Mathlib.CategoryTheory.ComposableArrows.Basic

/-! # The first subdivision of a one-edge loop -/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

namespace SemiSimplicialSubdivision

-- Exactly one vertex and one edge. In higher degrees the inequality has no proofs.
def oneLoop : SemiSimplicialObject Type where
  obj a := PLift (a.unop.len ≤ 1)
  map f := ↾fun x ↦ ⟨by
    have h := Fintype.card_le_of_injective _ (SemiSimplexCategory.homEquiv f.unop).injective
    simp only [Fintype.card_fin, Nat.add_le_add_iff_right] at h
    exact h.trans x.down⟩
  map_id _ := by apply ConcreteCategory.hom_ext; intro _; exact Subsingleton.elim _ _
  map_comp _ _ := by apply ConcreteCategory.hom_ext; intro _; exact Subsingleton.elim _ _

lemma loop_size (k : ℕ) : Nonempty (oneLoop _⦋k⦌ₛ) ↔ k ≤ 1 :=
  ⟨fun ⟨x⟩ ↦ x.down, fun h ↦ ⟨⟨h⟩⟩⟩

def loopNode : oneLoop.Elementsᵒᵖ := op (oneLoop.elementsMk (op ⦋0⦌ₛ) ⟨by decide⟩)
def loopPetal : oneLoop.Elementsᵒᵖ := op (oneLoop.elementsMk (op ⦋1⦌ₛ) ⟨by decide⟩)

def endArrow (i : Fin 2) : loopNode ⟶ loopPetal :=
  (Functor.Elements.homMk (F := oneLoop) (x := loopPetal.unop) (y := loopNode.unop)
    (select (a := ⦋1⦌ₛ) i).op (by rfl)).op

def halfEdge (i : Fin 2) : Flag oneLoop 1 where
  chain := ComposableArrows.mk₁ (endArrow i)
  increasing := by
    intro a b h
    have ha : a = 0 := by apply Fin.ext; change a.val = 0; omega
    have hb : b = 1 := by apply Fin.ext; change b.val = 1; omega
    subst a; subst b; exact Nat.zero_lt_one

-- Read which original end of the edge the marked incidence hits.
private def oldEnd (p : Flag oneLoop 1) : ℕ :=
  (SemiSimplexCategory.homEquiv (p.intoParent 0) 0).val

lemma halfEdge_ne : halfEdge 0 ≠ halfEdge 1 := by
  intro e; have h := congrArg oldEnd e; exact Nat.zero_ne_one h

lemma halfEdge_vertices (j : Fin 2) :
    vertex (X := subdivision oneLoop) (a := ⦋1⦌ₛ) (halfEdge 0) j =
      vertex (X := subdivision oneLoop) (a := ⦋1⦌ₛ) (halfEdge 1) j := by
  apply (barycenterEquiv oneLoop).injective
  rw [selected_barycenter, selected_barycenter]
  fin_cases j <;> rfl

/-- **The first subdivision of a one-edge loop has two edges with the same vertices.**

Start with one vertex and one edge whose two endpoints are that vertex. In the first
subdivision, the two ways of including the vertex into the edge give distinct edges with
the same ordered pair of endpoints. Thus one subdivision need not be an abstract complex.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 23, printed p. 133. -/
lemma loop_first_not_abstract : ∃ p q : (subdivision oneLoop) _⦋1⦌ₛ, p ≠ q ∧
    ∀ j, vertex (a := ⦋1⦌ₛ) p j = vertex (a := ⦋1⦌ₛ) q j :=
  ⟨halfEdge 0, halfEdge 1, halfEdge_ne, halfEdge_vertices⟩

end SemiSimplicialSubdivision
