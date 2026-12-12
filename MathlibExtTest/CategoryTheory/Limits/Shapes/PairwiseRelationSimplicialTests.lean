/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Limits.Shapes.PairwiseRelationSimplicial
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Tests for simplicial objects of pairwise-related tuples

The reflexive path `0—1—2` realizes both incident edges, but not the ordered
triple `(0, 1, 2)`. This distinguishes the construction from strings of edges.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace CategoryTheory.Limits.PairwiseRelation

private abbrev Vertex := Fin 3

private def adjacent (x y : Vertex) : Prop :=
  x.val ≤ y.val + 1 ∧ y.val ≤ x.val + 1

private abbrev PathEdge : Type := TypeCat.ROfRel adjacent

private abbrev path : PathEdge ⟶ Vertex ⨯ Vertex :=
  prod.lift (TypeCat.p₁OfRel adjacent) (TypeCat.p₂OfRel adjacent)

private def pathRefl : ReflexiveRelation (TypeCat.p₁OfRel adjacent) (TypeCat.p₂OfRel adjacent) :=
  TypeCat.ReflexiveRelation.ofRefl ⟨fun x ↦ ⟨Nat.le_succ x.val, Nat.le_succ x.val⟩⟩

private instance : Mono path := mono_prodLift pathRefl.toJointlyMono₂

private abbrev pathDiagonal : Vertex ⟶ PathEdge := pathRefl.r

private theorem pathDiagonal_spec :
    pathDiagonal ≫ path = prod.lift (𝟙 Vertex) (𝟙 Vertex) := by
  rw [prod.comp_lift, pathRefl.reflexivity₁, pathRefl.reflexivity₂]

private abbrev pathSimplicial : SimplicialObject (Type) := simplicialOfReflexiveRelation pathRefl

private theorem factor_iff (x y : PUnit ⟶ Vertex) :
    (∃ a : PUnit ⟶ PathEdge, a ≫ path = prod.lift x y) ↔ adjacent (x .unit) (y .unit) := by
  constructor
  · rintro ⟨a, ha⟩
    have hfst : a ≫ TypeCat.p₁OfRel adjacent = x := by
      simpa only [path, Category.assoc, prod.lift_fst] using
        congrArg (fun k : PUnit ⟶ Vertex ⨯ Vertex ↦ k ≫ prod.fst) ha
    have hsnd : a ≫ TypeCat.p₂OfRel adjacent = y := by
      simpa only [path, Category.assoc, prod.lift_snd] using
        congrArg (fun k : PUnit ⟶ Vertex ⨯ Vertex ↦ k ≫ prod.snd) ha
    have hx := congrArg (fun k : PUnit ⟶ Vertex ↦ k PUnit.unit) hfst
    have hy := congrArg (fun k : PUnit ⟶ Vertex ↦ k PUnit.unit) hsnd
    change (a PUnit.unit).val.1 = x PUnit.unit at hx
    change (a PUnit.unit).val.2 = y PUnit.unit at hy
    rw [← hx, ← hy]
    exact (a PUnit.unit).property
  · intro h
    refine ⟨↾(fun t ↦ ⟨(x t, y t), by cases t; exact h⟩), ?_⟩
    apply prod.hom_ext
    · simp only [path, Category.assoc, prod.lift_fst]
      rfl
    · simp only [path, Category.assoc, prod.lift_snd]
      rfl

private def twoVertices (x y : Vertex) (i : Fin 2) : PUnit ⟶ Vertex :=
  ↾(fun _ ↦ Fin.cases x (fun _ ↦ y) i)

private lemma exists_edge (x y : Vertex) (h : adjacent x y) :
    ∃ f : PUnit ⟶ Tuple path 1, ∀ i, f ≫ vertex path 1 i = twoVertices x y i := by
  have hPairs (e : Edge 1) : ∃ a : PUnit ⟶ PathEdge,
      a ≫ path = prod.lift (twoVertices x y e.1.1) (twoVertices x y e.1.2) := by
    have he := e.2
    have hFirst : e.1.1 = 0 := Fin.ext (show e.1.1.val = 0 by omega)
    have hSecond : e.1.2 = 1 := Fin.ext (show e.1.2.val = 1 by omega)
    rw [hFirst, hSecond, factor_iff]
    exact h
  let p := (⟨twoVertices x y, hPairs⟩ : { v : Fin 2 → (PUnit ⟶ Vertex) //
    ∀ e : Edge 1, ∃ a : PUnit ⟶ PathEdge, a ≫ path = prod.lift (v e.1.1) (v e.1.2) })
  refine ⟨(homEquiv path 1).symm p, fun i ↦ ?_⟩
  change ((homEquiv path 1) ((homEquiv path 1).symm p)).val i = p.val i
  rw [Equiv.apply_symm_apply]

example : ∃ f : PUnit ⟶ Tuple path 1, ∀ i, f ≫ vertex path 1 i = twoVertices 0 1 i :=
  exists_edge 0 1 (by unfold adjacent; decide)

example : ∃ f : PUnit ⟶ Tuple path 1, ∀ i, f ≫ vertex path 1 i = twoVertices 1 2 i :=
  exists_edge 1 2 (by unfold adjacent; decide)

example : ¬ ∃ f : PUnit ⟶ Tuple path 2, ∀ i, f ≫ vertex path 2 i = ↾(fun _ ↦ i) := by
  rintro ⟨f, hv⟩
  let e : Edge 2 := ⟨(0, 2), by decide⟩
  have h := (homEquiv path 2 f).property e
  change ∃ a : PUnit ⟶ PathEdge,
    a ≫ path = prod.lift (f ≫ vertex path 2 0) (f ≫ vertex path 2 2) at h
  rw [hv 0, hv 2, factor_iff] at h
  exact (by unfold adjacent; decide : ¬ adjacent 0 2) h

example : pathSimplicial.obj (Opposite.op ⦋0⦌) ≅ Vertex := zeroIso path

-- The first face of an actual 2-simplex retains vertices 1 and 2.
example : pathSimplicial.δ (n := 1) 0 ≫ vertex path 1 0 = vertex path 2 1 ∧
    pathSimplicial.δ (n := 1) 0 ≫ vertex path 1 1 = vertex path 2 2 :=
  ⟨face_vertex path pathDiagonal pathDiagonal_spec 0 0,
    face_vertex path pathDiagonal pathDiagonal_spec 0 1⟩

example : pathSimplicial.δ (n := 1) 0 ≫ edge path 1 ⟨(0, 1), by decide⟩ =
    edge path 2 ⟨(1, 2), by decide⟩ :=
  reindex_edge_of_lt path pathDiagonal pathDiagonal_spec (SimplexCategory.δ 0)
    ⟨(0, 1), by decide⟩ (by decide)

-- The zeroth degeneracy repeats the initial vertex, using the actual diagonal witness.
example : pathSimplicial.σ (n := 1) 0 ≫ vertex path 2 0 = vertex path 1 0 ∧
    pathSimplicial.σ (n := 1) 0 ≫ vertex path 2 1 = vertex path 1 0 ∧
    pathSimplicial.σ (n := 1) 0 ≫ vertex path 2 2 = vertex path 1 1 :=
  ⟨degeneracy_vertex path pathDiagonal pathDiagonal_spec 0 0,
    degeneracy_vertex path pathDiagonal pathDiagonal_spec 0 1,
    degeneracy_vertex path pathDiagonal pathDiagonal_spec 0 2⟩

example : pathSimplicial.σ (n := 1) 0 ≫ edge path 2 ⟨(0, 1), by decide⟩ =
    vertex path 1 0 ≫ pathDiagonal :=
  reindex_edge_of_eq path pathDiagonal pathDiagonal_spec (SimplexCategory.σ 0)
    ⟨(0, 1), by decide⟩ (by decide)

-- Two distinct loops have the same endpoints; the chosen diagonal is the false loop.
private def selectLoop (w : Bool) : PUnit ⟶ Bool := ↾(fun _ ↦ w)

private def loopEndpoint : Bool ⟶ PUnit := ↾(fun _ ↦ PUnit.unit)

private abbrev loopRelation : Bool ⟶ PUnit ⨯ PUnit :=
  loopEndpoint ≫ prod.lift (𝟙 PUnit) (𝟙 PUnit)

private theorem selectLoop_endpoint (w : Bool) : selectLoop w ≫ loopEndpoint = 𝟙 PUnit := by
  ext p

private theorem selectLoop_relation (w : Bool) :
    selectLoop w ≫ loopRelation = prod.lift (𝟙 PUnit) (𝟙 PUnit) := by
  change selectLoop w ≫ loopEndpoint ≫ prod.lift (𝟙 PUnit) (𝟙 PUnit) = _
  rw [← Category.assoc, selectLoop_endpoint, Category.id_comp]

example : ¬ Mono loopRelation := by
  intro h
  have hinj := (mono_iff_injective loopRelation).mp h
  exact Bool.false_ne_true (hinj (show loopRelation false = loopRelation true from rfl))

private abbrev loopSimplicial : SimplicialObject Type :=
  simplicial loopRelation (selectLoop false) (selectLoop_relation false)

private abbrev edge01 : Edge 1 := ⟨(0, 1), by decide⟩

private abbrev repeated01 : Edge 2 := ⟨(0, 1), by decide⟩

private abbrev retained12 : Edge 2 := ⟨(1, 2), by decide⟩

private def loopPoint (w : Bool) : PUnit ⟶ Tuple loopRelation 1 :=
  lift loopRelation 1 (fun _ ↦ 𝟙 PUnit) (fun _ ↦ selectLoop w) (fun _ ↦ selectLoop_relation w)

private theorem loopPoint_vertex (w : Bool) (j : Fin 2) :
    loopPoint w ≫ vertex loopRelation 1 j = 𝟙 PUnit := lift_vertex loopRelation 1 _ _ _ j

private theorem loopPoint_edge (w : Bool) :
    loopPoint w ≫ edge loopRelation 1 edge01 = selectLoop w := lift_edge loopRelation 1 _ _ _ _

-- The two points with the same vertices are distinguished by their edge projections.
example : (∀ j, loopPoint false ≫ vertex loopRelation 1 j =
    loopPoint true ≫ vertex loopRelation 1 j) ∧ loopPoint false ≠ loopPoint true := by
  refine ⟨fun j ↦ (loopPoint_vertex false j).trans (loopPoint_vertex true j).symm, ?_⟩
  intro h
  have he := congrArg (fun f : PUnit ⟶ Tuple loopRelation 1 ↦ f ≫ edge loopRelation 1 edge01) h
  rw [loopPoint_edge, loopPoint_edge] at he
  exact Bool.false_ne_true (congrArg (fun f : PUnit ⟶ Bool ↦ f PUnit.unit) he)

-- Repeating the first vertex inserts the chosen loop on the collapsed pair and keeps the
-- original witness on the retained pair, even though all the vertex values are equal.
example : loopPoint true ≫ loopSimplicial.σ (n := 1) 0 ≫ edge loopRelation 2 repeated01 =
      selectLoop false ∧
    loopPoint true ≫ loopSimplicial.σ (n := 1) 0 ≫ edge loopRelation 2 retained12 =
      selectLoop true := by
  have h01 := reindex_edge_of_eq loopRelation (selectLoop false) (selectLoop_relation false)
    (SimplexCategory.σ (n := 1) 0) repeated01 (by decide)
  change loopSimplicial.σ (n := 1) 0 ≫ edge loopRelation 2 repeated01 =
    vertex loopRelation 1 0 ≫ selectLoop false at h01
  have h12 := reindex_edge_of_lt loopRelation (selectLoop false) (selectLoop_relation false)
    (SimplexCategory.σ (n := 1) 0) retained12 (by decide)
  change loopSimplicial.σ (n := 1) 0 ≫ edge loopRelation 2 retained12 =
    edge loopRelation 1 edge01 at h12
  constructor
  · calc
      _ = loopPoint true ≫ (vertex loopRelation 1 0 ≫ selectLoop false) :=
        congrArg (fun k : Tuple loopRelation 1 ⟶ Bool ↦ loopPoint true ≫ k) h01
      _ = _ := by rw [← Category.assoc, loopPoint_vertex, Category.id_comp]
  · exact (congrArg (fun k : Tuple loopRelation 1 ⟶ Bool ↦ loopPoint true ≫ k) h12).trans
      (loopPoint_edge true)

-- Deleting the repeated vertex after that degeneracy recovers the original true witness.
example : loopPoint true ≫ (loopSimplicial.σ (n := 1) 0 ≫ loopSimplicial.δ 0) ≫
    edge loopRelation 1 edge01 = selectLoop true := by
  calc
    _ = loopPoint true ≫ 𝟙 (Tuple loopRelation 1) ≫ edge loopRelation 1 edge01 :=
      congrArg (fun k : Tuple loopRelation 1 ⟶ Tuple loopRelation 1 ↦
        loopPoint true ≫ k ≫ edge loopRelation 1 edge01)
        (loopSimplicial.δ_comp_σ_self (i := (0 : Fin 2)))
    _ = _ := by rw [Category.id_comp, loopPoint_edge]

end CategoryTheory.Limits.PairwiseRelation
