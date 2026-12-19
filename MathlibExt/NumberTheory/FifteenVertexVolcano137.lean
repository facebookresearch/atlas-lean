/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.IsogenyVolcano
public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

namespace MetaMathlibExt
namespace Volcano137
open WeierstrassCurve

private instance prime137 : Fact (Nat.Prime 137) := ⟨by decide⟩
private abbrev F := ZMod 137

private def jvals : Fin 15 → F := ![54, 45, 73, 3, 12, 67, 85, 36, 51, 29, 90, 44, 94, 89, 113]
private def parent (i : Fin 15) : Fin 15 := ⟨(i.val - 1) / 2, by omega⟩
private def lev (i : Fin 15) : Fin 4 :=
  if i.val = 0 then 0 else if i.val < 3 then 1 else if i.val < 7 then 2 else 3
private def mult (i j : Fin 15) : ℕ := if parent i = j ∨ parent j = i then 1 else 0
private def G : Multigraph (Fin 15) := ⟨mult, by intro i j; simp only [mult, or_comm]⟩

private lemma conn : G.IsConnected := by
  have up (i : Fin 15) : G.Connected i (parent i) := .single (by simp [Multigraph.Adj, G, mult])
  have dn (i : Fin 15) : G.Connected (parent i) i := .single (by simp [Multigraph.Adj, G, mult])
  have top : ∀ i : Fin 15, parent (parent (parent i)) = 0 := by decide
  intro i j
  have left := ((up i).trans (up _)).trans (up _)
  have right := ((dn (parent (parent j))).trans (dn _)).trans (dn _)
  rw [top] at left right; exact left.trans right

private def C : IsogenyVolcano 2 where
  prime := by decide
  V := Fin 15
  instFintype := inferInstance
  instDecEq := inferInstance
  graph := G
  depth := 3
  level := lev
  level_surj := by decide +kernel
  surfaceDegree := 1
  surfaceDegree_le := by decide
  surface_regular := by decide +kernel
  unique_parent := by decide +kernel
  edges_between_levels := by decide +kernel
  degree_eq := by decide +kernel
  connected := conn

/-- The classical level-two equation, evaluated in the coefficient ring. -/
@[expose] public def modularTwo {R : Type*} [CommRing R] (x y : R) : R :=
  x ^ 3 + y ^ 3 - x ^ 2 * y ^ 2 + 1488 * x * y * (x + y) - 162000 * (x ^ 2 + y ^ 2) +
    40773375 * x * y + 8748000000 * (x + y) - 157464000000000

private def AB (x : F) : F × F := let k := x / (1728 - x); (3 * k, 2 * k)
private def cubic (v : F × F) (r : F) := r ^ 3 + v.1 * r + v.2
private def J (v : F × F) := 1728 * 4 * v.1 ^ 3 / (4 * v.1 ^ 3 + 27 * v.2 ^ 2)
private def quotientAB (v : F × F) (r : F) : F × F :=
  let t := 3 * r ^ 2 + v.1
  (v.1 - 5 * t, v.2 - 7 * r * t)
private def targets (i : Fin 15) : List F :=
  let v := AB (jvals i)
  ((List.finRange 137).filter fun r => cubic v r = 0).map fun r => J (quotientAB v r)
private def row (i : Fin 15) := ((List.finRange 15).filter fun j => mult i j = 1).map jvals
private lemma edgeCheck : ∀ i : Fin 15, (targets i).Perm (row i) := by decide +kernel
private lemma roots : ∀ (i : Fin 15) (y : F), modularTwo (jvals i) y = 0 ↔ y ∈ row i := by
  decide +kernel
private def W : WeierstrassCurve F := ⟨0, 0, 0, 115, 31⟩
private instance smooth : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by decide)⟩
private lemma surfaceTrace : W.toAffine.frobeniusTrace = 6 := by
  classical
  rw [Affine.frobeniusTrace_eq, Affine.natCard_point_eq_natCard_affineSolutions_add_one,
    Nat.card_zmod, Nat.card_eq_fintype_card]
  have eq : {z : F × F // W.toAffine.Equation z.1 z.2} ≃
      {z : F × F // z.2 ^ 2 = z.1 ^ 3 + 115 * z.1 + 31} :=
    Equiv.subtypeEquivRight fun _ => by simp [W, Affine.equation_iff]
  rw [Fintype.card_congr eq, Fintype.card_subtype]
  have cnt : (Finset.univ.filter (fun z : F × F => z.2 ^ 2 = z.1 ^ 3 + 115 * z.1 + 31)).card =
      131 := by decide +kernel
  omega
end Volcano137
open Volcano137 WeierstrassCurve

/-- **A fifteen-vertex two-isogeny volcano over the field of 137 elements.**
The component containing 54 has depth three and one loop at its surface. In level order its
invariants are 54; 45, 73; 3, 12, 67, 85; and 36, 51, 29, 90, 44, 94, 89, 113.
Each consecutive pair on a lower level has the corresponding vertex on the preceding level
as its parent. These and the loop are all the edges. The surface model
$y^2=x^3+115x+31$ has trace six, so is ordinary, and $6^2-4\cdot137=-8\cdot8^2$.

Source: posed as an exercise in Andrew Sutherland, MIT 18.783 Elliptic Curves, Spring 2021,
Problem Set 12, Problem 1(c), p. 2,
<https://math.mit.edu/classes/18.783/2021/ProblemSet12.pdf#page=2>. The field, levels,
quotient invariants and trace are derived here. -/
public theorem fifteen_vertex_two_isogeny_volcano_over_137 :
    letI primeField137 : Fact (Nat.Prime 137) := ⟨by decide⟩
    let js : Fin 15 → ZMod 137 :=
      ![54, 45, 73, 3, 12, 67, 85, 36, 51, 29, 90, 44, 94, 89, 113]
    let W : WeierstrassCurve (ZMod 137) := ⟨0, 0, 0, 115, 31⟩
    (∃ _ell : W.IsElliptic, W.j = 54 ∧ W.toAffine.frobeniusTrace = 6) ∧
      Function.Injective js ∧ ∃ V : IsogenyVolcano.{0} 2, ∃ e : Fin 15 ≃ V.V,
        V.depth = 3 ∧ V.surfaceDegree = 1 ∧
        (∀ i, (V.level (e i)).val = if i.val = 0 then 0 else if i.val < 3 then 1 else
          if i.val < 7 then 2 else 3) ∧
        (∀ i j, V.graph.edgeMult (e i) (e j) = if (i.val - 1) / 2 = j.val ∨
          (j.val - 1) / 2 = i.val then 1 else 0) ∧
        ∀ i, let k := js i / (1728 - js i)
          let a := 3 * k
          let b := 2 * k
          let nbr := ((List.finRange 137).filter fun r => r ^ 3 + a * r + b = 0).map fun r =>
            let t := 3 * r ^ 2 + a
            let A := a - 5 * t
            let B := b - 7 * r * t
            1728 * 4 * A ^ 3 / (4 * A ^ 3 + 27 * B ^ 2)
          let row := ((List.finRange 15).filter fun j => V.graph.edgeMult (e i) (e j) = 1).map js
          nbr.Perm row ∧ ∀ y, modularTwo (js i) y = 0 ↔ y ∈ row := by
  refine ⟨⟨smooth, ?_, surfaceTrace⟩, ?_, C, Equiv.refl _, rfl, rfl, ?_, ?_, ?_⟩
  · change W.j = 54; rw [WeierstrassCurve.j_eq]; decide +kernel
  · exact (by decide +kernel : ∀ i j, jvals i = jvals j → i = j)
  · exact (by decide +kernel : ∀ i, (lev i).val = if i.val = 0 then 0 else if i.val < 3
      then 1 else if i.val < 7 then 2 else 3)
  · exact (by decide +kernel : ∀ i j, mult i j = if (i.val - 1) / 2 = j.val ∨
      (j.val - 1) / 2 = i.val then 1 else 0)
  · intro i; exact ⟨edgeCheck i, roots i⟩
end MetaMathlibExt
