/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Constructions.AcyclicPresentation
public import MathlibExt.AlgebraicTopology.CellularHomology.AcyclicPresentation
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Integral chains on the flag triangles of the two-relator quotient

There are four half edges in the Cayley graph quotient. Each polygon adds a spoke to its
center from every corner and every side midpoint. For the middle chain group a convenient
basis consists of four tree edges and all twenty-six triangle boundaries.
-/

public section

namespace AcyclicPresentation.Flags

open Polyhedron Matrix CategoryTheory Limits HomologicalComplex

abbrev Rim := Fin 8 ⊕ Fin 5
abbrev Edge := (Bool × Bool) ⊕ (Rim × Bool)
abbrev Index := (Bool × Bool) ⊕ (Rim × Bool)

@[expose] def pack : (r : Bool) → Slot r → Rim | false => .inl | true => .inr

@[expose] def flag : Rim → Bool → Flag | .inl i, t => ⟨false, i, t⟩ | .inr i, t => ⟨true, i, t⟩

@[expose] def tree : Bool × Bool → Edge
  | (false,e) => .inl (e,false)
  | (true,false) => .inr (.inl 0,false)
  | (true,true) => .inr (.inr 0,false)

@[expose] def half (f : Flag) : Edge := .inl ((side f.face f.slot).1,
  if (side f.face f.slot).2 then f.tip else !f.tip)

@[expose] def radial (f : Flag) : Edge := .inr (pack f.face (if f.tip then following f.face f.slot
  else f.slot), false)

@[expose] def spoke (f : Flag) : Edge := .inr (pack f.face f.slot, true)

/-- **Oriented incidence of a flag triangle.** Order its vertices as old vertex, midpoint,
face center. Its boundary is the midpoint spoke minus the corner spoke plus the directed
half edge from the chosen vertex to the midpoint. For a backward letter the two half-edge
labels are reversed. All indices refer to the lifted polygons after forgetting the sheet.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.38, printed p. 142, for the two attaching words.
The flag subdivision and its signed incidence are derived here. -/
@[expose] def triangle (f : Flag) : Edge → ℤ :=
  Pi.single (spoke f) 1 - Pi.single (radial f) 1 + Pi.single (half f) 1

@[expose] def columns : Matrix Edge Index ℤ := fun e i => match i with
  | .inl k => (Pi.single (tree k) 1 : Edge → ℤ) e
  | .inr (j,t) => triangle (flag j t) e

private def read (z : Edge → ℤ) : Index → ℤ
  | .inl k => z (tree k)
  | .inr (j,t) => z (spoke (flag j t)) - z (radial (flag j t)) + z (half (flag j t))

-- First recover the period around each polygon, then the two edge periods from the
-- transpose of the two-by-two unimodular exponent matrix.
private def jump (v : Index → ℤ) (j : Rim) := v (.inr (j,false)) - v (.inr (j,true))
private def period (v : Index → ℤ) (r : Bool) := ∑ i : Slot r, jump v (pack r i)
private def loopValue (v : Index → ℤ) (e : Bool) :=
  if e then -2 * period v false - 5 * period v true
  else -period v false - 3 * period v true

-- Reconstruct a corner spoke by summing the consecutive triangle differences from corner zero.
private def ray (v : Index → ℤ) (r : Bool) (i : Slot r) := v (.inl (true,r)) +
  ∑ j : Slot r, if j.val < i.val then jump v (pack r j) -
    (if (side r j).2 then loopValue v (side r j).1 else -loopValue v (side r j).1) else 0

private def halfValue (v : Index → ℤ) (e tip : Bool) :=
  v (.inl (false,e)) - (if tip then loopValue v e else 0)

private def retrieve (v : Index → ℤ) : Edge → ℤ
  | .inl (e,t) => halfValue v e t
  | .inr (j,t) =>
    let f := flag j false
    let x := ray v f.face f.slot
    if t then v (.inr (j,false)) + x - halfValue v (side f.face f.slot).1 (!(side f.face f.slot).2)
    else x

private def rows : Matrix Index Edge ℤ := fun i => retrieve (Pi.single i 1)

private lemma pair_column (z : Edge → ℤ) (i : Index) :
    (∑ e, z e * columns e i) = read z i := by
  classical
  rcases i with k | ⟨j,t⟩
  · simp [columns, read, Pi.single_apply, -Fintype.sum_sum_type]
  · simp [columns, read, triangle, Pi.single_apply, -Fintype.sum_sum_type, mul_add, mul_sub,
      Finset.sum_sub_distrib,
      Finset.sum_add_distrib]

private lemma nodal (i j : Index) : read (retrieve (Pi.single i 1)) j = if i = j then 1 else 0 := by
  revert i j; decide +kernel

private theorem rows_mul : rows * columns = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  exact (pair_column (rows i) j).trans (nodal i j)

/-- **A tree and the polygon triangle boundaries form an integral edge basis.** In the
flag subdivision of the two-relator presentation, take the initial half edge of each generator
and the first corner spoke of each face. These four edges, together with the boundaries of
all twenty-six oriented triangles, form a basis of the free integral edge module.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.38, printed p. 142, for the integral polygon-boundary
isomorphism. The proof in the flag subdivision is derived here. -/
def edgeBasis : (Index → ℤ) ≃ₗ[ℤ] (Edge → ℤ) :=
  Matrix.toLin'OfInv rows_mul (mul_eq_one_comm.mp rows_mul)

lemma edgeBasis_unit (i : Index) : edgeBasis (Pi.single i 1) = fun e => columns e i := by
  change columns *ᵥ (Pi.single i 1) = _; ext e; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

end AcyclicPresentation.Flags
