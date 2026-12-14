/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.KleinDiagonalFaces
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! # The signed boundary and its diagonal summand -/

public noncomputable section

open CategoryTheory AlgebraicTopology
open scoped BigOperators Simplicial

namespace KleinDiagonal

variable (R : Type) [CommRing R]

@[expose, reducible]
def chains : ChainComplex (ModuleCat R) ℕ := ChainComplex.of
  (fun k ↦ ModuleCat.of R (Cell k →₀ R))
  (SemiSimplicialAlternatingFaceMapComplex.objD (diagram ⋙ ModuleCat.free R))
  (SemiSimplicialAlternatingFaceMapComplex.d_squared (diagram ⋙ ModuleCat.free R))

lemma chains_eq : chains R = SemiSimplicialAlternatingFaceMapComplex.obj
    (diagram ⋙ ModuleCat.free R) := rfl

@[expose]
def gen {k : ℕ} (x : Cell k) : Cell k →₀ R := Finsupp.single x 1

private lemma signed (k : ℕ) (x : Cell (k + 1)) :
    ((chains R).d (k + 1) k) (gen R x) =
      ∑ j : Fin (k + 2), (-1 : ℤ) ^ j.val • gen R (diagram.δ j x) := by
  have h : (chains R).d (k + 1) k =
      SemiSimplicialAlternatingFaceMapComplex.objD (diagram ⋙ ModuleCat.free R) k :=
    SemiSimplicialAlternatingFaceMapComplex.obj_d (diagram ⋙ ModuleCat.free R) k
  refine (ConcreteCategory.congr_hom h (gen R x)).trans ?_
  change (SemiSimplicialAlternatingFaceMapComplex.objD (diagram ⋙ ModuleCat.free R) k).hom _ = _
  unfold SemiSimplicialAlternatingFaceMapComplex.objD
  erw [ModuleCat.hom_sum, LinearMap.sum_apply]; apply Finset.sum_congr rfl; intro j _
  rcases neg_one_pow_eq_or ℤ j.val with h | h <;> rw [h] <;> simp only [one_smul, neg_smul] <;>
    first | exact ModuleCat.free_map_apply (diagram.δ j) x
          | apply congrArg Neg.neg; exact ModuleCat.free_map_apply (diagram.δ j) x

local notation "A" => gen (k := 1) R Edge.a
local notation "B" => gen (k := 1) R Edge.b
local notation "C" => gen (k := 1) R Edge.c
local notation "U" => gen (k := 2) R Triangle.upper
local notation "L" => gen (k := 2) R Triangle.lower

lemma edge_boundary : (chains R).d 1 0 = 0 := by
  apply ModuleCat.free_hom_ext; intro e
  change ((chains R).d 1 0) (gen (k := 1) R e) = 0
  have h := signed R 0 e
  simp only [Nat.reduceAdd, Fin.sum_univ_two] at h
  have h0 : diagram.δ (0 : Fin 2) e = diagram.δ (1 : Fin 2) e := Subsingleton.elim (α := Unit) _ _
  simpa [h0] using h

/-- **The diagonal Klein square has triangle boundaries $a+b-c$ and $a-b+c$.**

Both triangles inherit the edge directions in the square: the two horizontal arrows point
right, but the two vertical arrows point oppositely. The alternating-face boundaries
of the upper and lower triangles are respectively $a+b-c$ and $a-b+c$.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 5, printed p. 131, with the diagram on printed p. 102. -/
lemma triangle_boundary : ((chains R).d 2 1) U = A + B - C ∧ ((chains R).d 2 1) L = A - B + C := by
  have u := signed R 1 Triangle.upper; have l := signed R 1 Triangle.lower
  simp only [Nat.reduceAdd, Fin.sum_univ_three, triangle_face] at u l
  constructor
  · simpa [sides, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using u
  · simpa [sides, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using l

@[expose]
def edgeVector (a b c : R) : Edge →₀ R :=
  Finsupp.single .a a + Finsupp.single .b b + Finsupp.single .c c

@[expose]
def faceVector (u l : R) : Triangle →₀ R := Finsupp.single .upper u + Finsupp.single .lower l

-- Coordinates in the edge basis a, b, a+b−c. Its last coordinate is minus the old diagonal.
@[expose]
def edgeCoordinates : (Edge →₀ R) ≃ₗ[R] R × R × R where
  toFun x := (x .a + x .c, x .b + x .c, -x .c)
  invFun p := edgeVector R (p.1 + p.2.2) (p.2.1 + p.2.2) (-p.2.2)
  left_inv x := by ext e; cases e <;> simp [edgeVector]
  right_inv p := by ext <;> simp [edgeVector]
  map_add' x y := by ext <;> simp <;> ring
  map_smul' r x := by ext <;> simp [mul_add]

-- Coordinates in the triangle basis U, U + L. The first coordinate measures the imbalance.
@[expose]
def faceCoordinates : (Triangle →₀ R) ≃ₗ[R] R × R where
  toFun x := (x .upper - x .lower, x .lower)
  invFun p := faceVector R (p.1 + p.2) p.2
  left_inv x := by ext t; cases t <;> simp [faceVector]
  right_inv p := by ext <;> simp [faceVector]
  map_add' x y := by ext <;> simp; ring
  map_smul' r x := by ext <;> simp [mul_sub]

lemma edge_coordinates (x : Edge →₀ R) :
    edgeCoordinates R x = (x .a + x .c, x .b + x .c, -x .c) := rfl

lemma face_coordinates (x : Triangle →₀ R) :
    faceCoordinates R x = (x .upper - x .lower, x .lower) :=
  rfl

private lemma face_rep (x : Triangle →₀ R) :
    x .upper • (Finsupp.single .upper 1 : Triangle →₀ R) +
      x .lower • Finsupp.single .lower 1 = x := by
  ext t; cases t <;> simp

private lemma coord_calc (u l : R) :
    let a : Edge →₀ R := Finsupp.single .a 1
    let b : Edge →₀ R := Finsupp.single .b 1
    let c : Edge →₀ R := Finsupp.single .c 1
    edgeCoordinates R (u • (a + b - c) + l • (a - b + c)) = (2 * l, 0, u - l) := by
  dsimp only; rw [edge_coordinates]; ext <;> simp <;> ring

/-- **A change of basis separates the diagonal pair from the Klein bottle torsion.**

Use triangle basis $(U,U+L)$ and edge basis $(a,b,a+b-c)$. Over every commutative
coefficient ring the boundary now sends $(p,q)$ to $(2q,0,p)$. The $p$-coordinate is
an identity block; multiplication by two is the only remaining nonzero entry.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 5, printed p. 131, with the diagram on printed p. 102. -/
lemma normal_boundary (x : Triangle →₀ R) :
    edgeCoordinates R (((chains R).d 2 1) x) =
      (2 * (faceCoordinates R x).2, 0, (faceCoordinates R x).1) := by
  have rep : x .upper • U + x .lower • L = x := face_rep R x
  have h := triangle_boundary R
  have eq : ((chains R).d 2 1) x = x .upper • (A + B - C) + x .lower • (A - B + C) := by
    conv_lhs => rw [← rep]
    change ((chains R).d 2 1).hom _ = _; rw [map_add, map_smul, map_smul]
    change _ • ((chains R).d 2 1) U + _ • ((chains R).d 2 1) L = _; rw [h.1, h.2]
  rw [eq]; exact coord_calc R _ _

lemma no_three_boundary : (chains R).d 3 2 = 0 := by
  apply ModuleCat.free_hom_ext; intro z; exact isEmptyElim (α := Cell (0 + 3)) z

end KleinDiagonal
