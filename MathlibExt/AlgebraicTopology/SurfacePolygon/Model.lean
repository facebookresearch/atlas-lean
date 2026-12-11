/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.AlternatingFaceMapComplex
import Mathlib.Tactic.FinCases

/-!
# The semisimplicial set of the orientable surface polygon

A simplex labels its vertices, pairs and triples of increasing vertices by compatible cells.
Restriction is just precomposition with an order embedding. This construction retains distinct
edges and triangles even if some of their vertices coincide in the quotient polygon.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.2,
  Example 3.7, pp. 207–208. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

namespace AlgebraicTopology.SurfacePolygon

inductive Edge (g : ℕ)
  | a (j : Fin g)
  | b (j : Fin g)
  | ray (j : Fin g) (k : Fin 4)
  deriving DecidableEq

variable {g : ℕ}

abbrev Triangle (g : ℕ) := Fin g × Fin 4

-- Each tuple lists the faces opposite vertices zero, one, two, in that order.
@[expose] def faces : Triangle g → Fin 3 → Edge g
  | (j, k) => (![![.a j, .ray j 1, .ray j 0], ![.b j, .ray j 2, .ray j 1],
    ![.a j, .ray j 2, .ray j 3], ![.b j, .ray j 3, .ray (finRotate g j) 0]] :
      Fin 4 → Fin 3 → Edge g) k

@[expose] def initial : Edge g → Bool
  | .ray .. => false
  | _ => true

-- Compatible labels on the vertices, edges and triangles of a simplex.
@[ext] structure Simplex (g n : ℕ) where
  dim : n ≤ 2
  vertex : Fin (n + 1) → Bool
  edge (i j : Fin (n + 1)) (h : i < j) : Edge g
  triangle (i j k : Fin (n + 1)) (h : i < j) (h' : j < k) : Triangle g
  source (i j) (h : i < j) : initial (edge i j h) = vertex i
  target (i j) (h : i < j) : vertex j = true
  front (i j k) (h : i < j) (h' : j < k) : faces (triangle i j k h h') 2 = edge i j h
  back (i j k) (h : i < j) (h' : j < k) : faces (triangle i j k h h') 0 = edge j k h'
  long (i j k) (h : i < j) (h' : j < k) : faces (triangle i j k h h') 1 = edge i k (h.trans h')

@[expose] def pull {p q : ℕ} (f : Fin (p + 1) ↪o Fin (q + 1)) (s : Simplex g q) : Simplex g p where
  dim := (show p ≤ q by simpa using Fintype.card_le_of_injective _ f.injective).trans s.dim
  vertex i := s.vertex (f i)
  edge i j h := s.edge (f i) (f j) (f.strictMono h)
  triangle i j k h h' := s.triangle (f i) (f j) (f k) (f.strictMono h) (f.strictMono h')
  source _ _ _ := s.source ..
  target i j h := s.target (f i) (f j) (f.strictMono h)
  front _ _ _ _ _ := s.front ..
  back _ _ _ _ _ := s.back ..
  long _ _ _ _ _ := s.long ..

/-- **The ordered polygon for an orientable surface.** For $g\geq1$, cone the sides of the
polygon whose boundary reads $a_1 b_1 a_1^{-1}b_1^{-1}\cdots a_g b_g a_g^{-1}b_g^{-1}$ and
identify equally labelled sides in their indicated directions. The resulting semisimplicial
set has two vertices, $2g$ outer loops, $4g$ radial edges, $4g$ triangles and no higher cells.
At $g=0$ the same incidence data specify only the two vertices, not a sphere.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Example 2.36, p. 141 and §3.2, Example 3.7, pp. 207–208, for positive
genus. -/
@[expose] def model (g : ℕ) : SemiSimplicialObject (Type 0) where
  obj n := Simplex g n.unop.len
  map f := ↾(pull (SemiSimplexCategory.homEquiv f.unop))
  map_id _ := rfl
  map_comp f g := by
    apply ConcreteCategory.ext_apply
    intro x
    change pull (SemiSimplexCategory.homEquiv (g.unop ≫ f.unop)) x = _
    rw [SemiSimplexCategory.homEquiv_comp]
    rfl

private def mkVertex (v : Bool) : Simplex g 0 where
  dim := by decide
  vertex _ := v
  edge i j h := False.elim (by omega)
  triangle i j k h h' := False.elim (by omega)
  source _ _ _ := by omega
  target _ _ _ := by omega
  front _ _ _ _ _ := by omega
  back _ _ _ _ _ := by omega
  long _ _ _ _ _ := by omega

private def mkEdge (e : Edge g) : Simplex g 1 where
  dim := by decide
  vertex i := if i = 0 then initial e else true
  edge _ _ _ := e
  triangle i j k h h' := False.elim (by omega)
  source i j h := by fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  target i j h := by have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le i).trans_lt h); simp [hj]
  front _ _ _ _ _ := by omega
  back _ _ _ _ _ := by omega
  long _ _ _ _ _ := by omega

private def triEdge (t : Triangle g) (i j : Fin 3) : Edge g :=
  if i = 0 then (if j = 1 then faces t 2 else faces t 1) else faces t 0

private def mkTri (t : Triangle g) : Simplex g 2 where
  dim := by decide
  vertex i := decide (i ≠ 0)
  edge i j _ := triEdge t i j
  triangle _ _ _ _ _ := t
  source i j h := by
    rcases t with ⟨b, k⟩
    fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl
  target i j h := by simp [ne_of_gt ((Fin.zero_le i).trans_lt h)]
  front i j k h h' := by fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | contradiction
  back i j k h h' := by fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | contradiction
  long i j k h h' := by fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | contradiction

-- The two vertices of the coned polygon are its center and the common rim vertex.
def vertices : (model g) _⦋0⦌ₛ ≃ Bool where
  toFun (s : Simplex g 0) := s.vertex 0
  invFun := mkVertex (g := g)
  left_inv s := by
    apply Simplex.ext
    · funext i
      fin_cases i; rfl
    · funext i j h; exact False.elim (by omega)
    · funext i j k h h'; exact False.elim (by omega)
  right_inv _ := rfl

-- Ordered edges of the semisimplicial polygon identify with its radial and handle edges.
def edges : (model g) _⦋1⦌ₛ ≃ Edge g where
  toFun (s : Simplex g 1) := s.edge 0 1 (by decide)
  invFun := mkEdge
  left_inv s := by
    apply Simplex.ext
    · funext i
      fin_cases i
      · exact s.source 0 1 (by decide)
      · exact (s.target 0 1 (by decide)).symm
    · funext i j h
      fin_cases i <;> fin_cases j <;> first | rfl | contradiction
    · funext i j k h h'; exact False.elim (by omega)
  right_inv _ := rfl

-- Ordered triangles of the semisimplicial polygon identify with the four sides per handle.
def triangles : (model g) _⦋2⦌ₛ ≃ Triangle g where
  toFun (s : Simplex g 2) := s.triangle 0 1 2 (by decide) (by decide)
  invFun := mkTri
  left_inv s := by
    change mkTri ((s : Simplex g 2).triangle 0 1 2 (by decide) (by decide)) = s
    let t := (s : Simplex g 2).triangle 0 1 2 (by decide) (by decide)
    have hf := (s : Simplex g 2).front 0 1 2 (by decide) (by decide)
    have hb := (s : Simplex g 2).back 0 1 2 (by decide) (by decide)
    have hl := (s : Simplex g 2).long 0 1 2 (by decide) (by decide)
    apply Simplex.ext
    · funext i
      fin_cases i
      · have ht : initial (faces t 2) = false := by rcases t with ⟨b, k⟩; fin_cases k <;> rfl
        exact ht.symm.trans ((congrArg initial hf).trans (s.source 0 1 (by decide)))
      · exact (s.target 0 1 (by decide)).symm
      · exact (s.target 1 2 (by decide)).symm
    · funext i j h
      fin_cases i <;> fin_cases j <;> first | exact hf | exact hb | exact hl | contradiction
    · funext i j k h h'
      fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | contradiction
  right_inv _ := rfl

instance isEmptyHigher (g n : ℕ) : IsEmpty ((model g) _⦋n + 3⦌ₛ) :=
  ⟨fun s => by have h : n + 3 ≤ 2 := (s : Simplex g (n + 3)).dim; omega⟩

lemma triangle_face (t : Triangle g) (i : Fin 3) :
    edges ((model g).δ i (triangles.symm t)) = faces t i := by fin_cases i <;> rfl

lemma edge_faces (e : Edge g) : vertices ((model g).δ 0 (edges.symm e)) = true ∧
    vertices ((model g).δ 1 (edges.symm e)) = initial e := ⟨rfl, rfl⟩

end AlgebraicTopology.SurfacePolygon
