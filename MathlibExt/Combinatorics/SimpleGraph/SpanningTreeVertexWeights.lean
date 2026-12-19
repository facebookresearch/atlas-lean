/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.KirchhoffEffectiveResistance
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# Rank-one perturbations and vertex-weight specialization of spanning-tree sums

The weighted matrix-tree theorem evaluates a principal minor of the dart Laplacian.
Here we evaluate its full determinant after an arbitrary rank-one perturbation, and package
vertex-product edge weights together with their degree-counting specialization.
-/

open Matrix Finset
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted (IsSpanningTree numSpanningTrees)
open MathlibExt.GraphTheory.KirchhoffEffectiveResistanceWanted (weighted_matrix_tree)

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma det_replace (r : V) (a : V → ℝ) :
    ((1 : Matrix V V ℝ).updateCol r a).det = a r := by rw [← cramer_apply, cramer_one]; rfl

-- Single out the root by summing all rows and columns there; the two-sided zero
-- sum hypothesis then clears the root row and column. The rank-one update can
-- be inserted by replacing the root column of the two change-of-basis matrices.
private lemma det_update_zero_sum (L : Matrix V V ℝ) (r : V) (a b : V → ℝ)
    (col : (1 : V → ℝ) ᵥ* L = 0) (row : L *ᵥ (1 : V → ℝ) = 0) :
    (L + vecMulVec a b).det = (∑ i, a i) * (∑ i, b i) *
      (L.submatrix (Subtype.val : {i : V // i ≠ r} → V)
        (Subtype.val : {i : V // i ≠ r} → V)).det := by
  classical
  let e : V → ℝ := Pi.single r 1
  let U (x : V → ℝ) := (1 : Matrix V V ℝ).updateCol r x
  let T := (U 1)ᵀ
  let D := T * L * Tᵀ
  have Tform : T = (1 : Matrix V V ℝ).updateRow r 1 := by
    ext i j; by_cases hi : i = r <;>
      simp [T, U, transpose_apply, updateRow_apply, hi, Matrix.one_apply, eq_comm]
  have trans : Tᵀ = U 1 := transpose_transpose _
  have detT : T.det = 1 := by rw [show T.det = (U 1).det from det_transpose _, det_replace]; rfl
  have dentry (i j : V) : D i j = if i = r ∨ j = r then 0 else L i j := by
    have mat : D = ((L.updateRow r 0).updateCol r 0) := by
      change T * L * Tᵀ = _; rw [trans, Tform, updateRow_mul, one_mul, col]
      dsimp only [U]; rw [mul_updateCol, Matrix.mul_one, updateRow_mulVec, row]; simp
    rw [mat]; by_cases hi : i = r <;> by_cases hj : j = r <;> simp [updateRow_apply, hi, hj]
  have Uform (x : V → ℝ) : U x = 1 + vecMulVec (x-e) e := by
    ext i j; by_cases hj : j = r <;> by_cases hi : i = r <;>
      simp [U, e, Matrix.one_apply, vecMulVec, Pi.single_apply, hj, hi]
  have preserve (x : V → ℝ) : U x * D = D := by
    have z : e ᵥ* D = 0 := by ext j; simp [e, Matrix.row, dentry]
    rw [Uform, Matrix.add_mul, one_mul, vecMulVec_mul, z, vecMulVec_zero, add_zero]
  have preserve' (x : V → ℝ) : D * (U x)ᵀ = D := by
    have z : D *ᵥ e = 0 := by ext i; simp [e, Matrix.col, dentry]
    rw [Uform, transpose_add, transpose_one, transpose_vecMulVec, Matrix.mul_add, Matrix.mul_one,
      mul_vecMulVec, z, zero_vecMulVec, add_zero]
  have hit (x : V → ℝ) : U x *ᵥ e = x := by ext i; simp [U, e, Matrix.col]
  have factor (x y : V → ℝ) : U x * (D + vecMulVec e e) * (U y)ᵀ = D + vecMulVec x y := by
    rw [Matrix.mul_add, preserve, mul_vecMulVec, hit, Matrix.add_mul, preserve', vecMulVec_mul,
      vecMul_transpose, hit]
  have sums (x : V → ℝ) : (T *ᵥ x) r = ∑ i, x i := by
    rw [Tform, updateRow_mulVec]; simp [dotProduct]
  have transform : T * (L + vecMulVec a b) * Tᵀ = D + vecMulVec (T *ᵥ a) (T *ᵥ b) := by
    rw [Matrix.mul_add, mul_vecMulVec, Matrix.add_mul, vecMulVec_mul, vecMul_transpose]
  have det := congrArg Matrix.det (transform.trans (factor _ _).symm)
  simp only [det_mul, det_transpose, detT, one_mul, mul_one] at det
  rw [show (U (T *ᵥ a)).det = _ from det_replace r _,
    show (U (T *ᵥ b)).det = _ from det_replace r _, sums, sums] at det
  let S := univ.erase r
  have piece : D + vecMulVec e e = Matrix.of (S.piecewise D.row (1 : Matrix V V ℝ).row) := by
    ext i j; by_cases hi : i = r <;> by_cases hj : j = r <;>
      simp [S, Finset.piecewise, e, Matrix.row, Matrix.one_apply, Pi.single_apply,
        vecMulVec, dentry, hi, hj]; tauto
  rw [piece, det_piecewise_one_eq_submatrix_det] at det
  let g : S ≃ {i : V // i ≠ r} := Equiv.subtypeEquivRight (fun _ => by simp [S])
  have eq : D.submatrix (Subtype.val : S → V) Subtype.val =
      (L.submatrix (Subtype.val : {i : V // i ≠ r} → V) Subtype.val).submatrix g g := by
    ext i j; have hi := (mem_erase.mp i.prop).1; have hj := (mem_erase.mp j.prop).1
    change D i.val j.val = L i.val j.val; simp [dentry, hi, hj]
  rw [eq, det_submatrix_equiv_self] at det; linarith only [det]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Klee–Stamps weighted Laplacian rank-one formula.** On any nonempty finite simple graph,
add the outer product of two real vectors to the network Laplacian. The determinant equals
the product of their coordinate sums times the sum of tree weights. Each tree weight is the
product of its edge conductances. Conductances and vector entries may be signed or zero.

Source: Christian Go, Khwa Zhong Xuan, Xinyu Luo and Matthew T. Stamps, *Spanning tree enumeration
via triangular rank-one perturbations of graph Laplacians*, [Lemma 4.4, p. 16](https://arxiv.org/pdf/2103.13596#page=16),
crediting Klee and Stamps. -/
public theorem det_weightedLaplacian_add_vecMulVec [Nonempty V] (c : Sym2 V → ℝ) (a b : V → ℝ) :
    (EndpointMapMultigraph.laplacian (fun d : G.Dart => d.fst) (fun d => d.snd)
      (fun d => c d.edge / 2) + vecMulVec a b).det = (∑ i, a i) * (∑ i, b i) *
        ∑ᶠ T : {T : G.Subgraph // IsSpanningTree T}, ∏ᶠ e ∈ T.val.edgeSet, c e := by
  classical
  let L := EndpointMapMultigraph.laplacian (fun d : G.Dart => d.fst) (fun d => d.snd)
    (fun d => c d.edge / 2)
  have row : L *ᵥ (1 : V → ℝ) = 0 := EndpointMapMultigraph.laplacian_mulVec_one ..
  have col : (1 : V → ℝ) ᵥ* L = 0 := by
    rw [← mulVec_transpose, show Lᵀ = L from EndpointMapMultigraph.laplacian_transpose ..]
    exact row
  let r := Classical.arbitrary V
  rw [weighted_matrix_tree G c r]; exact det_update_zero_sum L r a b col row


section Enumerator

variable {R : Type*} [CommSemiring R]

/-- **Vertex-weight spanning-tree enumerator.** On a finite simple graph, multiply the two
endpoint labels on each tree edge, then sum the resulting tree monomials. The labels can lie
in any commutative semiring. Vertices appear with exponent equal to their degree in the tree.

Source: R. Ehrenborg and S. van Willigenburg, *Enumerative properties of Ferrers graphs*,
[§2, p. 2](https://arxiv.org/pdf/0706.2918#page=2), for vertex variables on Ferrers graphs.
The definition here also applies to other finite simple graphs and coefficient semirings. -/
@[expose] public noncomputable def vertexTreeEnumerator [Finite V] (z : V → R) : R :=
  let _ := Fintype.ofFinite {T : G.Subgraph // IsSpanningTree T}
  ∑ T : {T : G.Subgraph // IsSpanningTree T}, ∏ᶠ e ∈ T.val.edgeSet, (e.map z).mul

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- **Changing coefficients in a vertex-weight tree enumerator.** Applying a homomorphism
of commutative semirings to the enumerator of a finite simple graph is the same as first
applying it to every vertex label.

Source: R. Ehrenborg and S. van Willigenburg, *Enumerative properties of Ferrers graphs*,
[§2, p. 2](https://arxiv.org/pdf/0706.2918#page=2), for monomial tree weights. Coefficient
change for general graphs follows from the finite sum and product definition. -/
public theorem vertexTreeEnumerator_map [Finite V] {K : Type*} [CommSemiring K] (f : R →+* K)
    (z : V → R) :
    f (G.vertexTreeEnumerator z) = G.vertexTreeEnumerator (f ∘ z) := by
  classical
  let _ := Fintype.ofFinite {T : G.Subgraph // IsSpanningTree T}
  simp only [vertexTreeEnumerator, map_sum]
  refine sum_congr rfl fun T _ => ?_
  simp only [finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite T.val.edgeSet), map_prod]
  apply prod_congr rfl; intro e _; induction e using Sym2.ind with
  | _ u v => exact map_mul f ..

omit [DecidableEq V] in
/-- **Unit vertex weights count spanning trees.** In a finite simple graph, giving every
vertex weight one returns the number of spanning trees in the chosen commutative semiring.

Source: R. Ehrenborg and S. van Willigenburg, *Enumerative properties of Ferrers graphs*,
[§2, pp. 2–3](https://arxiv.org/pdf/0706.2918#page=3), for the unit specialization of their
Ferrers enumerator. The counting interpretation holds for every finite simple graph. -/
public theorem vertexTreeEnumerator_one :
    G.vertexTreeEnumerator (fun _ => (1 : R)) = (numSpanningTrees G : R) := by
  classical
  let _ := Fintype.ofFinite {T : G.Subgraph // IsSpanningTree T}
  have w1 (e : Sym2 V) : (e.map (fun _ => (1 : R))).mul = 1 := by
    induction e using Sym2.ind with | _ u v => simp
  simp [vertexTreeEnumerator, w1, numSpanningTrees,
    Nat.card_eq_fintype_card]

end Enumerator

omit [DecidableRel G.Adj] in
open Classical in
/-- **A tree degree as a coefficient of the vertex enumerator.** In a finite simple graph,
put the polynomial variable at one vertex and put one at every other vertex. The coefficient
of degree $k$ counts precisely the spanning trees in which the marked vertex has degree $k$.

Source: R. Ehrenborg and S. van Willigenburg, *Enumerative properties of Ferrers graphs*,
[§2, p. 2](https://arxiv.org/pdf/0706.2918#page=2), for vertex weighting on Ferrers graphs.
This coefficient interpretation, for arbitrary finite simple graphs, is not stated there and is
proved here. -/
public theorem vertexTreeEnumerator_coeff_degree (v : V) (k : ℕ) :
    (G.vertexTreeEnumerator (fun u => if u = v then (Polynomial.X : Polynomial ℕ) else 1)).coeff k =
      Nat.card {T : {T : G.Subgraph // IsSpanningTree T} // T.val.spanningCoe.degree v = k} := by
  classical
  let S := {T : G.Subgraph // IsSpanningTree T}
  let _ := Fintype.ofFinite S
  let z (u : V) := if u = v then (Polynomial.X : Polynomial ℕ) else 1
  have term (T : S) : (∏ᶠ e ∈ T.val.edgeSet, (e.map z).mul) =
      Polynomial.X ^ T.val.spanningCoe.degree v := by
    rw [finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite T.val.edgeSet)]
    let es := (Set.toFinite T.val.edgeSet).toFinset
    have edge (e : Sym2 V) (he : e ∈ es) : (e.map z).mul = if v ∈ e then Polynomial.X else 1 := by
      induction e using Sym2.ind with
      | _ i j =>
        have ne : i ≠ j :=
          (show G.Adj i j from T.val.edgeSet_subset ((Set.Finite.mem_toFinset _).mp he)).ne
        by_cases a : i = v <;> by_cases b : j = v <;> simp_all [z, Sym2.mem_iff, eq_comm]
    change es.prod _ = _; rw [prod_congr rfl edge, prod_ite]; simp only [prod_const]
    have eq : es.filter (fun e => v ∈ e) = T.val.spanningCoe.incidenceFinset v := by
      ext e; simp [es, mem_incidenceFinset, incidenceSet, Subgraph.edgeSet_spanningCoe]
    rw [eq, card_incidenceFinset_eq_degree, one_pow, mul_one]
  change (∑ T : S, ∏ᶠ e ∈ T.val.edgeSet, (e.map z).mul).coeff k = _
  simp only [term, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  rw [sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [eq_comm (a := k), Nat.cast_id]
  apply congrArg Finset.card; ext; simp

end SimpleGraph
