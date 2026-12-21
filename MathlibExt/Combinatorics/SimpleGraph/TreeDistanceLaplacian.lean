/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import MathlibExt.Combinatorics.SimpleGraph.MatrixTree
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Star.Real

/-!
# Recognizing a tree from its Laplacian and distance matrix

Along each edge a tree distance column changes by one. Except at its target there is exactly
one neighbor in the direction of decrease. Conversely, testing the Laplacian identity against
component indicators detects both connectivity and the required edge count. We use the same
identity to compute the inverse and determinant without deleting leaves recursively.
-/

namespace SimpleGraph

open Matrix Finset

variable {V : Type*} (G : SimpleGraph V)

/-- **Matrix of ordinary graph distances.** The entry at $u, v$ is the natural graph
distance cast to a coefficient type admitting natural-number casts. Unreachable pairs use
Mathlib's zero convention; in a connected graph this is the usual shortest-path distance matrix.

Source: H. Zhou, Q. Ding and R. Jia, *On distance matrices of graphs*,
[§1, p. 2](https://arxiv.org/pdf/1701.04162#page=2), for connected graphs. -/
@[expose] public noncomputable def graphDistanceMatrix (R : Type*) [NatCast R] : Matrix V V R :=
  Matrix.of fun i j => (G.dist i j : R)

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private noncomputable abbrev D := G.graphDistanceMatrix ℝ
private abbrev L := G.lapMatrix ℝ
private abbrev tau (x : V) := (2 : ℝ) - G.degree x
private abbrev m := (G.edgeFinset.card : ℝ)
private noncomputable abbrev distCol (r i : V) := (G.dist r i : ℝ)

-- Along an edge vw a geodesic from r either ends in that edge, or extends across it.
omit [Fintype V] [DecidableRel G.Adj] in
private lemma difference (tree : G.IsTree) {r v : V} (p : G.Walk r v) (hp : p.IsPath)
    (len : p.length = G.dist r v) {w : V} (adj : G.Adj v w) :
    distCol G r v - distCol G r w = if w = p.penultimate then 1 else -1 := by
  obtain ⟨q, hq, qlen⟩ := tree.connected.exists_path_of_dist r w
  by_cases mem : w ∈ p.support
  · have same := tree.isAcyclic.path_concat hq hp adj.symm mem
    have last : p.penultimate = w := same ▸ Walk.penultimate_concat q adj.symm
    have lengths := congrArg Walk.length same
    rw [Walk.length_concat, len, qlen] at lengths
    simp only [last, ↓reduceIte, distCol, lengths, Nat.cast_add_one]; ring
  · have same := (tree.existsUnique_path r w).unique hq (hp.concat mem adj)
    have lengths := congrArg Walk.length same
    rw [Walk.length_concat, len, qlen] at lengths
    have ne : w ≠ p.penultimate := fun h => mem (h ▸ p.getVert_mem_support _)
    simp only [ne, ↓reduceIte, distCol, lengths, Nat.cast_add_one]; ring

private lemma drift (tree : G.IsTree) (r v : V) :
    ((L G) *ᵥ distCol G r) v = tau G v - (if v = r then 2 else 0) := by
  rw [lapMatrix_mulVec_apply']; obtain ⟨p, hp, len⟩ := tree.connected.exists_path_of_dist r v
  have step (w) (hw : w ∈ G.neighborFinset v) :=
    difference G tree p hp len ((G.mem_neighborFinset _ _).mp hw)
  have eq := sum_congr (s₁ := G.neighborFinset v) rfl (fun w hw => step w hw)
  rw [eq]; by_cases root : v = r
  · subst v; have nil : p = .nil := (tree.existsUnique_path r r).unique hp .nil
    rw [nil]
    have ne (w) (hw : w ∈ G.neighborFinset r) : w ≠ r := ((G.mem_neighborFinset ..).mp hw).ne.symm
    simp [tau, Walk.penultimate, sum_ite_of_false (fun w hw => ne w hw)]
  · have inside : p.penultimate ∈ G.neighborFinset v :=
      (G.mem_neighborFinset ..).mpr (p.adj_penultimate (Walk.not_nil_of_ne (Ne.symm root))).symm
    have w (i : V) : (if i = p.penultimate then (1 : ℝ) else -1) =
        (if i = p.penultimate then 2 else 0) - 1 := by split_ifs <;> norm_num
    simp only [w, sum_sub_distrib, sum_ite_eq', inside, ↓reduceIte, sum_const, nsmul_eq_mul,
      card_neighborFinset_eq_degree, mul_one, tau, root, sub_zero]

/-- **Tree distance–Laplacian identity.** For a finite unweighted tree on at least one
vertex, let $L$ be its Laplacian, $D$ its distance matrix, and $d$ its degree vector.
Then $LD+2I=(2\mathbf1-d)\mathbf1^{\mathsf T}$, including the singleton tree.

Source: M. Goubko and A. Veremyev, *Bilinear matrix equation characterizes Laplacian and
distance matrices of weighted trees*, [§1, equation (1), p. 2](https://arxiv.org/pdf/2008.06068#page=2),
attributing the forward identity to Bapat, Kirkland and Neumann, Lemma 4.1. Here all edge
weights are one. -/
public theorem IsTree.lapMatrix_mul_graphDistance (tree : G.IsTree) :
    G.lapMatrix ℝ * G.graphDistanceMatrix ℝ + (2 : ℝ) • (1 : Matrix V V ℝ) =
      vecMulVec (fun v => (2 : ℝ) - G.degree v) 1 := by
  ext v r
  have col : (fun i => D G i r) = distCol G r :=
    funext (fun i => congrArg Nat.cast (G.dist_comm ..))
  have e := congrFun (Matrix.col_mul_eq_mulVec_col (M := L G) (N := D G) (i := r)) v
  change (L G * D G) v r = (L G *ᵥ fun i => D G i r) v at e
  rw [col, drift G tree] at e
  change (L G * D G) v r + 2 * (1 : Matrix V V ℝ) v r = tau G v * 1
  rw [e]; by_cases h : v = r <;> simp [Matrix.one_apply, h, tau]; ring

private lemma col_drift {X : Matrix V V ℝ}
    (eq : L G * X + (2 : ℝ) • (1 : Matrix V V ℝ) = vecMulVec (tau G) 1) (r : V) :
    L G *ᵥ (fun v => X v r) = fun v => tau G v - (if v = r then 2 else 0) := by
  funext v; have e := congrFun (congrFun eq v) r
  change (L G * X) v r + 2 * (1 : Matrix V V ℝ) v r = tau G v * 1 at e
  change (L G *ᵥ X.col r) v = _
  rw [← Matrix.col_mul_eq_mulVec_col]
  by_cases h : v = r <;> simp [Matrix.one_apply, h] at e ⊢ <;> linarith

-- Any harmonic test vector must be constant: its Laplacian pairing with each
-- column is zero, so twice its evaluation is independent of the column index.
private lemma test_kernel {X : Matrix V V ℝ}
    (eq : L G * X + (2 : ℝ) • (1 : Matrix V V ℝ) = vecMulVec (tau G) 1)
    (a : V → ℝ) (ha : L G *ᵥ a = 0) (r : V) : a ⬝ᵥ tau G = 2 * a r := by
  have e := dotProduct_transpose_mulVec (L G) a (fun i => X i r)
  rw [show (L G)ᵀ = L G from G.isSymm_lapMatrix (R := ℝ), col_drift G eq, ha, dotProduct_zero] at e
  simp only [dotProduct, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ,
    ↓reduceIte] at e ⊢; linarith

private lemma tree_of_identity [Nonempty V] {X : Matrix V V ℝ}
    (eq : L G * X + (2 : ℝ) • (1 : Matrix V V ℝ) = vecMulVec (tau G) 1) : G.IsTree := by
  classical
  have conn : G.Connected := by
    refine ⟨fun u v => ?_⟩
    let a (w) : ℝ := if G.Reachable u w then 1 else 0
    have harmonic : L G *ᵥ a = 0 := G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mpr
      (fun x y xy => by simp [a, show G.Reachable u x ↔ G.Reachable u y from
        ⟨fun p => p.trans xy, fun p => p.trans xy.symm⟩])
    have test := (test_kernel G eq a harmonic u).symm.trans (test_kernel G eq a harmonic v)
    by_contra no; simp [a, no] at test
  have total := test_kernel G eq 1 (G.lapMatrix_mulVec_one_eq_zero ℝ) (Classical.arbitrary V)
  have hand : ∑ i, (G.degree i : ℝ) = 2 * m G := by
    classical exact_mod_cast G.sum_degrees_eq_twice_card_edges
  simp only [one_dotProduct, tau, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hand,
    Pi.one_apply, mul_one] at total
  apply isTree_iff_connected_and_card.mpr; refine ⟨conn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
  exact_mod_cast (show m G + 1 = (Fintype.card V : ℝ) by linarith)

/-- **All solutions of the unweighted distance–Laplacian equation.** On a nonempty finite
simple graph, a real matrix solves $LX+2I=(2\mathbf1-d)\mathbf1^{\mathsf T}$ exactly when
the graph is a tree and each column of $X$ is its distance column plus an arbitrary constant.
With zero diagonal, the solution is therefore the distance matrix, without needing symmetry.

Source: M. Goubko and A. Veremyev, *Bilinear matrix equation characterizes Laplacian and
distance matrices of weighted trees*, [Theorem 2.1 and Corollary 2.2, pp. 2–3](https://arxiv.org/pdf/2008.06068#page=3),
for the converse and zero-diagonal uniqueness. For the difference $\Delta$ from the distance
matrix, their proof gives $\Delta=J\Delta/n$, where $J$ is all ones. The classification by
column constants for arbitrary diagonal follows here. All edge weights are one. -/
public theorem lapMatrix_distance_solutions [Nonempty V] (X : Matrix V V ℝ) :
    G.lapMatrix ℝ * X + (2 : ℝ) • (1 : Matrix V V ℝ) = vecMulVec (fun v => (2 : ℝ) - G.degree v) 1 ↔
    G.IsTree ∧ ∀ i j, X i j = G.graphDistanceMatrix ℝ i j + X j j := by
  constructor
  · intro eq; have tree := tree_of_identity G eq; refine ⟨tree, fun i j => ?_⟩
    have z : L G *ᵥ ((fun i => X i j) - fun i => D G i j) = 0 := by
      rw [mulVec_sub, col_drift G eq, col_drift G (tree.lapMatrix_mul_graphDistance G), sub_self]
    have same := (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp z) i j (tree.connected i j)
    simp only [Pi.sub_apply, D, graphDistanceMatrix, of_apply, dist_self, Nat.cast_zero] at same ⊢
    linarith
  · rintro ⟨tree, h⟩; have col : X = D G + vecMulVec (1 : V → ℝ) (fun j => X j j) := by
      ext i j; simpa [vecMulVec] using h i j
    rw [col, Matrix.mul_add, mul_vecMulVec, G.lapMatrix_mulVec_one_eq_zero ℝ,
      zero_vecMulVec, add_zero]
    exact tree.lapMatrix_mul_graphDistance G


omit [DecidableEq V] in
private lemma tree_card (tree : G.IsTree) : m G + 1 = (Fintype.card V : ℝ) := by
  exact_mod_cast tree.card_edgeFinset

omit [DecidableEq V] in
private lemma sum_tau (tree : G.IsTree) : ∑ i, tau G i = 2 := by
  have hand : ∑ i, (G.degree i : ℝ) = 2 * m G := by
    classical exact_mod_cast G.sum_degrees_eq_twice_card_edges
  simp only [tau, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hand]
  linarith [tree_card G tree]

-- For a distance column f, every edge has squared drop one, so fᵀLf = |E|.
-- Pairing the column equation with f then gives the normalization Dτ = |E|1.
omit [DecidableEq V] in
private lemma norm_tau (tree : G.IsTree) (r : V) : distCol G r ⬝ᵥ tau G = m G := by
  classical
  let f := distCol G r
  have sq (i j) (h : G.Adj i j) : (f i - f j)^2 = 1 := by
    obtain ⟨p, hp, len⟩ := tree.connected.exists_path_of_dist r i
    change (distCol G r i - distCol G r j)^2 = 1
    rw [difference G tree p hp len h]; split_ifs <;> norm_num
  have energy := G.lapMatrix_toLinearMap₂' ℝ f
  have each (i j : V) : (if G.Adj i j then (f i - f j)^2 else 0) =
      if G.Adj i j then (1 : ℝ) else 0 := by by_cases h : G.Adj i j <;> simp [h, sq]
  simp_rw [each, ← G.degree_eq_sum_if_adj] at energy
  have hand : ∑ i, (G.degree i : ℝ) = 2 * m G := by
    classical exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hand, Matrix.toLinearMap₂'_apply'] at energy
  have drift' : L G *ᵥ f = fun i => tau G i - (if i = r then 2 else 0) := funext (drift G tree r)
  rw [drift'] at energy
  simp only [dotProduct, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ,
    ↓reduceIte, f, distCol, dist_self, Nat.cast_zero, zero_mul, sub_zero] at energy ⊢
  linarith

/-- **Inverse of the distance matrix of a tree.** For a finite unweighted tree with at
least two vertices and $m$ edges, put $\tau_v=2-d(v)$. Its real distance matrix is
invertible and its inverse is $-L/2+\tau\tau^{\mathsf T}/(2m)$.

Sources:
- R. L. Graham and L. Lovász, *Distance Matrix Polynomials of Trees* (1978),
  [Lemma 1, p. 66](https://mathweb.ucsd.edu/~ronspubs/78_12_matrix_polynomials.pdf#page=7),
  for the entries of the inverse in the unweighted case.
- M. Goubko and A. Veremyev, *Bilinear matrix equation characterizes Laplacian and distance
  matrices of weighted trees*, [§1, equation (2), p. 2](https://arxiv.org/pdf/2008.06068#page=2),
  for the matrix form with reciprocal weights, specialized here to unit weights. -/
public theorem IsTree.graphDistanceMatrix_inverse [Nontrivial V] (tree : G.IsTree) :
    IsUnit (G.graphDistanceMatrix ℝ).det ∧ (G.graphDistanceMatrix ℝ)⁻¹ =
      (-(1 / 2) : ℝ) • G.lapMatrix ℝ + (2 * G.edgeFinset.card : ℝ)⁻¹ •
        vecMulVec (fun v => (2 : ℝ) - G.degree v) (fun v => (2 : ℝ) - G.degree v) := by
  have pos : m G ≠ 0 := by
    have order : (1 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.one_lt_card
    linarith [tree_card G tree]
  let B := (-(1 / 2) : ℝ) • L G + (2 * m G)⁻¹ • vecMulVec (tau G) (tau G)
  have mult : B * D G = 1 := by
    dsimp only [B]; rw [Matrix.add_mul, smul_mul_assoc, smul_mul_assoc, vecMulVec_mul]
    ext i j
    have a := congrFun (congrFun (tree.lapMatrix_mul_graphDistance G) i) j
    change (L G * D G) i j + 2 * (1 : Matrix V V ℝ) i j = tau G i * 1 at a
    have entry : (tau G ᵥ* D G) j = m G := by
      change _ ⬝ᵥ _ = _; rw [dotProduct_comm]
      have same : (fun i => D G i j) = distCol G j :=
        funext (fun i => congrArg Nat.cast (G.dist_comm ..))
      rw [same]; exact norm_tau G tree j
    change -(1 / 2) * ((L G * D G) i j) + (2 * m G)⁻¹ * (tau G i * _) = _
    rw [entry]; field_simp; nlinarith [congrArg (fun x : ℝ => x * m G) a]
  exact ⟨isUnit_det_of_left_inverse mult, inv_eq_left_inv mult⟩

open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted in
private lemma grounded_det (tree : G.IsTree) (r : V) :
    ((L G).submatrix (Subtype.val : {i : V // i ≠ r} → V) Subtype.val).det = 1 := by
  classical
  have uniq (T : {T : SimpleGraph V // T ≤ G ∧ T.IsTree}) : T.val = G :=
    (isTree_iff_minimal_connected.mp tree).eq_of_le T.prop.2.connected T.prop.1
  have num : numSpanningTrees G = 1 := by
    rw [numSpanningTrees_eq_card_trees]; apply Nat.card_eq_one_iff_unique.mpr
    exact ⟨⟨fun a b => Subtype.ext ((uniq a).trans (uniq b).symm)⟩, ⟨⟨G, le_rfl, tree⟩⟩⟩
  have det := congrArg (Int.castRingHom ℝ) (kirchhoff_matrix_tree_lapMatrix G r)
  rw [num, RingHom.map_det_submatrix] at det
  have mat : ((G.lapMatrix ℤ).map (Int.castRingHom ℝ)) = L G := by
    ext i j; by_cases e : i = j <;> simp [L, lapMatrix, degMatrix, adjMatrix_apply, e]
  rw [mat] at det; simpa using det

-- Ground at r by adding one to its diagonal. Multilinearity gives the tree cofactor.
private lemma grounded_update (tree : G.IsTree) (r : V) :
    (L G + vecMulVec (Pi.single r (1 : ℝ)) (Pi.single r (1 : ℝ))).det = 1 := by
  classical
  let S := univ.erase r
  let b : V → ℝ := Pi.single r 1
  have same : L G + vecMulVec b b = (L G).updateRow r ((L G) r + b) := by
    ext i j; by_cases hi : i = r <;> simp [Matrix.updateRow, Function.update, hi, vecMulVec, b]
  have replace : (L G).updateRow r b =
      Matrix.of (S.piecewise (L G).row (1 : Matrix V V ℝ).row) := by
    ext i j; by_cases hi : i = r <;> simp [Matrix.updateRow, Function.update, hi, b, S,
      Pi.single_apply, Matrix.one_apply, eq_comm]
  rw [same, det_updateRow_add, updateRow_eq_self, replace, det_piecewise_one_eq_submatrix_det]
  have := tree.connected.nonempty
  rw [show (L G).det = 0 from G.det_lapMatrix_eq_zero ℝ, zero_add]
  let e : S ≃ {i : V // i ≠ r} := Equiv.subtypeEquivRight (fun i => by simp [S])
  exact (det_submatrix_equiv_self e
    ((L G).submatrix (Subtype.val : {i : V // i ≠ r} → V) Subtype.val)).trans
    (grounded_det G tree r)


-- Multiplying D on the left by the grounded Laplacian does not change its determinant.
-- The product is a scalar identity plus a rank-two update. Sylvester's identity therefore
-- leaves just a two-by-two determinant; its only nontrivial entry uses Dτ = m1.
private lemma det_dist (tree : G.IsTree) (r : V) :
    (D G).det = (-2 : ℝ) ^ Fintype.card V * (-(m G)/4) := by
  let b : V → ℝ := Pi.single r 1
  let K := L G + vecMulVec b b
  let U : Matrix V (Fin 2) ℝ := Matrix.of fun i k => if k = 0 then tau G i else b i
  let B : Matrix (Fin 2) V ℝ := Matrix.of fun k j => if k = 0 then -(1 / 2) else -(D G r j)/2
  have left : b ᵥ* D G = (D G) r := by ext j; simp [b, vecMul, dotProduct, Pi.single_apply]
  have update : K * D G = (-2 : ℝ) • (1 + U*B) := by
    dsimp only [K]; rw [Matrix.add_mul, vecMulVec_mul, left]; ext i j
    have a := congrFun (congrFun (tree.lapMatrix_mul_graphDistance G) i) j
    change (L G * D G) i j + 2 * (1 : Matrix V V ℝ) i j = tau G i * 1 at a
    change (L G * D G) i j + b i * D G r j = (-2:ℝ) * ((1 : Matrix V V ℝ) i j + (U*B) i j)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, U, B, of_apply, Fin.isValue, ↓reduceIte]
    rw [Matrix.mul_apply] at a
    norm_num; linarith
  have bb : ∑ i, b i = 1 := by simp [b, Pi.single_apply]
  have dot : ∑ i, D G r i * tau G i = m G := norm_tau G tree r
  have root : ∑ i, D G r i * b i = 0 := by
    simp [b, Pi.single_apply, mul_ite, D, graphDistanceMatrix]
  have small : B * U = !![-1, -(1 / 2); -(m G)/2, 0] := by
    ext k l; fin_cases k <;> fin_cases l <;> simp only [Matrix.mul_apply, B, U, of_apply,
      Fin.isValue]
    · change (∑ i, -(1 / 2) * tau G i) = -1; rw [← mul_sum, sum_tau G tree]; norm_num
    · change (∑ i, -(1 / 2) * b i) = -(1 / 2); rw [← mul_sum, bb]; norm_num
    · change (∑ i, -(D G r i)/2 * tau G i) = -(m G)/2
      simp_rw [show ∀ i, -(D G r i)/2 * tau G i = -(1 / 2) * (D G r i * tau G i) from
        fun i => by ring]
      rw [← mul_sum, dot]; ring
    · change (∑ i, -(D G r i)/2 * b i) = 0
      simp_rw [show ∀ i, -(D G r i)/2 * b i = -(1 / 2) * (D G r i * b i) from fun i => by ring]
      rw [← mul_sum, root]; norm_num
  have det := congrArg Matrix.det update
  rw [det_mul, show K.det = 1 from grounded_update G tree r, one_mul, det_smul,
    det_one_add_mul_comm, small, det_fin_two] at det
  convert det using 2; norm_num; ring

/-- **Graham–Pollak determinant of the distance matrix of a tree.** For a finite unweighted
nontrivial tree with $m$ edges (hence $m+1$ vertices), the integer distance determinant is
$(-1)^m2^{m-1}m$. In particular it does not depend on the shape of the tree.

Sources:
- R. L. Graham and H. O. Pollak, *On the Addressing Problem for Loop Switching* (1971),
  [proof of Theorem 3, pp. 2509–2511](https://mathweb.ucsd.edu/~ronspubs/71_05_loop_switching.pdf#page=15),
  with the [determinant formula on p. 2511](https://mathweb.ucsd.edu/~ronspubs/71_05_loop_switching.pdf#page=17).
- H. Zhou, Q. Ding and R. Jia, *On distance matrices of graphs*,
  [§4, after (8), p. 19](https://arxiv.org/pdf/1701.04162#page=19), recover that formula by
  specialization. The proof here instead uses a grounded Laplacian and a rank-two update. -/
public theorem IsTree.graphDistanceMatrix_det [Nontrivial V] (tree : G.IsTree) :
    (G.graphDistanceMatrix ℤ).det = (-1 : ℤ)^G.edgeFinset.card *
      2^(G.edgeFinset.card - 1) * G.edgeFinset.card := by
  obtain ⟨r⟩ := tree.connected.nonempty
  have val := det_dist G tree r
  have card := tree.card_edgeFinset
  have pos : 0 < G.edgeFinset.card := by have := Fintype.one_lt_card (α := V); omega
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [← card, ha] at val
  have hm : m G = a+1 := by dsimp [m]; rw [ha]; push_cast; rfl
  rw [hm, pow_succ, pow_succ, neg_pow] at val
  have result : (D G).det =
      (-1 : ℝ)^G.edgeFinset.card * 2^(G.edgeFinset.card - 1) * G.edgeFinset.card := by
    rw [ha, show a.succ - 1 = a by omega, pow_succ]; push_cast; linarith only [val]
  have mat : ((G.graphDistanceMatrix ℤ).map (Int.castRingHom ℝ)) = D G := by
    ext; simp [D, graphDistanceMatrix]
  have dd := (Int.castRingHom ℝ).map_det (G.graphDistanceMatrix ℤ)
  change ((G.graphDistanceMatrix ℤ).det : ℝ) =
    ((G.graphDistanceMatrix ℤ).map (Int.castRingHom ℝ)).det at dd
  rw [mat] at dd
  rw [← dd] at result; exact_mod_cast result


omit [DecidableEq V] in
private lemma dual (tree : G.IsTree) : D G *ᵥ tau G = fun _ => m G := funext (norm_tau G tree)

-- For centered masses their distance potential solves a Poisson equation with source -2x.
private lemma poisson_centered (tree : G.IsTree) {x : V → ℝ} (hx : ∑ i, x i = 0) :
    L G *ᵥ (D G *ᵥ x) = (-2 : ℝ) • x := by
  have mat := tree.lapMatrix_mul_graphDistance G
  change L G * D G + (2 : ℝ) • (1 : Matrix V V ℝ) = vecMulVec (tau G) 1 at mat
  have e := congrArg (fun A : Matrix V V ℝ => A *ᵥ x) mat
  simp only [Matrix.add_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, one_dotProduct,
    hx, MulOpposite.op_zero, zero_smul, ← mulVec_mulVec] at e
  funext i; have h := congrFun e i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢; linarith

/-- **Strict negative type of tree distance.** For any finite unweighted tree and any
nonzero real vertex vector of sum zero, the distance quadratic form is strictly negative.
More precisely, minus twice that form is the Laplacian energy of its distance potential.

Source: M. Goubko and A. Veremyev, *Bilinear matrix equation characterizes Laplacian and
distance matrices of weighted trees*, [§2, Lemma 2.3, p. 3](https://arxiv.org/pdf/2008.06068#page=3),
for the spherical squared-Euclidean distance property. The displayed energy identity and
strictness on the centered subspace are derived here. -/
public theorem IsTree.graphDistanceMatrix_negative_type (tree : G.IsTree) (x : V → ℝ)
    (centered : ∑ i, x i = 0) :
    let f := G.graphDistanceMatrix ℝ *ᵥ x
    f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) = -2 * (x ⬝ᵥ f) ∧ (x ≠ 0 → x ⬝ᵥ f < 0) := by
  let f := D G *ᵥ x
  have eq := poisson_centered G tree centered
  change L G *ᵥ f = _ at eq
  have energy : f ⬝ᵥ (L G *ᵥ f) = -2 * (x ⬝ᵥ f) := by
    rw [eq, dotProduct_smul, dotProduct_comm]; rfl
  refine ⟨energy, fun ne => ?_⟩
  have psd := G.posSemidef_lapMatrix ℝ
  have nonneg : 0 ≤ f ⬝ᵥ (L G *ᵥ f) := by
    simpa only [star_trivial] using psd.dotProduct_mulVec_nonneg f
  have nz : f ⬝ᵥ (L G *ᵥ f) ≠ 0 := by
    intro zero
    have van := (psd.dotProduct_mulVec_zero_iff (x := f)).mp
      (by simpa only [star_trivial] using zero)
    change L G *ᵥ f = 0 at van; rw [eq] at van
    exact ne ((smul_eq_zero.mp van).resolve_left (by norm_num))
  change x ⬝ᵥ f < 0; linarith [lt_of_le_of_ne nonneg (Ne.symm nz)]

omit [DecidableEq V] in
/-- **Maximum tree distance quadratic form at total mass one.** Over all real vertex
weights summing to one on a finite unweighted tree, the distance quadratic form is at most
half the number of edges. Equality holds only for the weights $(2-d(v))/2$, and those
weights attain the bound. The feasible weights are signed, not necessarily probabilities.

Source: M. Goubko and A. Veremyev, *Bilinear matrix equation characterizes Laplacian and
distance matrices of weighted trees*, [equation (2) and Lemma 2.3, pp. 2–3](https://arxiv.org/pdf/2008.06068#page=3),
for the inverse and spherical distance property. This constrained maximum and equality
statement are derived here. -/
public theorem IsTree.graphDistanceMatrix_mass_one (tree : G.IsTree) (x : V → ℝ)
    (mass : ∑ i, x i = 1) :
    let D := G.graphDistanceMatrix ℝ
    x ⬝ᵥ (D *ᵥ x) ≤ (G.edgeFinset.card : ℝ) / 2 ∧
      (x ⬝ᵥ (D *ᵥ x) = (G.edgeFinset.card : ℝ) / 2 ↔ ∀ i, x i = (2 - G.degree i) / 2) := by
  classical
  let a := (1 / 2 : ℝ) • tau G
  let y := x - a
  have total : ∑ i, a i = 1 := by simp [a, ← mul_sum, sum_tau G tree]
  have cent : ∑ i, y i = 0 := by simp [y, sum_sub_distrib, mass, total]
  have da : D G *ᵥ a = (m G / 2) • (1 : V → ℝ) := by
    rw [show D G *ᵥ a = (1 / 2 : ℝ) • (D G *ᵥ tau G) from mulVec_smul .., dual G tree]
    funext i; simp; ring
  have symm : (D G)ᵀ = D G := by ext i j; exact congrArg Nat.cast (G.dist_comm ..)
  have cross : a ⬝ᵥ (D G *ᵥ x) = m G / 2 := by
    rw [← symm, dotProduct_transpose_mulVec, da, dotProduct_smul, dotProduct_one, mass]; simp
  have quad : y ⬝ᵥ (D G *ᵥ y) = x ⬝ᵥ (D G *ᵥ x) - m G / 2 := by
    dsimp only [y]; rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, da, cross,
      dotProduct_smul, dotProduct_smul, dotProduct_one, dotProduct_one, mass, total]; simp
  have neg := (tree.graphDistanceMatrix_negative_type G y cent).2
  change _ ≤ m G / 2 ∧ (_ = m G / 2 ↔ _)
  by_cases zero : y = 0
  · have same : x = a := sub_eq_zero.mp zero
    rw [zero] at quad; simp only [zero_dotProduct] at quad
    refine ⟨by linarith, ⟨fun _ i => ?_, fun _ => by linarith⟩⟩
    rw [same]; change (1 / 2 : ℝ) * (2 - G.degree i) = _; ring
  · have strict := neg zero
    refine ⟨by linarith, iff_of_false (by linarith) (fun all => zero (sub_eq_zero.mpr (funext ?_)))⟩
    intro i; change x i = (1 / 2) * tau G i; rw [all]; dsimp [tau]; ring

end SimpleGraph
