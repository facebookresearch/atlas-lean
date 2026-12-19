/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.CyclicTetrahedronCells
public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.CyclicSectorDifferences
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Tactic

/-! # Marked integral boundaries in the cyclic tetrahedra -/

public noncomputable section

open Function CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped BigOperators Simplicial

namespace CyclicTetrahedra

local notation "F" n:arg k:arg => Cell n k →₀ ℤ
local notation "skip" j:arg => Fin.succAboveOrderEmb j
variable {n : ℕ}

@[expose, reducible]
def chains (n : ℕ) : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of (fun k ↦ ModuleCat.of ℤ (F n k))
    (SemiSimplicialAlternatingFaceMapComplex.objD (diagram n ⋙ ModuleCat.free ℤ))
    (SemiSimplicialAlternatingFaceMapComplex.d_squared
      (diagram n ⋙ ModuleCat.free ℤ))

lemma chains_eq (n : ℕ) :
    chains n =
      SemiSimplicialAlternatingFaceMapComplex.obj (diagram n ⋙ ModuleCat.free ℤ) := rfl

@[expose]
def gen {k : ℕ} (c : Cell n k) : F n k :=
  Finsupp.single c 1

-- Use the native alternating-face differential on a single generator before collecting rows.
private lemma sum_faces (k : ℕ) (c : Cell n (k + 1)) :
    ((chains n).d (k + 1) k) (gen c) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val • gen (restrict (skip i) c) := by
  have eq :
    (chains n).d (k + 1) k =
      SemiSimplicialAlternatingFaceMapComplex.objD (diagram n ⋙ ModuleCat.free ℤ)
        k :=
    SemiSimplicialAlternatingFaceMapComplex.obj_d (diagram n ⋙ ModuleCat.free ℤ) k
  refine (ConcreteCategory.congr_hom eq (gen c)).trans ?_
  change
    (SemiSimplicialAlternatingFaceMapComplex.objD (diagram n ⋙ ModuleCat.free ℤ) k).hom
      (gen c) = _
  unfold SemiSimplicialAlternatingFaceMapComplex.objD
  erw [ModuleCat.hom_sum, LinearMap.sum_apply]; apply Finset.sum_congr rfl
  intro i _
  rcases neg_one_pow_eq_or ℤ i.val with h | h <;> rw [h] <;>
      simp only [one_smul, neg_smul] <;>
    first
    | exact ModuleCat.free_map_apply ((diagram n).map (SemiSimplexCategory.δ i).op) c
    | apply congrArg Neg.neg
      exact ModuleCat.free_map_apply ((diagram n).map (SemiSimplexCategory.δ i).op) c

variable [NeZero n]

lemma edge_boundary (i : ZMod n) :
    ((chains n).d 1 0) (gen (axis n)) = 0 ∧
      ((chains n).d 1 0) (gen (equator n)) = 0 ∧
        ((chains n).d 1 0) (gen (spoke i)) = gen (rim n) - gen (pole n) := by
  have a := sum_faces 0 (axis n); have b := sum_faces 0 (equator n)
  have c := sum_faces 0 (spoke i)
  simp only [Nat.reduceAdd, Fin.sum_univ_two, axis_ends, equator_ends,
    spoke_ends] at a b c
  exact ⟨by simpa using a, by simpa using b, by simpa [sub_eq_add_neg] using c⟩

lemma bottom_boundary (i : ZMod n) :
    ((chains n).d 2 1) (gen (bottom i)) =
      gen (equator n) + gen (spoke i) - gen (spoke (i + 1)) := by
  have h := sum_faces 1 (bottom i)
  simp only [Nat.reduceAdd, Fin.sum_univ_three, bottom_sides] at h
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h

lemma wall_boundary (i : ZMod n) :
    ((chains n).d 2 1) (gen (wall i)) =
      gen (axis n) + gen (spoke (i - 1)) - gen (spoke i) := by
  have h := sum_faces 1 (wall i)
  simp only [Nat.reduceAdd, Fin.sum_univ_three, wall_sides] at h
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h

omit [NeZero n] in
lemma sector_boundary (i : ZMod n) :
    ((chains n).d 3 2) (gen (sector i)) =
      gen (bottom (i - 1)) - gen (bottom i) + gen (wall (i + 1)) - gen (wall i) := by
  have h := sum_faces 2 (sector i)
  simp only [Nat.reduceAdd, Fin.sum_univ_four, sector_faces] at h
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h

private def row {k : ℕ} (f : ZMod n → Cell n k) (x : ZMod n → ℤ) : F n k :=
  ∑ i, x i • gen (f i)

private lemma row_at {k : ℕ} (f : ZMod n → Cell n k) (inj : Function.Injective f)
    (x : ZMod n → ℤ) (i : ZMod n) : row f x (f i) = x i := by
  classical
  unfold row; rw [Finsupp.finsetSum_apply]
  simp [gen, Finsupp.single_apply, inj.eq_iff]

private lemma row_out {k : ℕ} (f : ZMod n → Cell n k) (c : Cell n k)
    (h : ∀ i, f i ≠ c) (x : ZMod n → ℤ) : row f x c = 0 := by
  classical
  unfold row; rw [Finsupp.finsetSum_apply]
  simp [gen, h]

def edgeChain (a b : ℤ) (s : ZMod n → ℤ) : F n 1 :=
  a • gen (axis n) + b • gen (equator n) + row spoke s

def faceChain (d f : ZMod n → ℤ) : F n 2 :=
  row bottom d + row wall f

def topChain (t : ZMod n → ℤ) : F n 3 :=
  row sector t

lemma edge_read (a b : ℤ) (s : ZMod n → ℤ) :
    edgeChain a b s (axis n) = a ∧
      edgeChain a b s (equator n) = b ∧ ∀ i, edgeChain a b s (spoke i) = s i := by
  classical
  have ab : axis n ≠ equator n := (edge_types (0 : ZMod n)).1
  obtain h := edge_types (n := n); constructor
  · simpa [edgeChain, gen, Finsupp.single_apply, ab, Ne.symm ab] using
      congrArg (fun z : ℤ ↦ a + z)
        (row_out spoke (axis n) (fun i ↦ Ne.symm (h i).2.1) s)
  constructor
  · simpa [edgeChain, gen, Finsupp.single_apply, ab] using
      congrArg (fun z : ℤ ↦ b + z)
        (row_out spoke (equator n) (fun i ↦ Ne.symm (h i).2.2) s)
  · intro i
    simp [edgeChain, gen, (h i).2.1, (h i).2.2,
      row_at _ spoke_inj]

lemma face_read (d f : ZMod n → ℤ) (i : ZMod n) :
    faceChain d f (bottom i) = d i ∧ faceChain d f (wall i) = f i := by
  unfold faceChain
  simp only [Finsupp.add_apply, row_at _ bottom_inj, row_at _ wall_inj,
    row_out wall (bottom i) (fun j ↦ Ne.symm (face_types _ _)),
    row_out bottom (wall i) (fun j ↦ face_types _ _), add_zero, zero_add, and_self]

lemma top_read (t : ZMod n → ℤ) (i : ZMod n) : topChain t (sector i) = t i :=
  row_at _ sector_inj t i

lemma edge_expansion (x : F n 1) :
    edgeChain (x (axis n)) (x (equator n)) (fun i ↦ x (spoke i)) = x := by
  ext c
  rcases edges c with rfl | rfl | ⟨i, rfl⟩
  · exact (edge_read ..).1
  · exact (edge_read ..).2.1
  · exact (edge_read ..).2.2 i

lemma face_expansion (x : F n 2) :
    faceChain (fun i ↦ x (bottom i)) (fun i ↦ x (wall i)) = x := by
  ext c
  rcases faces c with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact (face_read ..).1
  · exact (face_read ..).2

lemma top_expansion (x : F n 3) : topChain (fun i ↦ x (sector i)) = x := by
  ext c
  obtain ⟨i, rfl⟩ := sectors c; exact top_read _ i

private lemma row_shift {k : ℕ} (f : ZMod n → Cell n k) (s : ZMod n → ℤ)
    (a : ZMod n) : (∑ i, s i • gen (f (i + a))) = row f (fun i ↦ s (i - a)) := by
  have h := Equiv.sum_comp (Equiv.addRight a) (fun j ↦ s (j - a) • gen (f j))
  simpa [row] using h

private lemma row_sub {k : ℕ} (f : ZMod n → Cell n k) (s t : ZMod n → ℤ) :
    row f (fun i ↦ s i - t i) = row f s - row f t := by
  simp [row, sub_smul, Finset.sum_sub_distrib]

private lemma row_add {k : ℕ} (f : ZMod n → Cell n k) (s t : ZMod n → ℤ) :
    row f (fun i ↦ s i + t i) = row f s + row f t := by
  simp [row, add_smul, Finset.sum_add_distrib]

private lemma map_row {k l : ℕ} (u : (F n k) →ₗ[ℤ] (F n l)) (b : ZMod n → Cell n k)
    (v : ZMod n → F n l) (h : ∀ i, u (gen (b i)) = v i) (s : ZMod n → ℤ) :
    u (row b s) = ∑ i, s i • v i := by
  unfold row; rw [map_sum]
  apply Finset.sum_congr rfl; intro i _; rw [map_smul, h]

lemma edge_d (a b : ℤ) (s : ZMod n → ℤ) :
    ((chains n).d 1 0) (edgeChain a b s) =
      (∑ i, s i) • (gen (rim n) - gen (pole n)) := by
  change ((chains n).d 1 0).hom _ = _
  simp only [edgeChain, row, map_add, map_smul, map_sum]
  have h := edge_boundary (0 : ZMod n)
  change
    a • ((chains n).d 1 0) (gen (axis n)) +
          b • ((chains n).d 1 0) (gen (equator n)) +
        (∑ i, s i • ((chains n).d 1 0) (gen (spoke i))) =
      _
  rw [h.1, h.2.1]
  simp only [smul_zero, zero_add, (edge_boundary _).2.2, Finset.sum_smul]

/-- **The boundary of a face chain records both loop totals and one cyclic difference.**

For $n>0$, take tetrahedra $T_i$ indexed by $i\in\mathbb Z/n$, each with its vertices ordered
$0,1,2,3$ (bottom pole, top pole, $v_i$, $v_{i+1}$). Glue face $013$ of $T_i$ to face $012$ of
$T_{i+1}$, and face $023$ of $T_i$ to face $123$ of $T_{i+1}$, both preserving the vertex order.
The cells of each dimension are the ordered subfaces of the $T_i$ modulo the equivalence
relation generated by these two identifications and their restrictions to ordered subfaces.
Write $a$ and $b$ for the edges $01$ and $23$ of $T_0$, $s_i$ for the edge $02$ of $T_i$, and
$D_i$ and $F_i$ for the faces $023$ and $012$ of $T_i$, each oriented by its vertex order. Chains
are integral, with the alternating-face boundary.
The boundary of $\sum_i d_iD_i+\sum_i f_iF_i$ has coefficient $\sum_i f_i$ on $a$,
$\sum_i d_i$ on $b$, and $(d_i+f_{i+1})-(d_{i-1}+f_i)$ on $s_i$.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 8, printed p. 131. -/
lemma face_d (d f : ZMod n → ℤ) :
    ((chains n).d 2 1) (faceChain d f) =
      edgeChain (∑ i, f i) (∑ i, d i) (CyclicSum.diff (fun i ↦ d i + f (i + 1))) := by
  change ((chains n).d 2 1).hom (row bottom d + row wall f) = _
  rw [map_add, map_row _ _ _ (bottom_boundary (n := n)) d,
    map_row _ _ _ (wall_boundary (n := n)) f]
  simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_smul]
  rw [row_shift spoke d 1]
  have hf : (∑ i, f i • gen (spoke (i - 1))) = row spoke (fun i ↦ f (i + 1)) := by
    simpa [sub_eq_add_neg] using row_shift spoke f (-1)
  rw [hf]
  have eq :
    CyclicSum.diff (fun i ↦ d i + f (i + 1)) = fun i ↦
      (d i - d (i - 1)) + (f (i + 1) - f i) :=
    by funext i; simp [CyclicSum.diff]; ring
  unfold edgeChain; rw [eq, row_add, row_sub, row_sub]; unfold row; abel

/-- **The two face coefficients of a sector boundary are opposite directed differences.**

For $n>0$, take tetrahedra $T_i$ indexed by $i\in\mathbb Z/n$, each with its vertices ordered
$0,1,2,3$ (bottom pole, top pole, $v_i$, $v_{i+1}$). Glue face $013$ of $T_i$ to face $012$ of
$T_{i+1}$, and face $023$ of $T_i$ to face $123$ of $T_{i+1}$, both preserving the vertex order.
The cells of each dimension are the ordered subfaces of the $T_i$ modulo the equivalence
relation generated by these two identifications and their restrictions to ordered subfaces.
Write $a$ and $b$ for the edges $01$ and $23$ of $T_0$, $s_i$ for the edge $02$ of $T_i$, and
$D_i$ and $F_i$ for the faces $023$ and $012$ of $T_i$, each oriented by its vertex order. Chains
are integral, with the alternating-face boundary.
With each $T_i$ also oriented by its vertex order, the boundary of $\sum_i t_iT_i$ is
$\sum_i (t_{i+1}-t_i)D_i+\sum_i (t_{i-1}-t_i)F_i$.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 8, printed p. 131. -/
lemma sector_d (s : ZMod n → ℤ) :
    ((chains n).d 3 2) (topChain s) =
      faceChain (fun i ↦ s (i + 1) - s i) (fun i ↦ s (i - 1) - s i) := by
  change ((chains n).d 3 2).hom (row sector s) = _
  rw [map_row _ _ _ (sector_boundary (n := n)) s]
  simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [row_shift wall s 1]
  have hf : (∑ i, s i • gen (bottom (i - 1))) = row bottom (fun i ↦ s (i + 1)) := by
    simpa [sub_eq_add_neg] using row_shift bottom s (-1)
  rw [hf]; unfold faceChain; rw [row_sub, row_sub]; unfold row; abel

lemma edge_cycle (x : F n 1) :
    ((chains n).d 1 0) x = 0 ↔ (∑ i : ZMod n, x (spoke i)) = 0 := by
  have h := edge_d (x (axis n)) (x (equator n)) (fun i ↦ x (spoke i))
  rw [edge_expansion] at h; rw [h]; constructor
  · intro e; have v := congrArg (fun z : F n 0 ↦ z (rim n)) e
    simpa [gen, vertices_ne n] using v
  · intro e; rw [e, zero_smul]

end CyclicTetrahedra
