/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.SingleTetrahedronLabels
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.Tactic

/-! # Integral simplicial homology of the paired tetrahedron -/
public noncomputable section

open Function CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped BigOperators Simplicial
namespace SingleTetrahedron
local notation "F" k:arg => Cell k →₀ ℤ
local notation "skip" j:arg => Fin.succAboveOrderEmb j
/-- **The simplicial chain complex of the paired tetrahedron.**

`chains` is the alternating face map complex of the free abelian groups on the labels of
`cells`: in degree $n$ it is the free $\mathbb Z$-module on `Cell n`, and the differential
sends the basis vector of a label $c$ in degree $n+1$ to the sum over $i \le n+1$ of
$(-1)^i$ times the basis vector of `restrict` $\delta_i$ $c$, where $\delta_i$ is the order
embedding of $\{0,\dots,n\}$ into $\{0,\dots,n+1\}$ that skips $i$.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
*Algebraic Topology*, online edition, §2.1, Exercise 7, printed p. 131;
the signs follow printed p. 105. -/
@[expose, reducible]
def chains : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of ℤ (F n))
    (SemiSimplicialAlternatingFaceMapComplex.objD (cells ⋙ ModuleCat.free ℤ))
    (SemiSimplicialAlternatingFaceMapComplex.d_squared (cells ⋙ ModuleCat.free ℤ))

lemma chains_eq :
    chains =
      SemiSimplicialAlternatingFaceMapComplex.obj (cells ⋙ ModuleCat.free ℤ) := rfl

/-- **The basis chain of a label.**

`gen c` is the chain with coefficient $1$ on the label $c$ and $0$ elsewhere.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
*Algebraic Topology*, online edition, §2.1, Exercise 7, printed p. 131. -/
def gen {k : ℕ} (c : Cell k) : F k :=
  Finsupp.single c 1

private lemma sum_faces (n : ℕ) (c : Cell (n + 1)) :
    (chains.d (n + 1) n) (gen c) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • gen (restrict (skip i) c) := by
  have eq :
    chains.d (n + 1) n =
      SemiSimplicialAlternatingFaceMapComplex.objD (cells ⋙ ModuleCat.free ℤ) n :=
    SemiSimplicialAlternatingFaceMapComplex.obj_d (cells ⋙ ModuleCat.free ℤ) n
  refine (ConcreteCategory.congr_hom eq (gen c)).trans ?_
  change
    (SemiSimplicialAlternatingFaceMapComplex.objD (cells ⋙ ModuleCat.free ℤ) n).hom
        (gen c) =
      _
  unfold SemiSimplicialAlternatingFaceMapComplex.objD
  erw [ModuleCat.hom_sum, LinearMap.sum_apply]; apply Finset.sum_congr rfl
  intro i _
  rcases neg_one_pow_eq_or ℤ i.val with e | e <;> rw [e] <;>
      simp only [one_smul, neg_smul] <;>
    first
    | exact ModuleCat.free_map_apply ((cells).map (SemiSimplexCategory.δ i).op) c
    | apply congrArg Neg.neg
      exact ModuleCat.free_map_apply ((cells).map (SemiSimplexCategory.δ i).op) c

/-- **Only the bridge has a nonzero boundary among the three oriented edges.**

In the paired tetrahedron two edges are loops at the two respective vertices $A$ and $B$.
Their integral simplicial boundaries vanish. The third edge runs from $A$ to $B$ and its
boundary is $[B]-[A]$.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 7, printed p. 131, using the boundary convention on printed p. 105. -/
lemma boundary_edges :
    (chains.d 1 0) (gen loopA) = 0 ∧
      (chains.d 1 0) (gen bridge) = gen vertexB - gen vertexA ∧
        (chains.d 1 0) (gen loopB) = 0 := by
  have a := sum_faces 0 loopA; have b := sum_faces 0 bridge
  have c := sum_faces 0 loopB
  simp only [Nat.reduceAdd, Fin.sum_univ_two] at a b c
  rw [(endpoints 0).1, (endpoints 1).1] at a
  rw [(endpoints 0).2.1, (endpoints 1).2.1] at b
  rw [(endpoints 0).2.2, (endpoints 1).2.2] at c; constructor
  · simpa using a
  · constructor
    · simpa [sub_eq_add_neg] using b
    · simpa using c

/-- **The boundaries of the two triangles are the two edge loops.**

With the vertex order inherited from the paired tetrahedron, each oriented triangle has the
bridge twice with opposite signs in its boundary. The two surviving terms are the loop at
$A$ and the loop at $B$, respectively, each with positive coefficient.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 7, printed p. 131. -/
lemma boundary_triangles :
    (chains.d 2 1) (gen faceA) = gen loopA ∧
      (chains.d 2 1) (gen faceB) = gen loopB := by
  have a := sum_faces 1 faceA; have b := sum_faces 1 faceB
  simp only [Nat.reduceAdd, Fin.sum_univ_three] at a b
  rw [(triangle_sides 0).1, (triangle_sides 1).1, (triangle_sides 2).1] at a
  rw [(triangle_sides 0).2, (triangle_sides 1).2, (triangle_sides 2).2] at b
  constructor <;>
    first
    | simpa [add_assoc] using a
    | simpa [add_assoc] using b

lemma boundary_top : (chains.d 3 2) (gen top) = 0 := by
  have a := sum_faces 2 top
  rw [Fin.sum_univ_four, tetrahedron_faces, tetrahedron_faces, tetrahedron_faces,
    tetrahedron_faces] at a
  simpa using a

-- Expand chains in the actual quotient-cell basis to identify cycles and boundaries.
private lemma zero_expand (x : F 0) :
    x = x vertexA • gen vertexA + x vertexB • gen vertexB := by
  classical ext c
  rcases vertices c with rfl | rfl <;>
    simp [gen, distinct_vertices, Ne.symm distinct_vertices]

private lemma one_expand (x : F 1) :
    x = x loopA • gen loopA + x bridge • gen bridge + x loopB • gen loopB := by
  classical obtain ⟨u, v, w⟩ := distinct_edges; ext c
  rcases edges c with rfl | rfl | rfl <;>
    simp [gen, u, v, w, Ne.symm u, Ne.symm v, Ne.symm w]

private lemma two_expand (x : F 2) : x = x faceA • gen faceA + x faceB • gen faceB := by
  classical ext c
  rcases triangles c with rfl | rfl <;>
    simp [gen, distinct_faces, Ne.symm distinct_faces]

lemma boundary_one (x : F 1) :
    (chains.d 1 0) x = x bridge • (gen vertexB - gen vertexA) := by
  conv_lhs => rw [one_expand x]
  change (chains.d 1 0).hom _ = _
  simp only [map_add, map_smul, boundary_edges.1, boundary_edges.2.1,
    boundary_edges.2.2, smul_zero, zero_add, add_zero]

lemma boundary_two (x : F 2) :
    (chains.d 2 1) x = x faceA • gen loopA + x faceB • gen loopB := by
  conv_lhs => rw [two_expand x]
  change (chains.d 2 1).hom _ = _
  simp only [map_add, map_smul, boundary_triangles.1, boundary_triangles.2]

private lemma d3 : chains.d 3 2 = 0 := by
  apply ModuleCat.free_hom_ext; intro c
  rw [only_top c]; exact boundary_top

private lemma d4 : chains.d 4 3 = 0 := by
  apply ModuleCat.free_hom_ext; intro c
  exact isEmptyElim (α := Cell (0 + 4)) c

private lemma ker1 (x : F 1) : (chains.d 1 0) x = 0 ↔ x bridge = 0 := by
  rw [boundary_one]; constructor
  · intro h; have e := congrArg (fun w : F 0 ↦ w vertexB) h
    simpa [gen, distinct_vertices] using e
  · intro h; rw [h, zero_smul]

private lemma ker2 (x : F 2) (h : (chains.d 2 1) x = 0) : x = 0 := by
  rw [boundary_two] at h; obtain ⟨_, v, _⟩ := distinct_edges
  have u := congrArg (fun w : F 1 ↦ w loopA) h
  have z := congrArg (fun w : F 1 ↦ w loopB) h
  have ua : x faceA = 0 := by simpa [gen, v, Ne.symm v] using u
  have zb : x faceB = 0 := by simpa [gen, v, Ne.symm v] using z
  rw [two_expand x, ua, zb, zero_smul, zero_smul, add_zero]

lemma degree_one : IsZero (chains.homology 1) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  rw [chains.exactAt_iff' 2 1 0 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  change ∀ x : F 1, (chains.d 1 0) x = 0 → ∃ y : F 2, (chains.d 2 1) y = x
  intro x hx; obtain hz := (ker1 x).mp hx
  refine ⟨(x : F 1) loopA • gen faceA + (x : F 1) loopB • gen faceB, ?_⟩
  change (chains.d 2 1).hom _ = x; rw [map_add, map_smul, map_smul]
  change _ • (chains.d 2 1) (gen faceA) + _ • (chains.d 2 1) (gen faceB) = x
  rw [boundary_triangles.1, boundary_triangles.2]
  simpa [hz] using (one_expand x).symm

lemma degree_two : IsZero (chains.homology 2) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  rw [chains.exactAt_iff' 3 2 1 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx; refine ⟨0, ?_⟩
  exact (map_zero (chains.d 3 2).hom).trans (ker2 x hx).symm

lemma degree_high (n : ℕ) : IsZero (chains.homology (n + 4)) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  apply HomologicalComplex.ExactAt.of_isZero
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ (F (n + 4)))

private def aug : (F 0) →ₗ[ℤ] ℤ :=
  Finsupp.lapply vertexA + Finsupp.lapply vertexB

private lemma augment (x : F 0) : aug x = x vertexA + x vertexB := rfl

private lemma aug_sur : Surjective aug := by
  intro z; refine ⟨z • gen vertexA, ?_⟩
  classical simp [augment, gen, distinct_vertices]

private lemma aug_kernel : LinearMap.range (chains.d 1 0).hom = LinearMap.ker aug := by
  ext x; constructor
  · rintro ⟨w, rfl⟩; change aug ((chains.d 1 0) w) = 0
    rw [boundary_one, map_smul, map_sub]
    simp [augment, gen, distinct_vertices,
      Ne.symm distinct_vertices]
  · intro hx; change x vertexA + x vertexB = 0 at hx
    refine ⟨x vertexB • gen bridge, ?_⟩
    rw [map_smul]; change _ • (chains.d 1 0) (gen bridge) = x
    rw [boundary_edges.2.1, smul_sub]; have z : x vertexA = -x vertexB := by linarith
    have zz := zero_expand x; rw [z] at zz
    simpa [sub_eq_add_neg, add_comm] using zz.symm

def degree_zero : chains.homology 0 ≅ ModuleCat.of ℤ ℤ := by
  let e := Submodule.quotEquivOfEq _ _ aug_kernel
  exact
    chains.isoHomologyι₀ ≪≫
      chains.opcyclesIsoSc' 1 0 0 (by simp) (by simp) ≪≫
        (chains.sc' 1 0 0).moduleCatOpcyclesIso ≪≫
          (e.trans (aug.quotKerEquivOfSurjective aug_sur)).toModuleIso

def degree_three : chains.homology 3 ≅ ModuleCat.of ℤ ℤ := by
  let _ : Subsingleton (Cell 3) := ⟨fun x y ↦ (only_top x).trans (only_top y).symm⟩
  exact
    (chains.isoHomologyπ 4 3 (by simp) d4).symm ≪≫
      chains.iCyclesIso 3 2 (by simp) d3 ≪≫
        (Finsupp.uniqueLinearEquiv ℤ ℤ top).toModuleIso

/-- **The one-tetrahedron three-sphere has integral homology in degrees zero and three.**

For the delta complex obtained by the face identifications $023\sim123$ and $012\sim013$,
the integral simplicial homology is infinite cyclic in degrees zero and three and vanishes
in all other degrees. These are the homology objects of the alternating-face complex on the
free integral modules on the ordered simplex labels.

Source: Posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 7, printed p. 131. -/
lemma simplicial_homology :
    Nonempty (chains.homology 0 ≅ ModuleCat.of ℤ ℤ) ∧ IsZero (chains.homology 1) ∧
      IsZero (chains.homology 2) ∧ Nonempty (chains.homology 3 ≅ ModuleCat.of ℤ ℤ) ∧
      ∀ n, IsZero (chains.homology (n + 4)) :=
  ⟨⟨degree_zero⟩, degree_one, degree_two, ⟨degree_three⟩, degree_high⟩

end SingleTetrahedron
