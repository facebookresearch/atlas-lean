/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialComplex.FixedOrbits
public import Mathlib.GroupTheory.Perm.Sign
import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Setoid.Basic

/-! # Oriented face traces and the Euler characteristic of the fixed realization

The trace here is on oriented simplicial **chains**. No comparison with the trace on homology
or topological Lefschetz fixed-point theorem is asserted.
-/

public noncomputable section
open Function Set Equiv Equiv.Perm Finset Convexity
namespace PreAbstractSimplicialComplex
variable {V : Type*} [Fintype V] (K : PreAbstractSimplicialComplex V) (p : Perm V)

omit [Fintype V] in
lemma mem_perm_invariantFace {s : Finset V} (h : s.map p.toEmbedding = s) (x : V) :
    p x ∈ s ↔ x ∈ s := by
  calc
    p x ∈ s ↔ p x ∈ s.map p.toEmbedding := by rw [h]
    _ ↔ _ := Finset.mem_map' p.toEmbedding

omit [Fintype V] in
private lemma sat {s : Finset V} (h : s.map p.toEmbedding = s) {i j : V} (e : p.SameCycle i j) :
    i ∈ s ↔ j ∈ s :=
  Iff.of_eq <| (MetaMathlibExt.sameCycle_setoid_le_iff (s := Setoid.ker fun v => v ∈ s)).mpr
    (fun v => propext (mem_perm_invariantFace p h v).symm) e

open Classical in
private lemma expand_image (s : Finset V) (h : s.map p.toEmbedding = s) :
    expandOrbits p (s.image (Quotient.mk (SameCycle.setoid p))) = s := by
  ext x; rw [mem_expandOrbits, Finset.mem_image]; constructor
  · rintro ⟨y,hy,e⟩; exact (sat p h (Quotient.exact e)).mp hy
  · exact fun hx => ⟨x,hx,rfl⟩

private lemma expand_stable (t : Finset (Quotient (SameCycle.setoid p))) :
    (expandOrbits p t).map p.toEmbedding = expandOrbits p t := by
  ext x; obtain ⟨y,rfl⟩ := p.surjective x
  change p.toEmbedding y ∈ _ ↔ _
  rw [Finset.mem_map', mem_expandOrbits, mem_expandOrbits]
  rw [show Quotient.mk (SameCycle.setoid p) (p y) = Quotient.mk _ y from
    Quotient.sound (sameCycle_apply_left.mpr SameCycle.rfl)]

open Classical in
private lemma image_expand (t : Finset (Quotient (SameCycle.setoid p))) :
    (expandOrbits p t).image (Quotient.mk _) = t := by
  ext x; rw [Finset.mem_image]; constructor
  · rintro ⟨v,h,rfl⟩; exact (mem_expandOrbits p).mp h
  · obtain ⟨v,rfl⟩ := Quotient.exists_rep x; intro h; exact ⟨v,(mem_expandOrbits p).mpr h,rfl⟩

open Classical in
private def faceEquiv :
    {s : K.faces // s.val.map p.toEmbedding = s.val} ≃ (K.orbitComplex p).faces where
  toFun s := ⟨s.val.val.image (Quotient.mk _), by
    apply (mem_orbitComplex K p).mpr; rw [expand_image p _ s.2]; exact s.val.2⟩
  invFun t := ⟨⟨expandOrbits p t.val,(mem_orbitComplex K p).mp t.2⟩, expand_stable p _⟩
  left_inv s := Subtype.ext (Subtype.ext (expand_image p _ s.2))
  right_inv t := Subtype.ext (image_expand p _)

omit [Fintype V] in
open Classical in
private lemma cycles_in_face (s : Finset V) (h : s.map p.toEmbedding = s) :
    Nat.card (Quotient (SameCycle.setoid (p.subtypePerm (mem_perm_invariantFace p h)))) =
      (s.image (Quotient.mk (SameCycle.setoid p))).card := by
  let q := Quotient.mk (SameCycle.setoid p)
  let f (x : s) : s.image q := ⟨q x.val,Finset.mem_image_of_mem _ x.2⟩
  have sur : Surjective f := by
    rintro ⟨z,hz⟩; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz; exact ⟨⟨x,hx⟩,rfl⟩
  let e : Quotient (SameCycle.setoid (p.subtypePerm (mem_perm_invariantFace p h))) ≃ s.image q :=
    (Quotient.congrRight (r' := Setoid.ker f) (fun x y =>
      sameCycle_subtypePerm.trans ((@Quotient.eq _ (SameCycle.setoid p) x.val y.val).symm.trans
        (Subtype.ext_iff (a1 := f x) (a2 := f y)).symm))).trans
      (Setoid.quotientKerEquivOfSurjective f sur)
  exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))

omit [Fintype V] in
open Classical in
private lemma signed_fixed [DecidableEq V] (s : Finset V) (h : s.map p.toEmbedding = s)
    (hs : s.Nonempty) :
    (-1 : ℤ) ^ (s.card - 1) * (sign (p.subtypePerm (mem_perm_invariantFace p h)) : ℤˣ) =
      (-1 : ℤ) ^ ((s.image (Quotient.mk (SameCycle.setoid p))).card - 1) := by
  classical
  let c := (s.image (Quotient.mk (SameCycle.setoid p))).card
  have hc : 0 < c := Finset.card_pos.mpr (hs.image _)
  have hn := Finset.card_pos.mpr hs
  rw [MetaMathlibExt.sign_eq_neg_one_pow_card_add_cycleQuotientCount,
    MetaMathlibExt.cycleQuotientCount, cycles_in_face p s h, Fintype.card_coe]
  change (-1 : ℤ) ^ (s.card - 1) * ↑((-1 : ℤˣ) ^ (s.card + c)) = (-1 : ℤ) ^ (c - 1)
  rw [Units.val_pow_eq_pow_val]; change (-1 : ℤ) ^ _ * (-1) ^ _ = _; rw [← pow_add]
  rw [show s.card - 1 + (s.card + c) = 2 * s.card + (c - 1) by omega, pow_add, pow_mul]; simp

private def transport {s t : Finset V} (h : s.map p.toEmbedding = t) : s ≃ t :=
  p.subtypeEquiv fun x => by subst t; exact (Finset.mem_map' p.toEmbedding).symm

variable [LinearOrder V]

/- Row and column indices are nonempty faces with k vertices. The basis of each oriented
simplex uses its increasing vertex order. Reindexing the vertices can change orientation. -/
open Classical in
/-- **The signed face matrix of a vertex permutation.**
Index rows and columns by the faces with $k$ vertices. Order the vertices of each face
increasingly. In the column of a face, its image face has entry the sign of the bijection
on these ordered vertices. All other entries are zero; if the image is not a face the
entire column is zero. For a simplicial automorphism this gives its oriented face matrix.

Source: Derived here for the trace calculation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.C, Exercise 4, printed p. 184. -/
def orientedFaceMatrix (k : ℕ) : Matrix {s : K.faces // s.val.card = k}
    {s : K.faces // s.val.card = k} ℤ := fun t s =>
  if h : s.val.val.map p.toEmbedding = t.val.val then
    let e : s.val.val ≃ t.val.val := transport p h
    ((sign (((s.val.val.orderIsoOfFin s.2).toEquiv.trans e).trans
      (t.val.val.orderIsoOfFin t.2).toEquiv.symm)) : ℤ)
  else 0

omit [Fintype V] in
lemma orientedFaceMatrix_self (k : ℕ) (s : {s : K.faces // s.val.card = k})
    (h : s.val.val.map p.toEmbedding = s.val.val) :
    orientedFaceMatrix K p k s s = (sign (p.subtypePerm (mem_perm_invariantFace p h)) : ℤˣ) := by
  classical
  unfold orientedFaceMatrix; rw [dite_eq_left h]
  let b := (s.val.val.orderIsoOfFin s.2).toEquiv.symm
  exact congrArg (fun u : ℤˣ => (u : ℤ))
    (sign_permCongr b (p.subtypePerm (mem_perm_invariantFace p h)))

open Classical in
/-- **The alternating oriented face trace equals the Euler face count of the fixed locus.**
For any permutation of the labels of a finite complex, the alternating trace of the signed
face matrices equals the alternating face count of the orbit complex. A face whose image is
missing gives a zero column. When the permutation preserves faces, it acts on the realization,
and this count is the Euler characteristic of its fixed locus. A setwise-fixed simplex
contributes its orientation sign to its degree trace, not necessarily $+1$.

Source: Derived here for the chain-level part of the problem posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.C, Exercise 4, printed p. 184. -/
theorem alternating_face_trace :
    ∑ k ∈ Finset.range (Fintype.card V + 1), (-1 : ℤ) ^ (k - 1) * (orientedFaceMatrix K p k).trace =
      ∑ t : (K.orbitComplex p).faces, (-1 : ℤ) ^ (t.val.card - 1) := by
  classical
  let d (s : K.faces) := if h : s.val.map p.toEmbedding = s.val then
    (-1 : ℤ) ^ (s.val.card - 1) * (sign (p.subtypePerm (mem_perm_invariantFace p h)) : ℤˣ) else 0
  have hk (k : ℕ) : (-1 : ℤ) ^ (k - 1) * (orientedFaceMatrix K p k).trace =
      ∑ s : {s : K.faces // s.val.card = k}, d s.val := by
    rw [Matrix.trace, Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
    by_cases h : s.val.val.map p.toEmbedding = s.val.val
    · simp only [Matrix.diag_apply, orientedFaceMatrix_self K p k s h, d, dite_eq_left h, s.2]
    · simp [Matrix.diag_apply, orientedFaceMatrix, d, h]
  have collect (k : ℕ) : (∑ s : {s : K.faces // s.val.card = k}, d s.val) =
      ∑ s : K.faces with s.val.card = k, d s :=
    (Finset.sum_subtype _ (fun _ => by simp) d).symm
  simp_rw [hk, collect]
  rw [Finset.sum_fiberwise_of_maps_to (g := fun s : K.faces => s.val.card)
    (fun s _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ s.val)))]
  let fixed (s : K.faces) := s.val.map p.toEmbedding = s.val
  rw [← Fintype.sum_subtype_add_sum_subtype fixed d]
  have zero (s : {s : K.faces // ¬ fixed s}) : d s.val = 0 := dite_eq_right s.2
  simp only [zero, Finset.sum_const_zero, add_zero]
  apply Fintype.sum_equiv (faceEquiv K p); intro s
  change d s.val = _
  rw [show d s.val = _ from dite_eq_left s.2]
  exact signed_fixed p _ s.2 (K.isRelLowerSet_faces s.val.2).1

section Discrete
variable {W : Type*} (L : PreAbstractSimplicialComplex W) [DiscreteTopology L.barycentricCarrier]

private lemma singleton_face (s : L.faces) : ∃ v, s.val = {v} := by
  classical
  obtain ⟨v,hv⟩ := (L.isRelLowerSet_faces s.2).1
  have : Nonempty s.val := ⟨⟨v,hv⟩⟩
  have mem (w : StdSimplex ℝ s.val) : w.map Subtype.val ∈ L.barycentricCarrier := by
    rw [mem_barycentricCarrier, StdSimplex.weights_map,
      Finsupp.support_mapDomain_of_nonneg w.nonneg]
    refine (L.isRelLowerSet_faces s.2).2 ?_ (Finset.image_nonempty.mpr w.support_weights_nonempty)
    intro x hx; obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx; exact a.2
  let f (w : StdSimplex ℝ s.val) : L.barycentricCarrier := ⟨_,mem w⟩
  have cf : Continuous f := (StdSimplex.continuous_map ℝ Subtype.val).subtype_mk mem
  refine ⟨v, Finset.Subset.antisymm (fun x hx => ?_) (Finset.singleton_subset_iff.mpr hv)⟩
  have e := congrArg Subtype.val (cf.isConst_of_preconnectedSpace (.single ⟨x,hx⟩) (.single ⟨v,hv⟩))
  change StdSimplex.map _ _ = StdSimplex.map _ _ at e
  simpa only [StdSimplex.map_single, StdSimplex.single_injective.eq_iff, Finset.mem_singleton]
    using e

private def supportEquiv : L.barycentricCarrier ≃ L.faces := by
  classical
  let f (w : L.barycentricCarrier) : L.faces :=
    ⟨w.val.weights.support,(mem_barycentricCarrier ..).mp w.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    obtain ⟨v,hv⟩ := singleton_face L (f x)
    have hy : y.val.weights.support = {v} := (congrArg Subtype.val h).symm.trans hv
    apply Subtype.ext; exact (StdSimplex.support_weights_eq_singleton.mp hv).trans
      (StdSimplex.support_weights_eq_singleton.mp hy).symm
  · intro s; obtain ⟨v,hv⟩ := singleton_face L s
    have e := StdSimplex.support_weights_eq_singleton.mpr (rfl : StdSimplex.single (R := ℝ) v = _)
    exact ⟨⟨.single v, (mem_barycentricCarrier ..).mpr ((e.trans hv.symm) ▸ s.2)⟩,
      Subtype.ext (e.trans hv.symm)⟩
end Discrete

open Classical in
/-- **Isolated simplicial fixed points are counted by the alternating oriented chain trace.**
For a face-preserving vertex permutation of a finite complex, if the geometric fixed
locus is discrete, it is finite. The alternating trace on oriented face chains equals its number
of points, even when none of those points is an original vertex.

Source: Derived here for the isolated-fixed-point conclusion posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.C, Exercise 4, printed p. 184. The exercise asks for the homological Lefschetz number;
the equality here is for the alternating trace on oriented face chains. -/
theorem trace_eq_card_of_discrete (hp : ∀ s : Finset V, s.map p.toEmbedding ∈ K ↔ s ∈ K)
    [DiscreteTopology (Function.fixedPoints (K.permutePoints p hp))] :
    Finite (Function.fixedPoints (K.permutePoints p hp)) ∧
      ∑ k ∈ Finset.range (Fintype.card V + 1),
        (-1 : ℤ) ^ (k - 1) * (orientedFaceMatrix K p k).trace =
        (Nat.card (Function.fixedPoints (K.permutePoints p hp)) : ℤ) := by
  classical
  let e := fixedRealization K p hp
  have : DiscreteTopology (K.orbitComplex p).barycentricCarrier := e.discreteTopology
  let f := e.toEquiv.trans (supportEquiv (K.orbitComplex p))
  refine ⟨Finite.of_injective _ f.injective, ?_⟩
  rw [alternating_face_trace, Nat.card_congr f, Nat.card_eq_fintype_card]
  have hc (s : (K.orbitComplex p).faces) : s.val.card = 1 :=
    Finset.card_eq_one.mpr (singleton_face _ s)
  simp [hc]

end PreAbstractSimplicialComplex
