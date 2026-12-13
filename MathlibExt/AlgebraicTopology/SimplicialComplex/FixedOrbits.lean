/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finsupp.Order

/-! # Geometric fixed points as a simplicial complex of vertex orbits -/

public noncomputable section
open Convexity Function Set Equiv Equiv.Perm
open scoped BigOperators
namespace PreAbstractSimplicialComplex

variable {V : Type*} (K : PreAbstractSimplicialComplex V) (p : Perm V)

/- The standard barycentric realization, with Mathlib's topology on the simplex. -/
def barycentricCarrier : Set (StdSimplex ℝ V) := {x | x.weights.support ∈ K}

@[simp] lemma mem_barycentricCarrier (w : StdSimplex ℝ V) :
    w ∈ K.barycentricCarrier ↔ w.weights.support ∈ K := Iff.rfl

variable [Fintype V]

/- The full inverse image of a set of orbit labels. -/
open Classical in
def expandOrbits (t : Finset (Quotient (SameCycle.setoid p))) : Finset V :=
  Finset.univ.filter fun x => Quotient.mk (SameCycle.setoid p) x ∈ t

@[simp] lemma mem_expandOrbits {t : Finset (Quotient (SameCycle.setoid p))} {x : V} :
    x ∈ expandOrbits p t ↔ Quotient.mk (SameCycle.setoid p) x ∈ t := by
  classical simp [expandOrbits]

/-- **Faces of the fixed-locus complex are collections of whole vertex orbits.**
A nonempty collection of cycles of a vertex permutation forms a face when the union of
its cycles is a face of the original complex. In particular an orbit need not itself
span a face and may then occur in no simplex.

Source: Derived here for the fixed-locus problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.C, Exercise 4, printed p. 184. -/
def orbitComplex : PreAbstractSimplicialComplex (Quotient (SameCycle.setoid p)) where
  faces := {t | expandOrbits p t ∈ K}
  isRelLowerSet_faces := by
    intro t ht; change expandOrbits p t ∈ K at ht
    obtain ⟨hne,down⟩ := K.isRelLowerSet_faces ht
    refine ⟨?_, fun u hu hn => down ?_ ?_⟩
    · obtain ⟨i,hi⟩ := hne; exact ⟨_,(mem_expandOrbits p).mp hi⟩
    · intro i hi; exact (mem_expandOrbits p).mpr (hu ((mem_expandOrbits p).mp hi))
    · obtain ⟨b,hb⟩ := hn; obtain ⟨i,rfl⟩ := Quotient.exists_rep b
      exact ⟨i,(mem_expandOrbits p).mpr hb⟩

lemma mem_orbitComplex {t : Finset (Quotient (SameCycle.setoid p))} :
    t ∈ orbitComplex K p ↔ expandOrbits p t ∈ K := Iff.rfl

omit [Fintype V] in
private lemma map_support (x : StdSimplex ℝ V) : (x.map p).weights.support =
    x.weights.support.map p.toEmbedding := by
  classical
  rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg x.nonneg p, Finset.map_eq_image]
  rfl

/- The induced affine map on the barycentric realization of a simplicial permutation. -/
def permutePoints (hp : ∀ s : Finset V, s.map p.toEmbedding ∈ K ↔ s ∈ K) :
    C(K.barycentricCarrier, K.barycentricCarrier) := by
  have h (x : K.barycentricCarrier) : x.val.map p ∈ K.barycentricCarrier := by
    change (x.val.map p).weights.support ∈ K; rw [map_support]; exact (hp _).mpr x.2
  exact ⟨fun x => ⟨x.val.map p, h x⟩,
    ((StdSimplex.continuous_map ℝ p).comp continuous_subtype_val).subtype_mk h⟩

omit [Fintype V] in
@[simp] lemma permutePoints_val (hp : ∀ s : Finset V, s.map p.toEmbedding ∈ K ↔ s ∈ K)
    (x : K.barycentricCarrier) : (K.permutePoints p hp x).val = x.val.map p := by rfl

section Partition
variable {W : Type*} (q : V → W) (hq : Surjective q)

open Classical in
private def fiber (b : W) := Finset.univ.filter (fun v => q v = b)
include hq in
private lemma card_pos (b : W) : 0 < (fiber q b).card := by
  classical
  obtain ⟨v,rfl⟩ := hq b
  exact Finset.card_pos.mpr ⟨v, by simp [fiber]⟩

open Classical in
private lemma aggregate (w : StdSimplex ℝ V) (b : W) :
    (w.map q).weights b = ∑ i ∈ fiber q b, w.weights i := by
  rw [StdSimplex.weights_map, Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp [fiber, Finset.sum_filter, Finsupp.single_apply]

private def distribute (w : StdSimplex ℝ W) : StdSimplex ℝ V := by
  classical
  let c (i : V) := w.weights (q i) / (fiber q (q i)).card
  refine ⟨Finsupp.equivFunOnFinite.symm c,
    fun i => div_nonneg (w.weights_nonneg _) (by positivity), ?_⟩
  have : Finite W := Finite.of_surjective q hq; let _ := Fintype.ofFinite W
  rw [Finsupp.sum_fintype _ _ (by simp)]; change ∑ i, c i = 1
  rw [← Finset.sum_fiberwise Finset.univ q c, ← w.total_of_fintype]
  apply Finset.sum_congr rfl; intro b _
  have h (i : V) (hi : i ∈ fiber q b) : c i = w.weights b / (fiber q b).card := by
    have e : q i = b := (Finset.mem_filter.mp hi).2; simp [c,e]
  change ∑ i ∈ fiber q b, c i = _
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  field_simp [Nat.ne_of_gt (card_pos q hq b)]

private lemma split_apply (w : StdSimplex ℝ W) (i : V) :
    (distribute q hq w).weights i = w.weights (q i) / (fiber q (q i)).card := rfl

private lemma split_support (w : StdSimplex ℝ W) (i : V) :
    i ∈ (distribute q hq w).weights.support ↔ q i ∈ w.weights.support := by
  simp [Finsupp.mem_support_iff, split_apply, Nat.ne_of_gt (card_pos q hq (q i))]

private lemma aggregate_split (w : StdSimplex ℝ W) : (distribute q hq w).map q = w := by
  classical
  ext b; rw [aggregate]
  have h i (hi : i ∈ fiber q b) :
      (distribute q hq w).weights i = w.weights b / (fiber q b).card := by
    rw [split_apply, (Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  field_simp [Nat.ne_of_gt (card_pos q hq b)]

private lemma split_aggregate (w : StdSimplex ℝ V)
    (hw : ∀ i j, q i = q j → w.weights i = w.weights j) :
    distribute q hq (w.map q) = w := by
  classical
  ext i; rw [split_apply, aggregate]
  have e j (hj : j ∈ fiber q (q i)) := hw j i (Finset.mem_filter.mp hj).2
  rw [Finset.sum_congr rfl e,
    Finset.sum_const, nsmul_eq_mul]; field_simp [Nat.ne_of_gt (card_pos q hq (q i))]

private lemma continuous_split : Continuous (distribute q hq) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ V).continuous_iff.mpr
  exact continuous_pi fun i => (StdSimplex.continuous_weights_apply ℝ (q i)).div_const _
end Partition

omit [Fintype V] in
private lemma map_fixed (w : StdSimplex ℝ V) :
    w.map p = w ↔ ∀ i, w.weights (p i) = w.weights i := by
  constructor
  · intro h i
    exact (congrArg (fun s : StdSimplex ℝ V => s.weights (p i)) h).symm.trans
      (Finsupp.mapDomain_apply_of_injective p.injective _ _)
  · intro h; ext i; obtain ⟨j,rfl⟩ := p.surjective i
    rw [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective p.injective, h]

omit [Fintype V] in
private lemma same_weight [Finite V] (w : StdSimplex ℝ V) (hw : w.map p = w)
    {i j : V} (h : p.SameCycle i j) :
    w.weights i = w.weights j := by
  obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
  clear h
  have he := (map_fixed p w).mp hw
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, he, ← ih]

/-- **Orbit barycentres triangulate the whole fixed set of a simplicial vertex permutation.**
In the standard realization of a finite simplicial complex, the fixed points of a vertex
permutation preserving the faces are homeomorphic to the realization of the orbit complex.
The forward map sums the barycentric weights in each orbit. Its inverse divides
each orbit weight equally among its vertices.
There is no assumption that a setwise-fixed face has its vertices individually fixed.

Source: Derived here for the fixed-set part of the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.C, Exercise 4, printed p. 184. -/
def fixedRealization (hp : ∀ s : Finset V, s.map p.toEmbedding ∈ K ↔ s ∈ K) :
    Function.fixedPoints (K.permutePoints p hp) ≃ₜ (K.orbitComplex p).barycentricCarrier := by
  let q := Quotient.mk (SameCycle.setoid p)
  have hq : Surjective q := Quotient.mk_surjective
  have eq (i : V) : q (p i) = q i := Quotient.sound (sameCycle_apply_left.mpr SameCycle.rfl)
  let a (x : Function.fixedPoints (K.permutePoints p hp)) := x.val.val.map q
  have ha (x) : a x ∈ (K.orbitComplex p).barycentricCarrier := by
    have hw : x.val.val.map p = x.val.val := congrArg Subtype.val x.2
    have e := split_aggregate q hq x.val.val (fun i j h => same_weight p _ hw (Quotient.exact h))
    have hs : expandOrbits p (a x).weights.support = x.val.val.weights.support := by
      ext i; rw [mem_expandOrbits]; exact (split_support q hq (a x) i).symm.trans (e ▸ Iff.rfl)
    change expandOrbits p _ ∈ K; rw [hs]; exact x.val.2
  let b (y : (K.orbitComplex p).barycentricCarrier) := distribute q hq y.val
  have hb (y) : (b y).weights.support ∈ K := by
    have e : (b y).weights.support = expandOrbits p y.val.weights.support := by
      ext i; rw [mem_expandOrbits]; exact split_support q hq y.val i
    rw [e]; exact y.2
  have hfix (y) : (⟨b y,hb y⟩ : K.barycentricCarrier) ∈
      Function.fixedPoints (K.permutePoints p hp) := by
    apply Subtype.ext; apply (map_fixed p _).mpr; intro i; simp only [b, split_apply, eq]
  exact { toFun := fun x => ⟨a x,ha x⟩, invFun := fun y => ⟨⟨b y,hb y⟩,hfix y⟩
          left_inv := fun x => Subtype.ext (Subtype.ext (split_aggregate q hq _ (fun _ _ e =>
            same_weight p _ (congrArg Subtype.val x.2) (Quotient.exact e))))
          right_inv := fun y => Subtype.ext (aggregate_split q hq y.val)
          continuous_toFun := ((StdSimplex.continuous_map ℝ q).comp
            (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
          continuous_invFun :=
            (((continuous_split q hq).comp continuous_subtype_val).subtype_mk _).subtype_mk _ }

open Classical in
lemma fixedRealization_weight (hp : ∀ s : Finset V, s.map p.toEmbedding ∈ K ↔ s ∈ K)
    (x : Function.fixedPoints (K.permutePoints p hp)) (b : Quotient (SameCycle.setoid p)) :
    ((fixedRealization K p hp x).val).weights b =
      ∑ v : V with Quotient.mk (SameCycle.setoid p) v = b, x.val.val.weights v :=
  by
    refine (aggregate (Quotient.mk (SameCycle.setoid p)) x.val.val b).trans ?_
    apply Finset.sum_congr _ (fun _ _ => rfl); ext i; simp [fiber]

open Classical in
lemma fixedRealization_symm_weight (hp : ∀ s : Finset V, s.map p.toEmbedding ∈ K ↔ s ∈ K)
    (y : (K.orbitComplex p).barycentricCarrier) (v : V) :
    (((fixedRealization K p hp).symm y).val.val).weights v =
      y.val.weights (Quotient.mk (SameCycle.setoid p) v) /
        (Finset.univ.filter (p.SameCycle v)).card := by
  let q := Quotient.mk (SameCycle.setoid p)
  have e : fiber q (q v) = Finset.univ.filter (p.SameCycle v) := by
    ext i; simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Quotient.eq.trans sameCycle_comm
  exact (split_apply q Quotient.mk_surjective y.val v).trans (by rw [e])

/-- **A transitive vertex permutation fixes only the full simplex barycentre.**
When a permutation has just one orbit on a nonempty finite vertex set, its affine action
on the full simplex fixes exactly the barycentre. A subcomplex not containing the full
face has no such point: the barycentre has positive weight at every vertex.

Source: Derived here for the fixed-locus problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.C, Exercise 4, printed p. 184. -/
theorem fixed_of_transitive [Nonempty V] (h : ∀ i j, p.SameCycle i j) (w : StdSimplex ℝ V) :
    (w.map p = w ↔ w = StdSimplex.barycenter) ∧
      ((StdSimplex.barycenter (K := ℝ) (M := V)) ∈ K.barycentricCarrier ↔ Finset.univ ∈ K) := by
  classical
  constructor
  · constructor
    · intro hw; ext v; rw [StdSimplex.weights_barycenter_apply]
      have e := w.total_of_fintype
      rw [Finset.sum_congr rfl (fun i _ => same_weight p w hw (h i v)),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
      apply eq_inv_of_mul_eq_one_left; simpa only [mul_comm] using e
    · rintro rfl; exact (map_fixed p _).mpr (fun _ => by simp [StdSimplex.weights_barycenter_apply])
  · have e : (StdSimplex.barycenter (K := ℝ) (M := V)).weights.support = Finset.univ := by
      ext i; simp [Finsupp.mem_support_iff, StdSimplex.weights_barycenter_apply]
    change _ ∈ K ↔ _; rw [e]

end PreAbstractSimplicialComplex
