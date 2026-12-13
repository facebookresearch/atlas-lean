/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.IrrationalSlope.Generators
public import MathlibExt.GroupTheory.InternalDirectProduct
import Mathlib.Tactic

/-!
# The internal product and its discontinuous inverse
-/

public noncomputable section
open Function Set Topology
open scoped Pointwise
namespace Topology.IrrationalSlope

theorem internal_product {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (H K : Subgroup G) (cover : (H : Set G) * (K : Set G) = univ) (sep : Disjoint H K)
    (hn : H.Normal) (kn : K.Normal) : ∃ e : H × K ≃* G, Continuous e ∧
      ∀ u : H × K, e u = (u.1 : G) * (u.2 : G) := by
  obtain ⟨e,h⟩ := (MathlibExt.GroupTheory.InternalDirectProduct.exists_mulEquiv_prod_iff H K).mpr
    ⟨cover,sep,hn,kn⟩
  refine ⟨e,?_,fun u => h u.1 u.2⟩
  have eq : (e : H × K → G) = fun u => (u.1 : G) * (u.2 : G) := funext fun u => h u.1 u.2
  rw [eq]; exact (continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)

@[expose]
def leg (a t : ℝ) : AddSubgroup (groupAt a) := (AddSubgroup.zmultiples t).comap (groupAt a).subtype

lemma closed_leg (a t : ℝ) : IsClosed (leg a t : Set (groupAt a)) :=
  (AddSubgroup.isClosed_of_discreteTopology (U := AddSubgroup.zmultiples t)).preimage
    continuous_subtype_val

lemma discrete_leg (a t : ℝ) : DiscreteTopology (leg a t) := by
  let f (x : leg a t) : AddSubgroup.zmultiples t := ⟨x.val.val,x.property⟩
  have inj : Injective f := fun _ _ h => Subtype.ext (Subtype.ext
    (congrArg (fun z : AddSubgroup.zmultiples t => z.val) h))
  exact DiscreteTopology.of_continuous_injective
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun x : leg a t => x.property)) inj

private def axisMap {a t : ℝ} (ht : t ∈ groupAt a) : ℤ →+ leg a t where
  toFun k := ⟨⟨k • t,(groupAt a).zsmul_mem ht k⟩,AddSubgroup.mem_zmultiples_iff.mpr ⟨k,rfl⟩⟩
  map_zero' := Subtype.ext (Subtype.ext (zero_zsmul t))
  map_add' k l := Subtype.ext (Subtype.ext (add_zsmul t k l))

private def axisEquiv {a t : ℝ} (ht : t ∈ groupAt a) (ne : t ≠ 0) : ℤ ≃+ leg a t :=
  AddEquiv.ofBijective (axisMap ht) ⟨fun i j e => by
    have h := congrArg (fun x : leg a t => x.val.val) e
    change i • t = j • t at h; simp only [zsmul_eq_mul] at h
    exact_mod_cast mul_right_cancel₀ ne h,by
    intro x; obtain ⟨k,h⟩ := AddSubgroup.mem_zmultiples_iff.mp x.property
    exact ⟨k,Subtype.ext (Subtype.ext h)⟩⟩

private lemma one_mem (a : ℝ) : (1 : ℝ) ∈ groupAt a := ⟨(1,0),by simp [value_read]⟩
private lemma slope_mem (a : ℝ) : a ∈ groupAt a := ⟨(0,1),by simp [value_read]⟩

private def axes {a : ℝ} (ha : Irrational a) : ℤ × ℤ ≃+ leg a 1 × leg a a :=
  (axisEquiv (one_mem a) one_ne_zero).prodCongr (axisEquiv (slope_mem a) ha.ne_zero)

/-- **Addition of two closed discrete cyclic subgroups may have a discontinuous inverse.**
For irrational $a$, inside $H_a=\mathbb Z+a\mathbb Z\subset\mathbb R$ the subgroups
$\mathbb Z$ and $a\mathbb Z$ are closed and discrete. Addition gives a continuous additive
bijection from their product to $H_a$ with its subspace topology, but its inverse is not continuous.

Source: Giving such a counterexample is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28, Problem 28.23x, printed p. 154. This family of examples is derived here. -/
theorem bad_product {a : ℝ} (ha : Irrational a) : ∃ e : leg a 1 × leg a a ≃+ groupAt a,
    (∀ u : leg a 1 × leg a a, e u = u.1.val + u.2.val) ∧ Continuous e ∧ ¬ Continuous e.symm := by
  let e := (axes ha).symm.trans (coordinates ha)
  have read (u : leg a 1 × leg a a) : e u = u.1.val + u.2.val := by
    obtain ⟨⟨i,j⟩,rfl⟩ := (axes ha).surjective u
    change coordinates ha ((axes ha).symm ((axes ha) (i,j))) = _
    rw [AddEquiv.symm_apply_apply]; apply Subtype.ext
    change (i : ℝ)+j*a = i • (1:ℝ) + j • a; simp [zsmul_eq_mul]
  let _ := discrete_leg a 1; let _ := discrete_leg a a
  refine ⟨e,read,continuous_of_discreteTopology,fun h => nondiscrete ha ?_⟩
  exact DiscreteTopology.of_continuous_injective h e.symm.injective

lemma complementary {a : ℝ} (ha : Irrational a) : (leg a 1).IsComplement' (leg a a) := by
  obtain ⟨e,h,_,_⟩ := bad_product ha
  change Bijective (fun u : leg a 1 × leg a a => u.1.val+u.2.val)
  rw [← funext h]; exact e.bijective

lemma cyclic_legs {a : ℝ} (ha : Irrational a) :
    Nonempty (ContinuousAddEquiv ℤ (leg a 1)) ∧ Nonempty (ContinuousAddEquiv ℤ (leg a a)) := by
  let _ := discrete_leg a 1; let _ := discrete_leg a a
  constructor
  · exact ⟨{ (axisEquiv (one_mem a) one_ne_zero) with
             continuous_toFun := continuous_of_discreteTopology
             continuous_invFun := continuous_of_discreteTopology }⟩
  · exact ⟨{ (axisEquiv (slope_mem a) ha.ne_zero) with
             continuous_toFun := continuous_of_discreteTopology
             continuous_invFun := continuous_of_discreteTopology }⟩

end Topology.IrrationalSlope
