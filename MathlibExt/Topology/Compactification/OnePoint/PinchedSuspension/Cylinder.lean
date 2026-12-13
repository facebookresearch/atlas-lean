/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.OnePoint.PartialProperMap
public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Topology.UnitInterval
public import Mathlib.Order.Interval.Set.IsoIoo
public import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic

/-!
# Compactifying the open part of a cylinder
-/

public noncomputable section
open Set Topology OnePoint
open scoped unitInterval
namespace PinchedSuspension

private def affine : Ioo (-1 : ℝ) 1 ≃ₜ Ioo (0 : ℝ) 1 where
  toFun x := ⟨(x.val + 1) / 2, by obtain ⟨h,k⟩ := x.property; constructor <;> linarith⟩
  invFun x := ⟨2 * x.val - 1, by obtain ⟨h,k⟩ := x.property; constructor <;> linarith⟩
  left_inv x := Subtype.ext (by dsimp; ring)
  right_inv x := Subtype.ext (by dsimp; ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def realHeight : ℝ ≃ₜ Ioo (0 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph.trans affine

@[expose]
def time (t : Ioo (0 : ℝ) 1) : I := ⟨t.val,t.2.1.le,t.2.2.le⟩

variable (K : Type*) [TopologicalSpace K]
@[expose]
def inside : Set (K × I) := {w | w.2.val ∈ Ioo (0 : ℝ) 1}
lemma open_inside : IsOpen (inside K) :=
  isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)
omit [TopologicalSpace K] in
lemma outside (z : K × I) : z ∉ inside K ↔ z.2 = 0 ∨ z.2 = 1 := by
  change ¬(0 < z.2.val ∧ z.2.val < 1) ↔ _
  constructor
  · intro h; rcases eq_or_lt_of_le z.2.property.1 with e | e
    · exact Or.inl (Subtype.ext e.symm)
    · exact Or.inr (Subtype.ext (le_antisymm z.2.property.2 (not_lt.mp fun ht => h ⟨e,ht⟩)))
  · rintro (h | h) <;> rw [h] <;> norm_num

private def band : inside K ≃ₜ K × Ioo (0 : ℝ) 1 where
  toFun z := (z.val.1, ⟨z.val.2.val, z.property⟩)
  invFun z := ⟨(z.1,time z.2),z.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by unfold time; fun_prop

variable [T2Space K]
private def chart : C(inside K, K × Ioo (0 : ℝ) 1) := ⟨band K, (band K).continuous⟩

def cap : C(K × I, OnePoint (K × Ioo (0 : ℝ) 1)) :=
  let e := PointedOnePointMap.ofOpenProperMap (inside K) (open_inside K) (chart K)
    (band K).isProperMap
  e.extension.comp ⟨(↑), OnePoint.continuous_coe⟩

private lemma cap_on (z : K × I) (h : z ∈ inside K) : cap K z = ↑(band K ⟨z,h⟩) :=
  PointedOnePointMap.ofOpenProperMap_extension_coe (inside K) (open_inside K) (chart K)
    (band K).isProperMap ⟨z,h⟩
lemma cap_finite (x : K) (t : Ioo (0 : ℝ) 1) : cap K (x,time t) = ↑(x,t) :=
  cap_on K (x,time t) t.property
lemma cap_end {z : K × I} (h : z.2 = 0 ∨ z.2 = 1) : cap K z = ∞ :=
  PointedOnePointMap.ofOpenProperMap_extension_of_notMem (inside K) (open_inside K) (chart K)
    (band K).isProperMap z ((outside K z).mpr h)

lemma cap_ker (z w : K × I) : cap K z = cap K w ↔ z = w ∨
    (z.2 = 0 ∨ z.2 = 1) ∧ (w.2 = 0 ∨ w.2 = 1) := by
  by_cases hz : z ∈ inside K <;> by_cases hw : w ∈ inside K
  · rw [cap_on K z hz, cap_on K w hw, OnePoint.coe_eq_coe, (band K).injective.eq_iff,
      Subtype.ext_iff, ← outside, ← outside]; simp [hz]
  · rw [cap_on K z hz, cap_end K ((outside K w).mp hw), ← outside, ← outside]
    simp [hz, ne_of_mem_of_not_mem hz hw]
  · rw [cap_end K ((outside K z).mp hz), cap_on K w hw, ← outside, ← outside]
    simp [hw, (ne_of_mem_of_not_mem hw hz).symm]
  · rw [cap_end K ((outside K z).mp hz), cap_end K ((outside K w).mp hw), ← outside, ← outside]
    simp [hz,hw]

/-- **Compact cylinders compactify their interiors by one common end face class.**
For a nonempty compact Hausdorff space $K$, the map from $K\times[0,1]$ to the one-point
compactification of $K\times(0,1)$ that preserves interior coordinates and sends both ends to
infinity is a quotient map.

Source: Derived here for the compactifications posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.5x(1, 3), printed p. 102. -/
lemma cap_quotient [CompactSpace K] [Nonempty K] : IsQuotientMap (cap K) := by
  have : LocallyCompactSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyCompactSpace
  apply IsQuotientMap.of_surjective_continuous _ (cap K).continuous
  intro y; induction y using OnePoint.rec with
  | infty => exact ⟨(Classical.arbitrary K,0),cap_end K (Or.inl rfl)⟩
  | coe z => exact ⟨(z.1,time z.2),cap_finite K z.1 z.2⟩

end PinchedSuspension
