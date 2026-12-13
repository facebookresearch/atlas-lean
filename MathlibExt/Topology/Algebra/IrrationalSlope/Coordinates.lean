/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Instances.ZMultiples
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
# The marked integer coordinates of an irrational-slope real subgroup
-/

public noncomputable section
open Set Function Topology
namespace Topology.IrrationalSlope

@[expose]
def value (a : ℝ) : ℤ × ℤ →+ ℝ where
  toFun u := u.1 + u.2*a
  map_zero' := by simp
  map_add' u v := by dsimp; push_cast; ring

@[expose]
def groupAt (a : ℝ) := (value a).range

lemma value_read (a : ℝ) (i j : ℤ) : value a (i,j) = i+j*a := rfl

lemma injective_value {a : ℝ} (ha : Irrational a) : Injective (value a) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨i,j⟩ h; change (i : ℝ) + j*a = 0 at h
  have hj : j = 0 := by
    by_contra n; apply (irrational_iff_ne_rational a).mp ha (-i) j n
    apply (eq_div_iff (Int.cast_ne_zero.mpr n)).mpr; push_cast; linarith
  subst j; simp at h; simp [h]

@[expose]
def coordinates {a : ℝ} (ha : Irrational a) : ℤ × ℤ ≃+ groupAt a :=
  AddMonoidHom.ofInjective (injective_value ha)

lemma coe_coordinates {a : ℝ} (ha : Irrational a) (i j : ℤ) :
    ((coordinates ha (i,j) : groupAt a) : ℝ) = i+j*a := rfl

lemma generated (a : ℝ) : groupAt a = AddSubgroup.closure {a,1} := by
  apply le_antisymm
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    have g : a ∈ AddSubgroup.closure ({a,1} : Set ℝ) := AddSubgroup.subset_closure (Or.inl rfl)
    have u : (1:ℝ) ∈ AddSubgroup.closure ({a,1} : Set ℝ) := AddSubgroup.subset_closure (Or.inr rfl)
    simpa [value_read,zsmul_eq_mul] using AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ u i)
      (AddSubgroup.zsmul_mem _ g j)
  · rw [AddSubgroup.closure_le]
    exact pair_subset (show a ∈ groupAt a from ⟨(0,1),by simp [value_read]⟩)
      (show 1 ∈ groupAt a from ⟨(1,0),by simp [value_read]⟩)

lemma dense_group {a : ℝ} (ha : Irrational a) : Dense (groupAt a : Set ℝ) := by
  rw [generated,dense_addSubgroupClosure_pair_iff]; simpa using ha

/-- **Two closed discrete cyclic summands can have a dense sum in the real line.**
For irrational $a$, the subgroup $H_a=\mathbb Z+a\mathbb Z$ of the real line is dense and
every element has a unique pair of integer coefficients. Both cyclic summands are closed and
discrete in the real line and hence in the subgroup with its induced topology.

Source: Derived here for the counterexample requested in the direct-product problem posed as
an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28, Problem 28.23x, printed p. 154. The exercise does not prescribe this subgroup. -/
theorem marked_dense {a : ℝ} (ha : Irrational a) : Dense (groupAt a : Set ℝ) ∧
    Bijective (coordinates ha) ∧ ∀ t ∈ ({1,a} : Set ℝ),
      IsClosed (AddSubgroup.zmultiples t : Set ℝ) ∧
      DiscreteTopology (AddSubgroup.zmultiples t) := by
  refine ⟨dense_group ha,(coordinates ha).bijective,?_⟩
  intro t _; exact ⟨AddSubgroup.isClosed_of_discreteTopology,inferInstance⟩

end Topology.IrrationalSlope
