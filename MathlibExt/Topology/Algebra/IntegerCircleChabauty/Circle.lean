/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.IntegerCircleChabauty.Integers
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Marking the finite roots and the full circle
-/

public noncomputable section

open Set Function Filter Topology
open scoped OnePoint Topology
namespace Topology.IntegerCircleChabauty

local notation "L" => OnePoint ℕ
open MathlibExt.Topology.ChabautySpaceConnectedRealSubgroupKourovka8Problem61Wanted
local notation "S(" A ")" =>
  {H : Subgroup (Multiplicative A) // IsClosed (H : Set (Multiplicative A))}
attribute [local instance] chabautyTopology

abbrev roots (n : ℕ) : S(UnitAddCircle) := wrap (nsmulAddMonoidHom n : UnitAddCircle →+ _).ker
  (isClosed_singleton.preimage (show Continuous (fun x : UnitAddCircle => n • x) by fun_prop))

lemma rmem (n : ℕ) (x : UnitAddCircle) : x ∈ group (roots n) ↔ n • x = 0 := Iff.rfl

lemma roots_grid {n : ℕ} (hn : 0 < n) :
    group (roots n) = AddSubgroup.zmultiples (((1 : ℝ)/n : ℝ) : UnitAddCircle) := by
  apply le_antisymm
  · intro x hx; obtain ⟨m, _, eq⟩ := (AddCircle.nsmul_eq_zero_iff hn).mp ((rmem n x).mp hx)
    apply AddSubgroup.mem_zmultiples_iff.mpr; use (m : ℤ)
    rw [← eq, ← AddCircle.coe_zsmul]; congr 1; simp [zsmul_eq_mul, div_eq_mul_inv, mul_comm]
  · apply AddSubgroup.zmultiples_le.mpr; apply (rmem ..).mpr
    apply (addOrderOf_dvd_iff_nsmul_eq_zero).mp
    rw [AddCircle.addOrderOf_period_div (p := (1 : ℝ)) hn]

lemma size_roots {n : ℕ} (h : 0 < n) : Nat.card (group (roots n)) = n := by
  rw [roots_grid h, Nat.card_zmultiples, AddCircle.addOrderOf_period_div (p := (1 : ℝ)) h]

lemma circle_labels : Bijective roots := by
  have card (n : ℕ) : Nat.card (group (roots n)) = n := by
    cases n with
    | zero =>
      have e : group (roots 0) = ⊤ := top_unique (fun x _ => by apply (rmem ..).mpr; simp)
      rw [e]; simp
    | succ n => exact size_roots (by omega)
  constructor
  · intro a b e; rw [← card a, ← card b, e]
  · intro H; by_cases dense : Dense (group H : Set UnitAddCircle)
    · refine ⟨0, ext_group (SetLike.coe_injective ?_)⟩
      have e := (show IsClosed (group H : Set UnitAddCircle) from H.property).closure_eq.symm.trans
        dense.closure_eq
      rw [e]; ext x; simp
    · rw [AddCircle.dense_addSubgroup_iff_ne_zmultiples] at dense; push Not at dense
      obtain ⟨x, ne, eq⟩ := dense; let n := addOrderOf x; have hn : 0 < n := Nat.pos_of_ne_zero ne
      refine ⟨n, ext_group (Eq.symm ?_)⟩; rw [eq]
      have : Finite (group (roots n)) := Nat.finite_of_card_ne_zero ((size_roots hn).trans_ne ne)
      apply AddSubgroup.eq_of_le_of_card_ge
      · exact AddSubgroup.zmultiples_le.mpr ((rmem ..).mpr (addOrderOf_nsmul_eq_zero x))
      · rw [size_roots hn, Nat.card_zmultiples]

lemma circle_escape : Tendsto (fun n : ℕ => roots (n+1)) atTop (𝓝 (roots 0)) := by
  apply cursor_limit.mpr; constructor
  · intro K _ miss; exact Eventually.of_forall fun n => Set.disjoint_left.mpr fun x _ hx =>
      Set.disjoint_left.mp miss ((rmem ..).mpr (zero_nsmul _)) hx
  · intro U op ⟨x, _, inU⟩; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    have openV := op.preimage (AddCircle.continuous_mk' (1 : ℝ))
    obtain ⟨ε, ep, sub⟩ := Metric.mem_nhds_iff.mp (openV.mem_nhds inU)
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) (gt_mem_nhds ep)] with n small
    let d : ℝ := 1/((n : ℝ)+1); have pos : 0 < d := by dsimp [d]; positivity
    let k : ℤ := ⌊t/d⌋
    refine ⟨(((k : ℝ)*d : ℝ) : UnitAddCircle), ?_, sub ?_⟩
    · rw [roots_grid (Nat.succ_pos n)]; apply AddSubgroup.mem_zmultiples_iff.mpr
      use k; rw [← AddCircle.coe_zsmul]; congr 1; simp [d, zsmul_eq_mul]
    · rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (Int.sub_floor_div_mul_nonneg t pos)]
      exact (Int.sub_floor_div_mul_lt t pos).trans small

@[expose]
def circleChart : L ≃ₜ S(UnitAddCircle) := by
  letI := hausdorff (A := UnitAddCircle)
  let e : L ≃ S(UnitAddCircle) := label.symm.trans (Equiv.ofBijective roots circle_labels)
  apply Continuous.homeoOfEquivCompactToT2 (f := e)
  exact (OnePoint.continuous_iff_from_nat _).mpr circle_escape

lemma circle_read (n : ℕ) : circleChart (label n) = roots n :=
  congrArg roots (label.symm_apply_apply n)

/-- **The closed subgroups of the circle form a marked convergent sequence.**
The one-point compactification of the positive labels is homeomorphic to the Chabauty space
of closed subgroups of the additive circle. Label $n>0$ goes to the points killed by $n$;
the extra point, coded by zero, goes to the full circle.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′3x, 28.Qx, printed p. 153, only for the identification of $\mathbb R/\mathbb Z$ with the
multiplicative unit circle. The statement, written for $\mathbb R/\mathbb Z$, is derived here. -/
theorem circle_model : ∃ e : L ≃ₜ S(UnitAddCircle), ∀ n, e (label n) = roots n :=
  ⟨circleChart, circle_read⟩

end Topology.IntegerCircleChabauty
