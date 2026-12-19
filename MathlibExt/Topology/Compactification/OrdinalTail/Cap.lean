/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Ordinal.Topology
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Order.SuccPred
import Mathlib.Tactic

/-!
# The endpoint of an ordinal segment
-/

public noncomputable section

open Set Function Filter Ordinal Order Topology Cardinal
open scoped Topology Cardinal Ordinal
namespace Topology.OrdinalTail

universe u v w
variable {o : Ordinal.{u}}

abbrev inc : Iio o → Iic o := inclusion Iio_subset_Iic_self
abbrev tip (o : Ordinal) : Iic o := ⟨o, mem_Iic.mpr le_rfl⟩

lemma inc_cont : Continuous (inc (o := o)) := continuous_inclusion Iio_subset_Iic_self

lemma approach (lim : IsSuccLimit o) : Tendsto (@inc o) atTop (𝓝 (tip o)) :=
  tendsto_subtype_rng.mpr <| SupConvergenceClass.tendsto_coe_atTop_isLUB _ _
    lim.isSuccPrelimit.isLUB_Iio

lemma dense_inc (lim : IsSuccLimit o) : DenseRange (@inc o) := by
  have : Nonempty (Iio o) := ⟨⟨0, lim.pos⟩⟩
  intro x; rcases lt_or_eq_of_le (mem_Iic.mp x.property) with lt | eq
  · exact subset_closure ⟨⟨x.val, lt⟩, Subtype.ext rfl⟩
  · have e : x = tip o := Subtype.ext eq; rw [e]
    exact mem_closure_of_tendsto (approach lim) (Eventually.of_forall fun i => mem_range_self i)

/-- **The open ordinal segment is dense up to its limit endpoint.**
For a nonzero limit ordinal, the inclusion of the segment below it into the closed segment
has dense image and tends to the endpoint along the upper-tail filter.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19′2x, 19.Kx, printed p. 102, for context on compactifications only.
The ordinal statement here is derived. -/
theorem endpoint (lim : IsSuccLimit o) : DenseRange (@inc o) ∧ Tendsto (@inc o) atTop (𝓝 (tip o)) :=
  ⟨dense_inc lim, approach lim⟩

abbrev clamp (a : Iio o) (x : Iic o) : Iio o :=
  ⟨min x.val a.val, mem_Iio.mpr ((min_le_right ..).trans_lt (mem_Iio.mp a.property))⟩
lemma clamp_cont (a : Iio o) : Continuous (clamp a) :=
  (continuous_subtype_val.min continuous_const).subtype_mk _

end Topology.OrdinalTail
