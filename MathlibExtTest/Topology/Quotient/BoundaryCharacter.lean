/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Quotient.BoundaryCharacter
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic

/-! # Collapsing noncompact sets in incomplete metric spaces -/

open Set Filter Topology Metric ClosedCollapse
namespace ClosedCollapseTest
noncomputable section

-- In the punctured real line the positive component has empty frontier and can be collapsed
-- without losing second countability. No positive uniform tube around this fiber fits inside
-- the fiber's own open neighborhood, however.
example : let D := ({0} : Set ℝ)ᶜ
    let A := {x : D | 0 < x.val}
    SecondCountableTopology (Quotient (rel A)) ∧ ∀ ε : ℝ, 0 < ε → ¬ thickening ε A ⊆ A := by
  intro D A
  have op : IsOpen A := isOpen_lt continuous_const continuous_subtype_val
  have cl : IsClosed A := by
    have e : A = (Subtype.val : D → ℝ) ⁻¹' Ici 0 := by
      ext x; change 0 < x.val ↔ 0 ≤ x.val
      exact ⟨le_of_lt, fun h => h.lt_of_ne (Ne.symm (show x.val ≠ 0 from x.property))⟩
    rw [e]; exact isClosed_Ici.preimage continuous_subtype_val
  have hc : IsCompact (frontier A) := by
    rw [isClopen_iff_frontier_eq_empty.mp ⟨cl, op⟩]; exact isCompact_empty
  have h1 : A.Nonempty := ⟨⟨1, one_ne_zero⟩, (zero_lt_one : (0 : ℝ) < 1)⟩
  refine ⟨(secondCountable_iff isQuotientMap_quotient_mk' cl h1 (mk_eq A)).mpr hc, ?_⟩
  intro ε pos sub
  let x : D := ⟨-ε / 4, by change -ε / 4 ≠ 0; linarith⟩
  let y : D := ⟨ε / 4, by change ε / 4 ≠ 0; positivity⟩
  have hy : y ∈ A := by change 0 < ε / 4; positivity
  have hd : dist x y < ε := by
    change |(-ε / 4) - ε / 4| < ε; rw [abs_of_neg (by linarith)]; linarith
  have hx := sub (mem_thickening_iff.mpr ⟨y, hy, hd⟩)
  change 0 < -ε / 4 at hx; linarith

-- A bounded closed frontier in (0,∞) is not necessarily compact: the reciprocal points
-- converge to a missing endpoint. The quotient therefore need not even be first countable.
private def seq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

example : let D := Ioi (0 : ℝ)
    let A := (Subtype.val : D → ℝ) ⁻¹' range seq
    IsClosed A ∧ Bornology.IsBounded (frontier A) ∧
      ¬ (𝓝 (Quotient.mk (rel A) (⟨1, zero_lt_one⟩ : D))).IsCountablyGenerated := by
  intro D A
  have hpos (n : ℕ) : 0 < seq n := by unfold seq; positivity
  have lim : Tendsto seq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs : IsClosed (insert 0 (range seq)) := lim.isCompact_insert_range.isClosed
  have e : A = (Subtype.val : D → ℝ) ⁻¹' insert 0 (range seq) := by
    ext x; exact ⟨Or.inr, fun h => h.elim (fun hx => (x.property.ne' hx).elim) id⟩
  have cl : IsClosed A := e ▸ hs.preimage continuous_subtype_val
  have hd : Dense Aᶜ := ((countable_range seq).dense_compl ℝ).preimage
    (isOpen_Ioi (a := (0 : ℝ))).isOpenEmbedding_subtypeVal.isOpenMap
  have fr : frontier A = A := by
    rw [frontier, cl.closure_eq, interior_eq_empty_iff_dense_compl.mpr hd, sdiff_empty]
  rw [fr]; refine ⟨cl, ?_, ?_⟩
  · apply (isBounded_iff_subset_ball (⟨1, zero_lt_one⟩ : D)).mpr
    refine ⟨2, fun x hx => ?_⟩; obtain ⟨n, hn⟩ := hx
    change |x.val - 1| < 2; rw [← hn]; have h1 : seq n ≤ 1 := by
      unfold seq; apply (div_le_one (by positivity)).mpr; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [abs_of_nonpos (by linarith)]; linarith [hpos n]
  · intro h
    have ha : (⟨1, zero_lt_one⟩ : D) ∈ A := ⟨0, by norm_num [seq]⟩
    have compact := (at_point_iff isQuotientMap_quotient_mk' cl (mk_eq A) ha).mp h
    rw [fr] at compact
    have h0 := (compact.image continuous_subtype_val).isClosed.mem_of_tendsto lim
      (.of_forall fun n => ⟨⟨seq n, hpos n⟩, mem_range_self n, rfl⟩)
    obtain ⟨x, _, hx⟩ := h0; exact x.property.ne' hx

end
end ClosedCollapseTest
