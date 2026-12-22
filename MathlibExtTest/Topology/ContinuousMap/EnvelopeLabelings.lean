/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ContinuousMap.EnvelopeLabelings
import Mathlib.Topology.Order.Lattice
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Instances.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Sorting real functions, counting labelings, and switching across a collision -/

open Set Cardinal ContinuousMap Topology

namespace EnvelopeLabelingsTest

-- Jiří Lebl, Basic Analysis I, v6.3, §3.2, Exercise 3.2.17, p. 128, https://www.jirka.org/ra/.
-- Both extrema are continuous on the arbitrary real subset S; no connectedness is assumed.
example (S : Set ℝ) {f g : S → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ max (f x) (g x)) ∧ Continuous (fun x ↦ min (f x) (g x)) :=
  ⟨hf.sup hg, hf.inf hg⟩

-- If the two envelopes agree everywhere, there is only one ordered lifting, not two.
example {X : Type*} [TopologicalSpace X] (l : C(X, ℝ)) : #(EnvelopeLabelings l l) = 1 := by
  obtain ⟨e, _⟩ := exists_envelope_labeling_equiv l l (fun _ ↦ le_rfl)
  rw [mk_congr e]
  have he : {x | l x < l x} = ∅ := by simp
  rw [he]; exact mk_eq_one _

private theorem discrete_count (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    #(EnvelopeLabelings (const X 0) (const X 1)) = 2 ^ #X := by
  let U := {x : X | const X (0 : ℝ) x < const X 1 x}
  have e : U ≃ X := Equiv.subtypeUnivEquiv (fun _ ↦ (show (0 : ℝ) < 1 from zero_lt_one))
  have inj : Function.Injective (ConnectedComponents.mk (α := U)) := by
    intro a b h
    simpa [ConnectedComponents.coe_eq_coe', connectedComponent_eq_singleton] using h
  let q := Equiv.ofBijective _ ⟨inj, ConnectedComponents.surjective_coe⟩
  rw [mk_envelopeLabelings _ _ (fun _ ↦ zero_le_one)]
  exact congrArg (fun κ : Cardinal ↦ 2 ^ κ) (mk_congr (q.symm.trans e))

-- Independent choices on two gap components and on infinitely many gap components.
example : #(EnvelopeLabelings (const Bool 0) (const Bool 1)) = 4 := by
  rw [discrete_count, mk_bool]
  calc (2 : Cardinal) ^ (2 : Cardinal) = (2 : Cardinal) ^ ((2 : ℕ) : Cardinal) := by norm_num
    _ = (2 : Cardinal) ^ (2 : ℕ) := power_natCast _ _
    _ = 4 := by norm_num

example : #(EnvelopeLabelings (const ℕ 0) (const ℕ 1)) = 𝔠 := by
  rw [discrete_count, mk_nat, two_power_aleph0]

private abbrev K := Icc (-1 : ℝ) 2
private def coord : C(K, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
private noncomputable def upper : C(K, ℝ) := ⟨fun x ↦ |x.val|, continuous_subtype_val.abs⟩
private noncomputable abbrev lower := -upper

private noncomputable def crossing : EnvelopeLabelings lower upper := ⟨(coord, -coord), by
  intro x; change min x.val (-x.val) = -|x.val| ∧ max x.val (-x.val) = |x.val|
  rcases le_total x.val 0 with hx | hx
  · have h : x.val ≤ -x.val := by linarith
    simp [abs_of_nonpos hx, min_eq_left h, max_eq_right h]
  · have h : -x.val ≤ x.val := by linarith
    simp [abs_of_nonneg hx, min_eq_right h, max_eq_left h]⟩

private noncomputable def folded : EnvelopeLabelings lower upper := ⟨(upper, lower), by
  intro x; have hx : -|x.val| ≤ |x.val| := by linarith [abs_nonneg x.val]
  exact ⟨min_eq_right hx, max_eq_left hx⟩⟩

-- On [-1,2] the gap reaches 4. Yet (x,−x) versus (|x|,−|x|) differ in order only on the
-- negative side. They have product sup distance exactly 2 and they meet at 0.
example (r : ℝ) (hr : 0 ≤ r) : dist crossing.val folded.val ≤ r ↔ 2 ≤ r := by
  rw [envelopeLabelings_dist_le_iff _ _ hr]
  constructor
  · intro h
    by_contra! hn
    let a : K := ⟨-1, by norm_num⟩
    have H := h a (by change r < |(-1 : ℝ)| - -|(-1 : ℝ)|; norm_num; exact hn)
    change ((-1 : ℝ) < -(-1) ↔ |(-1 : ℝ)| < -|(-1 : ℝ)|) at H
    norm_num at H
  · intro h x hx
    change r < |x.val| - -|x.val| at hx
    have hp : 0 ≤ x.val := by
      by_contra! hn; rw [abs_of_neg hn] at hx; linarith [x.property.1]
    change x.val < -x.val ↔ |x.val| < -|x.val|
    rw [abs_of_nonneg hp]

-- The label recovered by the equivalence really changes across zero on this connected domain.
example : ∃ e : EnvelopeLabelings lower upper ≃ C(↥{x | lower x < upper x}, Bool),
    ∃ a b, e crossing a = true ∧ e crossing b = false := by
  have hl (x : K) : lower x ≤ upper x := by change -|x.val| ≤ |x.val|; linarith [abs_nonneg x.val]
  obtain ⟨e, h⟩ := exists_envelope_labeling_equiv lower upper hl
  let a : K := ⟨-1, by norm_num⟩
  let b : K := ⟨2, by norm_num⟩
  let A : ↥{x | lower x < upper x} := ⟨a, by change -|(-1 : ℝ)| < |(-1 : ℝ)|; norm_num⟩
  let B : ↥{x | lower x < upper x} := ⟨b, by change -|(2 : ℝ)| < |(2 : ℝ)|; norm_num⟩
  refine ⟨e, A, B, ?_, ?_⟩ <;> rw [h]
  · change decide ((-1 : ℝ) < -(-1)) = true; norm_num
  · change decide ((2 : ℝ) < -(2 : ℝ)) = false; norm_num

end EnvelopeLabelingsTest
