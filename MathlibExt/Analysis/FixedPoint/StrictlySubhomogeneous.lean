/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Module.Pi
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The positive fixed point of a strictly subhomogeneous map

A positive eigenvector of the linearization need only control the first-order growth on its own
ray. A pointwise supremum of postfixed points yields existence; comparison at a coordinate that
maximizes the ratio of two positive vectors gives uniqueness. No concavity is assumed.

Sources: Kozlov, Radosavljevic, Tkachev and Wennergren, doi:10.1007/s00285-021-01701-3,
§§5.2–5.3 (newborn operators); finite-dimensional order-theoretic formulation derived here.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace StrictlySubhomogeneous

private theorem box_fixed {ι : Type*} {F : (ι → ℝ) → ι → ℝ} {l U : ι → ℝ}
    (hlU : l ≤ U) (hl : l ≤ F l) (hU : ∀ x ∈ Icc l U, F x ≤ U)
    (hm : MonotoneOn F (Icc l U)) : ∃ z ∈ Icc l U, F z = z := by
  let S := {x : ι → ℝ | x ∈ Icc l U ∧ x ≤ F x}
  have hlS : l ∈ S := ⟨⟨le_rfl, hlU⟩, hl⟩
  let z (i : ι) := sSup ((fun x : ι → ℝ => x i) '' S)
  have hb (i : ι) : BddAbove ((fun x : ι → ℝ => x i) '' S) := by
    refine ⟨U i, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hx.1.2 i
  have hne (i : ι) : ((fun x : ι → ℝ => x i) '' S).Nonempty := ⟨l i, l, hlS, rfl⟩
  have hle {x : ι → ℝ} (hx : x ∈ S) : x ≤ z := fun i => le_csSup (hb i) ⟨x, hx, rfl⟩
  have hbox : z ∈ Icc l U := ⟨hle hlS, fun i => csSup_le (hne i) (by
    rintro _ ⟨x, hx, rfl⟩; exact hx.1.2 i)⟩
  have hz : z ≤ F z := by
    intro i; apply csSup_le (hne i)
    rintro _ ⟨x, hx, rfl⟩
    exact (hx.2 i).trans (hm hx.1 hbox (hle hx) i)
  have hFbox : F z ∈ Icc l U := ⟨hbox.1.trans hz, hU z hbox⟩
  exact ⟨z, hbox, le_antisymm (hle ⟨hFbox, hm hbox hFbox hz⟩) hz⟩

private theorem ratio_max {ι : Type*} [Finite ι] [Nonempty ι] (x y : ι → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    ∃ (c : ℝ) (j : ι), 0 < c ∧ x ≤ c • y ∧ x j = c * y j := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun i => x i / y i) Finset.univ_nonempty
  refine ⟨x j / y j, j, div_pos (hx j) (hy j), fun i => ?_, (div_mul_cancel₀ _ (hy j).ne').symm⟩
  exact (div_le_iff₀ (hy i)).mp (hj i (Finset.mem_univ i))

private theorem fixed_le {ι : Type*} [Finite ι] [Nonempty ι] {F : (ι → ℝ) → ι → ℝ}
    (hm : MonotoneOn F (Ici 0))
    (hs : ∀ x, (∀ i, 0 < x i) → ∀ i, StrictAntiOn (fun t : ℝ => F (t • x) i / t) (Ioi 0))
    {x y : ι → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hFx : F x = x) (hFy : F y = y) :
    x ≤ y := by
  obtain ⟨c, j, hc, hle, hj⟩ := ratio_max x y hx hy
  by_cases h : c ≤ 1
  · exact fun i => (hle i).trans (mul_le_of_le_one_left (hy i).le h)
  · have hlt := hs y hy j (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one) hc (lt_of_not_ge h)
    simp only [one_smul, hFy, div_one, div_lt_iff₀ hc] at hlt
    have hmj := hm (fun i => (hx i).le) (fun i => mul_nonneg hc.le (hy i).le) hle j
    rw [hFx, hj, mul_comm c] at hmj
    exact False.elim (not_lt_of_ge hmj hlt)

/-- A bounded monotone map on the nonnegative orthant has exactly one strictly positive fixed
point if and only if its growth factor along a positive tangent eigenvector exceeds one.
Hypotheses: `ι` is a nonempty finite coordinate type.
Hypotheses: `F` is monotone on the nonnegative cone and has a coordinatewise upper bound there.
Hypotheses: for every strictly positive vector `x` and coordinate `i`, `F(tx)ᵢ/t` is strictly
 decreasing for `t > 0`.
Hypotheses: `w` is strictly positive; for each `i`, `F(tw)ᵢ/t → r wᵢ` as `t ↓ 0`.
Sources: doi:10.1007/s00285-021-01701-3, §§5.2–5.3; abstract fixed-point argument derived here. -/
theorem exists_pos_fixed_iff {ι : Type*} [Finite ι] [Nonempty ι] (F : (ι → ℝ) → ι → ℝ)
    (hm : MonotoneOn F (Ici 0)) (hU : ∃ U, ∀ x, 0 ≤ x → F x ≤ U)
    (hs : ∀ x, (∀ i, 0 < x i) → ∀ i, StrictAntiOn (fun t : ℝ => F (t • x) i / t) (Ioi 0))
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (r : ℝ)
    (hr : ∀ i, Tendsto (fun t : ℝ => F (t • w) i / t) (𝓝[>] 0) (𝓝 (r * w i))) :
    ((∃ x, (∀ i, 0 < x i) ∧ F x = x) ↔ 1 < r) ∧
      ((∃! x, (∀ i, 0 < x i) ∧ F x = x) ↔ 1 < r) := by
  classical
  have he : (∃ x, (∀ i, 0 < x i) ∧ F x = x) ↔ 1 < r := by
    constructor
    · rintro ⟨x, hx, hFx⟩
      obtain ⟨c, j, hc, hle, hj⟩ := ratio_max x w hx hw
      have hc2 : 0 < c / 2 := half_pos hc
      have ha := hs w hw j hc2 hc (half_lt_self hc)
      have hb : F ((c/2) • w) j / (c/2) ≤ r * w j := by
        apply ge_of_tendsto (hr j)
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc2)] with t ht htc
        exact (hs w hw j ht hc2 htc).le
      have hmj := hm (fun i => (hx i).le) (fun i => mul_nonneg hc.le (hw i).le) hle j
      rw [hFx, hj] at hmj
      have hl := (div_lt_iff₀ hc).mp (ha.trans_le hb)
      by_contra! hn
      have hend := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hw j).le hn) hc.le
      exact (not_lt_of_ge (hend.trans_eq (mul_comm _ _))) (lt_of_le_of_lt hmj hl)
    · intro h
      have H : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, w i < F (t • w) i / t := by
        apply Filter.eventually_all.mpr
        exact fun i => (hr i).eventually (Ioi_mem_nhds (lt_mul_of_one_lt_left (hw i) h))
      have hpast : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      obtain ⟨t, ht, htF⟩ := (Filter.Eventually.and hpast H).exists
      have hp (i : ι) : 0 < (t • w) i := mul_pos ht (hw i)
      have hl : t • w ≤ F (t • w) := fun i => by
        simpa [mul_comm] using ((lt_div_iff₀ (show 0 < t from ht)).mp (htF i)).le
      obtain ⟨U, hU⟩ := hU
      have hlow : 0 ≤ t • w := fun i => (hp i).le
      obtain ⟨z, hz, hF⟩ := box_fixed (hl.trans (hU _ hlow)) hl
        (fun x hx => hU x (hlow.trans hx.1)) (hm.mono (fun _ hx => hlow.trans hx.1))
      exact ⟨z, fun i => (hp i).trans_le (hz.1 i), hF⟩
  refine ⟨he, ⟨fun h => he.mp h.exists, fun h => ?_⟩⟩
  obtain ⟨x, hx, hFx⟩ := he.mpr h
  exact ⟨x, ⟨hx, hFx⟩, fun y ⟨hy, hFy⟩ => le_antisymm
    (fixed_le hm hs hy hx hFy hFx) (fixed_le hm hs hx hy hFx hFy)⟩

end StrictlySubhomogeneous
