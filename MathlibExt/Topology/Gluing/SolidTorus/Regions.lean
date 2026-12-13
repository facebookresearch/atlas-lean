/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Gluing.SolidTorus.Swap
import Mathlib.Tactic

/-!
# The dividing Clifford torus and its two closed sides
-/

public noncomputable section
open Set Metric Topology Function
namespace Topology.SolidTorusGluing
local notation "D" => closedBall (0 : ℂ) 1
local notation "V" => Circle × D
local notation "T" => Circle × Circle
local notation "L" => WithLp 2 (ℂ × ℂ)
local notation "S" => sphere (0 : L) 1
local notation "swap" => Homeomorph.prodComm Circle Circle

private lemma max_left (q : Space swap) : q ∈ range (left swap) ↔ ‖(bidisk q).val.1‖ = 1 := by
  constructor
  · rintro ⟨p, rfl⟩; rw [bidisk_left]; exact Circle.norm_coe _
  · intro h; let z := (bidisk q).val
    have hz : max ‖z.1‖ ‖z.2‖ = 1 := norm_eq_of_mem_sphere (bidisk q)
    let p : V := (⟨z.1, mem_sphere_zero_iff_norm.mpr h⟩,
      ⟨z.2, mem_closedBall_zero_iff.mpr ((le_max_right ..).trans_eq hz)⟩)
    exact ⟨p, bidisk.injective ((bidisk_left p).trans rfl)⟩
private lemma max_right (q : Space swap) : q ∈ range (right swap) ↔ ‖(bidisk q).val.2‖ = 1 := by
  constructor
  · rintro ⟨p, rfl⟩; rw [bidisk_right]; exact Circle.norm_coe _
  · intro h; let z := (bidisk q).val
    have hz : max ‖z.1‖ ‖z.2‖ = 1 := norm_eq_of_mem_sphere (bidisk q)
    let p : V := (⟨z.2, mem_sphere_zero_iff_norm.mpr h⟩,
      ⟨z.1, mem_closedBall_zero_iff.mpr ((le_max_left ..).trans_eq hz)⟩)
    exact ⟨p, bidisk.injective ((bidisk_right p).trans rfl)⟩

private lemma rescaled (q : Space swap) : ∃ k : ℝ, 0 < k ∧ (swapDouble q).val =
    k • WithLp.toLp 2 (bidisk q).val := by
  let v := WithLp.toLp 2 (bidisk q).val
  have hv : v ≠ 0 := by
    intro e; have h := congrArg (WithLp.ofLp : L → ℂ × ℂ) e
    exact (ne_of_mem_sphere (bidisk q).property one_ne_zero) h
  exact ⟨‖v‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr hv), round_read q⟩

/-- **The solid-torus pieces correspond to the two closed norm regions of the three-sphere.**
In the swap gluing, a point belongs to the left solid torus exactly when its round sphere
coordinates satisfy $|w|\le |z|$, and to the right exactly when $|z|\le |w|$.

Source: Derived here for the swap gluing posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev
and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.25, printed p. 123. -/
theorem regions (q : Space swap) :
    (q ∈ range (left swap) ↔ ‖(swapDouble q).val.snd‖ ≤ ‖(swapDouble q).val.fst‖) ∧
    (q ∈ range (right swap) ↔ ‖(swapDouble q).val.fst‖ ≤ ‖(swapDouble q).val.snd‖) := by
  obtain ⟨k, hk, h⟩ := rescaled q
  have e : max ‖(bidisk q).val.1‖ ‖(bidisk q).val.2‖ = 1 := norm_eq_of_mem_sphere (bidisk q)
  rw [max_left, max_right, h]; change
    (_ ↔ ‖k • (bidisk q).val.2‖ ≤ ‖k • (bidisk q).val.1‖) ∧
    (_ ↔ ‖k • (bidisk q).val.1‖ ≤ ‖k • (bidisk q).val.2‖)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hk, mul_le_mul_iff_right₀ hk]
  have aux (a b : ℝ) (h : max a b = 1) : (a = 1 ↔ b ≤ a) ∧ (b = 1 ↔ a ≤ b) := by
    rw [← h]; exact ⟨eq_comm.trans max_eq_left_iff, eq_comm.trans max_eq_right_iff⟩
  exact aux _ _ e

lemma seam_range (q : Space swap) : q ∈ range (fun p => left swap (rim p)) ↔
    ‖(swapDouble q).val.fst‖ = ‖(swapDouble q).val.snd‖ := by
  constructor
  · rintro ⟨p, rfl⟩; apply le_antisymm
    · apply (regions _).2.mp; exact ⟨rim (swap p), (seam swap p).symm⟩
    · exact (regions _).1.mp ⟨rim p, rfl⟩
  · intro h; obtain ⟨p, rfl⟩ := (regions q).1.mpr h.ge
    obtain ⟨s, hs⟩ := (regions _).2.mpr h.le
    have eq := congrArg bidisk hs.symm; rw [bidisk_left, bidisk_right] at eq
    obtain ⟨b, rfl, _⟩ := (bidisk_cross ..).mp eq
    exact ⟨b, rfl⟩

end Topology.SolidTorusGluing
