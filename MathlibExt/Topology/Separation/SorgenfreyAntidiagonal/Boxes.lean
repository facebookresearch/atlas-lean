/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Counterexamples.SorgenfreyLine
import Mathlib.Tactic

/-!
# When two northeast boxes on an antidiagonal meet
-/

public noncomputable section
open Set Filter Topology Counterexample.SorgenfreyLine
open scoped SorgenfreyLine
namespace Topology.SorgenfreyAntidiagonal

@[expose]
def point (c x : ℝ) : ℝₗ × ℝₗ := (toReal.symm x, toReal.symm (c - x))

@[expose]
def box (c x r : ℝ) : Set (ℝₗ × ℝₗ) :=
  Ico (toReal.symm x) (toReal.symm (x + r)) ×ˢ
    Ico (toReal.symm (c - x)) (toReal.symm (c - x + r))

lemma box_open (c x r : ℝ) : IsOpen (box c x r) := (isOpen_Ico ..).prod (isOpen_Ico ..)
lemma box_mem (c x : ℝ) {r : ℝ} (hr : 0 < r) : point c x ∈ box c x r := by
  change (x ≤ x ∧ x < x + r) ∧ (c - x ≤ c - x ∧ c - x < c - x + r)
  exact ⟨⟨le_rfl, by linarith⟩, le_rfl, by linarith⟩

lemma exists_box {c x : ℝ} {U : Set (ℝₗ × ℝₗ)} (h : U ∈ 𝓝 (point c x)) :
    ∃ r : ℝ, 0 < r ∧ box c x r ⊆ U := by
  obtain ⟨n, hn⟩ := (nhds_prod_antitone_basis_inv_pnat (point c x).1 (point c x).2).mem_iff.mp h
  exact ⟨(n : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr n.pos), hn⟩

/-- **Intersection of two antidiagonal boxes is detected by the smaller width.**
At $(x,c-x)$ and $(y,c-y)$ in the Sorgenfrey plane, take half-open squares extending to the
right and upwards with positive side lengths $r$ and $s$. They intersect precisely when
$|x-y|<\min(r,s)$.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problems 20.38.1–3, printed p. 111. Those exercises concern the nonnormality example. -/
theorem box_overlap (c x y : ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (box c x r ∩ box c y s).Nonempty ↔ dist x y < min r s := by
  rw [Real.dist_eq, lt_min_iff, abs_lt, abs_lt]; constructor
  · rintro ⟨⟨p, q⟩, hx, hy⟩
    change (x ≤ toReal p ∧ toReal p < x + r) ∧ (c - x ≤ toReal q ∧ toReal q < c - x + r) at hx
    change (y ≤ toReal p ∧ toReal p < y + s) ∧ (c - y ≤ toReal q ∧ toReal q < c - y + s) at hy
    rcases hx with ⟨⟨_, _⟩, _, _⟩; rcases hy with ⟨⟨_, _⟩, _, _⟩
    constructor <;> constructor <;> linarith
  · rintro ⟨⟨_, _⟩, _, _⟩
    refine ⟨(toReal.symm (max x y), toReal.symm (max (c - x) (c - y))), ?_⟩
    change ((x ≤ max x y ∧ max x y < x + r) ∧
      (c - x ≤ max (c - x) (c - y) ∧ max (c - x) (c - y) < c - x + r)) ∧
      ((y ≤ max x y ∧ max x y < y + s) ∧
        (c - y ≤ max (c - x) (c - y) ∧ max (c - x) (c - y) < c - y + s))
    simp only [max_lt_iff, le_max_left, le_max_right, true_and]
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end Topology.SorgenfreyAntidiagonal
