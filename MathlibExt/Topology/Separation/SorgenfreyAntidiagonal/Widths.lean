/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Separation.SorgenfreyAntidiagonal.Trace
public import Mathlib.Topology.Separation.SeparatedNhds
import Mathlib.Tactic

/-!
# Point-dependent widths versus one uniform width
-/

public noncomputable section
open Set Filter Topology Counterexample.SorgenfreyLine
open scoped SorgenfreyLine
namespace Topology.SorgenfreyAntidiagonal

lemma tubes_disjoint {A B : Set ℝ} (c : ℝ) {r s : ℝ → ℝ}
    (hr : ∀ x ∈ A, 0 < r x) (hs : ∀ y ∈ B, 0 < s y) :
    Disjoint (tube c A r) (tube c B s) ↔ ∀ x ∈ A, ∀ y ∈ B, min (r x) (s y) ≤ dist x y := by
  constructor
  · intro hd x hx y hy; by_contra! h
    obtain ⟨p, hp, kp⟩ := (box_overlap c x y (hr x hx) (hs y hy)).mpr h
    exact disjoint_left.mp hd (mem_iUnion₂.mpr ⟨x, hx, hp⟩) (mem_iUnion₂.mpr ⟨y, hy, kp⟩)
  · intro h; apply disjoint_left.mpr; intro p hp kp
    obtain ⟨x, hx, hp⟩ := mem_iUnion₂.mp hp; obtain ⟨y, hy, kp⟩ := mem_iUnion₂.mp kp
    exact ((box_overlap c x y (hr x hx) (hs y hy)).mp ⟨p, hp, kp⟩).not_ge (h x hx y hy)

/-- **Point-dependent widths give a quantitative test for antidiagonal separation.**
Two labeled sets on $x+y=c$ have disjoint open neighborhoods in the Sorgenfrey plane exactly
when each label on each side can be assigned a positive width so that the ordinary real distance
between opposite labels is at least the smaller of their widths.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problems 20.38.1–3, printed p. 111. -/
theorem widths_iff (c : ℝ) (A B : Set ℝ) : SeparatedNhds (point c '' A) (point c '' B) ↔
    ∃ r s : ℝ → ℝ, (∀ x ∈ A, 0 < r x) ∧ (∀ y ∈ B, 0 < s y) ∧
      ∀ x ∈ A, ∀ y ∈ B, min (r x) (s y) ≤ dist x y := by
  constructor
  · rintro ⟨U, V, ou, ov, su, sv, hd⟩
    have get (C : Set ℝ) (W : Set (ℝₗ × ℝₗ)) (op : IsOpen W) (sub : point c '' C ⊆ W) :
        ∃ w : ℝ → ℝ, (∀ x ∈ C, 0 < w x) ∧ tube c C w ⊆ W := by
      choose! w hw inc using fun x hx =>
        exists_box (op.mem_nhds (sub (mem_image_of_mem (point c) hx : point c x ∈ point c '' C)))
      refine ⟨w, hw, ?_⟩; intro p hp; obtain ⟨x, hx, hp⟩ := mem_iUnion₂.mp hp; exact inc x hx hp
    obtain ⟨r, hr, hru⟩ := get A U ou su; obtain ⟨s, hs, hsv⟩ := get B V ov sv
    exact ⟨r, s, hr, hs, (tubes_disjoint c hr hs).mp (hd.mono hru hsv)⟩
  · rintro ⟨r, s, hr, hs, k⟩
    exact ⟨_, _, tube_open .., tube_open .., tube_contains hr, tube_contains hs,
      (tubes_disjoint c hr hs).mpr k⟩

lemma uniform_iff (c : ℝ) (A B : Set ℝ) (r : ℝ) (hr : 0 < r) :
    Disjoint (tube c A (fun _ => r)) (tube c B (fun _ => r)) ↔ ∀ x ∈ A, ∀ y ∈ B, r ≤ dist x y := by
  simpa only [min_self] using tubes_disjoint c (A := A) (B := B) (r := fun _ => r) (s := fun _ => r)
    (fun _ _ => hr) (fun _ _ => hr)

end Topology.SorgenfreyAntidiagonal
