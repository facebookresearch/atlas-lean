/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Separation.SorgenfreyAntidiagonal.Boxes
import Mathlib.Tactic

/-!
# Ordinary real closure seen from a fixed-width family of half-open boxes
-/

public noncomputable section
open Set Filter Topology Counterexample.SorgenfreyLine
open scoped SorgenfreyLine
namespace Topology.SorgenfreyAntidiagonal

@[expose]
def tube (c : ℝ) (A : Set ℝ) (r : ℝ → ℝ) := ⋃ x ∈ A, box c x (r x)

lemma tube_open (c : ℝ) (A : Set ℝ) (r : ℝ → ℝ) : IsOpen (tube c A r) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => box_open ..

lemma tube_contains {c : ℝ} {A : Set ℝ} {r : ℝ → ℝ} (h : ∀ x ∈ A, 0 < r x) :
    point c '' A ⊆ tube c A r := by
  rintro _ ⟨x, hx, rfl⟩; exact mem_iUnion₂.mpr ⟨x, hx, box_mem c x (h x hx)⟩

lemma tube_contact (c y : ℝ) (A : Set ℝ) (r : ℝ → ℝ) (h : ∀ x ∈ A, 0 < r x) :
    point c y ∈ closure (tube c A r) ↔ ∀ δ > 0, ∃ x ∈ A, dist y x < min δ (r x) := by
  constructor
  · intro hc δ hδ
    obtain ⟨p, hp, hU⟩ := mem_closure_iff_nhds.mp hc _ ((box_open ..).mem_nhds (box_mem c y hδ))
    obtain ⟨x, hx, hbox⟩ := mem_iUnion₂.mp hU
    exact ⟨x, hx, (box_overlap c y x hδ (h x hx)).mp ⟨p, hp, hbox⟩⟩
  · intro hc; apply mem_closure_iff_nhds.mpr; intro U hU
    obtain ⟨δ, hδ, sub⟩ := exists_box hU
    obtain ⟨x, hx, d⟩ := hc δ hδ
    obtain ⟨p, hy, hp⟩ := (box_overlap c y x hδ (h x hx)).mpr d
    exact ⟨p, sub hy, mem_iUnion₂.mpr ⟨x, hx, hp⟩⟩

/-- **The closure of equal-width boxes cuts the antidiagonal in ordinary real closure.**
Take the union of northeast half-open squares of one fixed positive width based at the points
$(x,c-x)$ for $x\in A$. Its closure in the Sorgenfrey plane contains $(y,c-y)$ exactly when $y$
belongs to the usual Euclidean closure of $A$. There is no assumption that $A$ is closed.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problems 20.38.1–3, printed p. 111. -/
theorem closure_trace (c y : ℝ) (A : Set ℝ) {r : ℝ} (hr : 0 < r) :
    point c y ∈ closure (tube c A (fun _ => r)) ↔ y ∈ closure A := by
  rw [tube_contact _ _ _ _ (fun _ _ => hr), Metric.mem_closure_iff]
  exact ⟨fun h ε hε => (h ε hε).imp fun _ ⟨hx, d⟩ => ⟨hx, d.trans_le (min_le_left ..)⟩,
    fun h ε hε => h (min ε r) (lt_min hε hr)⟩

end Topology.SorgenfreyAntidiagonal
