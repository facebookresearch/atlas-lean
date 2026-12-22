/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Separation.SorgenfreyAntidiagonal.Trace
public import Mathlib.Topology.Separation.SeparatedNhds
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

/-!
# Countable separating covers and closed sets of labels
-/

public noncomputable section
open Set Filter Topology Counterexample.SorgenfreyLine
open scoped SorgenfreyLine
namespace Topology.SorgenfreyAntidiagonal

-- Only ambient Euclidean closedness appears on the right. A layer may contain points
-- outside both marked sets; it is not required to be contained in A.
private def radius (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
private lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity
private lemma box_mono (c x : ℝ) {r s : ℝ} (hrs : r ≤ s) : box c x r ⊆ box c x s := by
  apply Set.prod_mono <;> apply Ico_subset_Ico le_rfl
  · change x + r ≤ x + s; linarith
  · change c - x + r ≤ c - x + s; linarith
private def layer (c : ℝ) (A : Set ℝ) (U : Set (ℝₗ × ℝₗ)) (k : ℕ) :=
  {x ∈ A | box c x (radius k) ⊆ U}

private lemma layer_in (c : ℝ) (A : Set ℝ) (U : Set (ℝₗ × ℝₗ)) (k : ℕ) :
    tube c (layer c A U k) (fun _ => radius k) ⊆ U := by
  intro p hp; obtain ⟨x, hx, hp⟩ := mem_iUnion₂.mp hp; exact hx.2 hp

/-- **One-sided antidiagonal covers correspond to closed label sets avoiding the other side.**
For subsets $A,B$ of the ordinary real line, the points $(x,c-x)$ labeled by $A$ have a
countable open cover in the Sorgenfrey plane whose individual closures miss the points labeled
by $B$ exactly when $A$ is covered by countably many Euclidean closed sets disjoint from $B$.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problems 20.38.1–3, printed p. 111. -/
theorem cover_iff (c : ℝ) (A B : Set ℝ) :
    HasSeparatingCover (point c '' A) (point c '' B) ↔
      ∃ F : ℕ → Set ℝ, A ⊆ ⋃ n, F n ∧ ∀ n, IsClosed (F n) ∧ Disjoint (F n) B := by
  constructor
  · rintro ⟨U, hcov, hU⟩
    let F (n : ℕ) := closure (layer c A (U n.unpair.1) n.unpair.2)
    refine ⟨F, ?_, fun n => ⟨isClosed_closure, ?_⟩⟩
    · intro x hx; obtain ⟨n, hn⟩ := mem_iUnion.mp (hcov (mem_image_of_mem _ hx))
      obtain ⟨r, hr, sub⟩ := exists_box ((hU n).1.mem_nhds hn)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
      apply mem_iUnion.mpr; refine ⟨Nat.pair n k, ?_⟩
      simp only [F, Nat.unpair_pair]; exact subset_closure ⟨hx, (box_mono c x hk.le).trans sub⟩
    · apply disjoint_left.mpr; intro y hy hB
      have h := (closure_trace c y _ (radius_pos n.unpair.2)).mpr hy
      exact disjoint_left.mp (hU n.unpair.1).2 (closure_mono (layer_in ..) h)
        (mem_image_of_mem _ hB)
  · rintro ⟨F, hA, hF⟩; let U (n : ℕ) := tube c (F n) (fun _ => 1)
    refine ⟨U, ?_, fun n => ⟨tube_open .., ?_⟩⟩
    · rintro _ ⟨x, hx, rfl⟩; obtain ⟨n, hx⟩ := mem_iUnion.mp (hA hx)
      exact mem_iUnion.mpr ⟨n, tube_contains (fun _ _ => zero_lt_one) (mem_image_of_mem _ hx)⟩
    · apply disjoint_right.mpr; rintro _ ⟨y, hy, rfl⟩ h
      have k := (closure_trace c y (F n) zero_lt_one).mp h
      exact disjoint_left.mp (hF n).2 ((hF n).1.closure_subset k) hy

end Topology.SorgenfreyAntidiagonal
