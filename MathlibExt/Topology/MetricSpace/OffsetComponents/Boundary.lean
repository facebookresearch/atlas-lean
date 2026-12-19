/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.MetricSpace.OffsetComponents.Closed
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-!
# Tangency and the failure without compact centers
-/

public noncomputable section
open Set Metric Relation MathlibExt.Topology.TDA
namespace Topology.OffsetComponents

private lemma two_distance {M : Type*} [PseudoMetricSpace M] (a b : M) :
    slDist dist (⟨a, by simp⟩ : ({a, b} : Set M)) (⟨b, by simp⟩ : ({a, b} : Set M)) = dist a b := by
  let S : Set M := {a, b}; let x : S := ⟨a, by simp [S]⟩; let y : S := ⟨b, by simp [S]⟩
  change slDist dist x y = dist x y
  apply (slDist_le dist_nonneg).antisymm
  apply le_slDist (fun _ _ => le_rfl) dist_self dist_comm
  intro i j k; have two (v : S) : v = x ∨ v = y := by
    rcases v.property with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl <;> rcases two k with rfl | rfl <;>
    simp [dist_comm]

/-- **Two centers join at tangency in the closed offset but not in the open offset.**
For two centers $a,b$ in a real seminormed vector space and positive radius $r$, they lie in the
same path component of their open offset exactly when $d(a,b)<2r$, and of their closed offset
exactly when $d(a,b)\le 2r$.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§14, Problem 14.17, printed p. 79. -/
theorem two_centers {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (a b : E)
    {r : ℝ} (hr : 0 < r) :
    (JoinedIn (thickening r {a, b}) a b ↔ dist a b < 2 * r) ∧
    (JoinedIn (cthickening r {a, b}) a b ↔ dist a b ≤ 2 * r) := by
  let S : Set E := {a, b}; let x : S := ⟨a, by simp [S]⟩; let y : S := ⟨b, by simp [S]⟩
  have d : slDist dist x y = dist a b := two_distance a b
  exact ⟨(open_join hr x y).trans (by rw [d]),
    (closed_join ((finite_singleton b).insert a).isCompact hr x y).trans (by rw [d])⟩

/-- **Without compact centers, closed offsets can join without a weak chain at twice the radius.**
On the real line take as centers the two open rays below $0$ and above $2$. Their closed
offset of radius $1$ is the entire line. Nevertheless no finite chain of centers with steps of
length at most $2$ joins $-1$ to $3$.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§14, Problem 14.17, printed p. 79. -/
theorem missing_endpoints :
    let S := Iio (0 : ℝ) ∪ Ioi 2
    cthickening 1 S = univ ∧ ¬ SLEquiv dist 2 (⟨-1, Or.inl (by norm_num)⟩ : S)
      (⟨3, Or.inr (by norm_num)⟩ : S) := by
  intro S
  constructor
  · rw [← cthickening_closure, show closure S = Iic 0 ∪ Ici 2 by simp [S, closure_union]]
    let T : Set ℝ := Iic 0 ∪ Ici 2
    apply eq_univ_iff_forall.mpr; intro x
    by_cases hx : x ∈ T
    · exact self_subset_cthickening T hx
    · have L : 0 < x := lt_of_not_ge (fun h => hx (Or.inl h))
      have R : x < 2 := lt_of_not_ge (fun h => hx (Or.inr h))
      by_cases h : x ≤ 1
      · apply closedBall_subset_cthickening (show (0 : ℝ) ∈ T from Or.inl le_rfl) 1
        simpa [mem_closedBall, Real.dist_eq, abs_of_pos L] using h
      · apply closedBall_subset_cthickening (show (2 : ℝ) ∈ T from Or.inr le_rfl) 1
        change |x - 2| ≤ 1; rw [abs_of_neg (by linarith)]; linarith
  · intro link; let P := {x : S | x.val < 0}
    have gap (x : S) (hx : x ∈ P) (y : S) (hy : y ∉ P) : 2 < dist x y := by
      have ly : 2 < y.val := y.property.resolve_left hy
      change x.val < 0 at hx; change 2 < |x.val - y.val|; rw [abs_of_neg (by linarith)]; linarith
    have h := (cut_invariant gap link).mp (by change (-1 : ℝ) < 0; norm_num)
    change (3 : ℝ) < 0 at h; norm_num at h

end Topology.OffsetComponents
