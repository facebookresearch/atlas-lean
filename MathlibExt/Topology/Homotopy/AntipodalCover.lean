/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.BorsukUlam

/-!
# Antipodal pairs in closed covers of spheres

Two consequences of the Borsuk–Ulam theorem for the unit sphere $S^n$ of $\mathbb{R}^{n+1}$:

* whenever $S^n$ is the union of $n + 1$ closed sets, one of them contains a pair of antipodal
  points;
* no continuous map $S^n \to \mathbb{R}^n$ is injective, so no subspace of $\mathbb{R}^n$ is
  homeomorphic to $S^n$.

## Main results

* `exists_antipodal_mem_of_isClosed_cover`: a cover of $S^n$ by $n + 1$ closed sets has a member
  containing an antipodal pair.
* `not_injective_of_continuous`: a continuous map $S^n \to \mathbb{R}^n$ is not injective.
* `isEmpty_homeomorph_sphere`: no subspace of $\mathbb{R}^n$ is homeomorphic to $S^n$.

## References

* A. Hatcher, *Algebraic Topology*, Section 1.1: Theorem 1.10 (p. 32), the remarks after it and
  Corollary 1.11 with the remarks after it (p. 33); Section 2.B: Corollary 2B.7 (p. 175).
-/

@[expose] public section

namespace MathlibExt.Topology.Homotopy.AntipodalCover

open Metric
open MathlibExt.Topology.Homotopy.BorsukUlamWanted (borsukUlam)

/-- **Closed covers of a sphere by $n+1$ sets contain an antipodal pair.** Let $n$ be a natural
number and let $S^n$ be the unit sphere in the Euclidean space $\mathbb{R}^{n+1}$. If
$S^n = A_0 \cup \dots \cup A_n$ with each $A_i$ closed in $S^n$, then some $A_i$ contains a pair
of antipodal points $x$ and $-x$.

For $n = 2$ this is Corollary 1.11 of A. Hatcher, *Algebraic Topology* (p. 33); Hatcher notes
there that, given the Borsuk–Ulam theorem in every dimension (his Corollary 2B.7, p. 175), the same
argument gives the statement for every $n$, and that for $n = 1$ it says that one of two closed
sets covering the circle contains a pair of antipodal points. -/
theorem exists_antipodal_mem_of_isClosed_cover {n : ℕ}
    (A : Fin (n + 1) → Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (hA : ∀ i, IsClosed (A i)) (hcover : ⋃ i, A i = Set.univ) :
    ∃ i, ∃ x, x ∈ A i ∧ -x ∈ A i := by
  let f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n) :=
    fun x => WithLp.toLp 2 (fun i => infDist x (A i.castSucc))
  have hf : Continuous f :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_infDist_pt _)
  obtain ⟨x, hx⟩ := borsukUlam f hf
  have key : ∀ i : Fin n, infDist x (A i.castSucc) = infDist (-x) (A i.castSucc) := fun i => by
    simpa [f] using congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) hx
  by_cases h : ∃ i : Fin n, x ∈ A i.castSucc ∨ -x ∈ A i.castSucc
  · obtain ⟨i, hi⟩ := h
    have hne : (A i.castSucc).Nonempty := hi.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
    have hmem := fun y => (hA i.castSucc).mem_iff_infDist_zero (x := y) hne
    refine ⟨i.castSucc, x, ?_⟩
    rw [hmem, hmem, ← key i]
    rcases hi with hi | hi
    · exact ⟨(hmem x).1 hi, (hmem x).1 hi⟩
    · have h0 := (hmem (-x)).1 hi
      rw [← key i] at h0
      exact ⟨h0, h0⟩
  · push Not at h
    have hlast : ∀ y, (∀ i : Fin n, y ∉ A i.castSucc) → y ∈ A (Fin.last n) := by
      intro y hy
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcover ▸ Set.mem_univ y : y ∈ ⋃ i, A i)
      induction j using Fin.lastCases with
      | last => exact hj
      | cast i => exact absurd hj (hy i)
    exact ⟨Fin.last n, x, hlast x fun i => (h i).1, hlast (-x) fun i => (h i).2⟩

/-- **No continuous injection from $S^n$ to $\mathbb{R}^n$.** Let $n$ be a natural number and let
$S^n$ be the unit sphere in the Euclidean space $\mathbb{R}^{n+1}$. No continuous map
$f \colon S^n \to \mathbb{R}^n$ is injective.

A. Hatcher, *Algebraic Topology*, p. 33, states the case $n = 2$ as a consequence of the
Borsuk–Ulam theorem in dimension two (Theorem 1.10, p. 32); the Borsuk–Ulam theorem in every
dimension is his Corollary 2B.7 (p. 175). -/
theorem not_injective_of_continuous {n : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n))
    (hf : Continuous f) : ¬ Function.Injective f := by
  intro hinj
  obtain ⟨x, hx⟩ := borsukUlam f hf
  have hxx : (x : EuclideanSpace ℝ (Fin (n + 1))) = -(x : EuclideanSpace ℝ (Fin (n + 1))) :=
    congrArg Subtype.val (hinj hx)
  have h0 : (x : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
    have h2 : (2 : ℝ) • (x : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
      rw [two_smul]
      nth_rewrite 2 [hxx]
      exact add_neg_cancel _
    simpa using h2
  have hx1 := x.2
  rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hx1
  exact zero_ne_one hx1

/-- **No subspace of $\mathbb{R}^n$ is homeomorphic to $S^n$.** Let $n$ be a natural number and
let $S^n$ be the unit sphere in the Euclidean space $\mathbb{R}^{n+1}$. For every subset
$s \subseteq \mathbb{R}^n$, with the subspace topology, there is no homeomorphism from $S^n$ onto
$s$.

A. Hatcher, *Algebraic Topology*, p. 33, states the case $n = 2$ as a consequence of the
Borsuk–Ulam theorem in dimension two (Theorem 1.10, p. 32); the Borsuk–Ulam theorem in every
dimension is his Corollary 2B.7 (p. 175). -/
theorem isEmpty_homeomorph_sphere {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))) :
    IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ s) :=
  ⟨fun e => not_injective_of_continuous (fun x => (e x : EuclideanSpace ℝ (Fin n)))
    (continuous_subtype_val.comp e.continuous) (Subtype.val_injective.comp e.injective)⟩

end MathlibExt.Topology.Homotopy.AntipodalCover
