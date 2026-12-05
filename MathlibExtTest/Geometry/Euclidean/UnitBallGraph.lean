/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import MathlibExt.Geometry.Euclidean.UnitBallGraph

/-!
# Tests for unit ball graphs

Each definition of `MathlibExt.Geometry.Euclidean.UnitBallGraph` is checked by unfolding it
on concrete configurations on the line.

* `unitBallGraph`: at positions `0, 1, 3` the beads `0` and `1` (distance exactly `1`) are
  adjacent, while `1, 2` (distance `2`), `0, 2` and the diagonal are not.
* `IsUnitBallGraph`: the path `0 — 1 — 2` is a unit interval graph, the claw `K_{1,3}` is not.
* `IsMinimalNonUnitBallGraph`: the claw is a minimal non-unit-interval graph, the path is not
  (it is a unit interval graph), and `K_{1,4}` is not (it contains an induced claw).
-/

@[expose] public section

namespace MathlibExtTest.Geometry.Euclidean.UnitBallGraph

open MathlibExt.Geometry.UnitBall SimpleGraph

/-- **Points `0, 1, 3` for a unit interval graph.** The positions `0, 1, 3` in `ℝ`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 3, Definition 3.1. -/
def line013 : Fin 3 → ℝ := ![0, 1, 3]

example : (unitBallGraph line013).Adj 0 1 := by
  refine ⟨by decide, ?_⟩
  norm_num [line013, Real.dist_eq]
example : (unitBallGraph line013).Adj 1 0 := by
  refine ⟨by decide, ?_⟩
  norm_num [line013, Real.dist_eq]
example : ¬ (unitBallGraph line013).Adj 1 2 := by
  rintro ⟨-, h⟩
  norm_num [line013, Real.dist_eq] at h
example : ¬ (unitBallGraph line013).Adj 0 2 := by
  rintro ⟨-, h⟩
  norm_num [line013, Real.dist_eq] at h
example : ¬ (unitBallGraph line013).Adj 0 0 := fun h ↦ h.1 rfl

/-- **Points of the line `ℝ^1`.** The point of `ℝ^1` with coordinate `x`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 3, Definition 3.1. -/
noncomputable def pt (x : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![x]

/-- **Distance in `ℝ^1`.** The distance between `a b : ℝ^1` is `|a 0 - b 0|`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 3.1 (unit interval graphs). -/
theorem dist_eq_abs (a b : EuclideanSpace ℝ (Fin 1)) : dist a b = |a 0 - b 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]

/-- **Distance between points of the line.** `dist (pt x) (pt y) = |x - y|`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 3.1 (unit interval graphs). -/
theorem dist_pt (x y : ℝ) : dist (pt x) (pt y) = |x - y| := by
  rw [dist_eq_abs]
  rfl

/-- **The path `0 — 1 — 2` is a unit interval graph**, realized at `0, 1, 2`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 3, Definition 3.1. -/
theorem isUnitBallGraph_path : IsUnitBallGraph 1 (pathGraph 3) := by
  refine ⟨fun i ↦ pt i, ?_⟩
  ext i j
  rw [unitBallGraph_adj, pathGraph_adj, dist_pt]
  fin_cases i <;> fin_cases j <;> norm_num

/-- **No claw on the line.** Three points within distance `1` of a centre `c` on the
line cannot be pairwise more than `1` apart.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 3.1 (unit interval graphs). -/
theorem claw_contra {c x y z : ℝ} (hx : |x - c| ≤ 1) (hy : |y - c| ≤ 1) (hz : |z - c| ≤ 1)
    (hxy : 1 < |x - y|) (hxz : 1 < |x - z|) (hyz : 1 < |y - z|) : False := by
  rw [abs_le] at hx hy hz
  rw [lt_abs] at hxy hxz hyz
  rcases hxy with h1 | h1 <;> rcases hxz with h2 | h2 <;> rcases hyz with h3 | h3 <;>
    linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]

/-- **The claw `K_{1,3}` is not a unit interval graph.**

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 3.1 (unit interval graphs). -/
theorem not_isUnitBallGraph_claw :
    ¬ IsUnitBallGraph 1 (completeBipartiteGraph (Fin 1) (Fin 3)) := by
  rintro ⟨ρ, hρ⟩
  have hadj : ∀ k, |ρ (Sum.inr k) 0 - ρ (Sum.inl 0) 0| ≤ 1 := by
    intro k
    have hk : (unitBallGraph ρ).Adj (Sum.inr k) (Sum.inl 0) := by
      rw [hρ]
      simp
    rw [← dist_eq_abs]
    exact hk.2
  have hfar : ∀ k l, k ≠ l → 1 < |ρ (Sum.inr k) 0 - ρ (Sum.inr l) 0| := by
    intro k l hkl
    have hn : ¬ (unitBallGraph ρ).Adj (Sum.inr k) (Sum.inr l) := by
      rw [hρ]
      simp
    rw [unitBallGraph_adj] at hn
    push Not at hn
    rw [← dist_eq_abs]
    exact hn (by simpa using hkl)
  exact claw_contra (hadj 0) (hadj 1) (hadj 2) (hfar 0 1 (by decide)) (hfar 0 2 (by decide))
    (hfar 1 2 (by decide))

/-- **Leaf positions in a claw without one leaf.** Leaf `k` sits at `-1` when
`k = ℓ + 1 (mod 3)` and at `1` otherwise.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 3.1 (minimal forbidden induced subgraphs). -/
def leafPos (ℓ k : Fin 3) : ℝ := if (k : ℕ) = ((ℓ : ℕ) + 1) % 3 then -1 else 1

/-- **The claw is a minimal non-unit-interval graph, by unfolding.**

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 3.1 (minimal forbidden induced subgraphs). -/
theorem isMinimalNonUnitBallGraph_claw :
    IsMinimalNonUnitBallGraph 1 (completeBipartiteGraph (Fin 1) (Fin 3)) := by
  refine ⟨not_isUnitBallGraph_claw, fun s hs ↦ ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, v ∉ s := by
    by_contra h
    push Not at h
    exact hs (Set.eq_univ_of_forall h)
  rcases v with c | ℓ
  · rw [Subsingleton.elim c 0] at hv
    refine ⟨fun x ↦ Sum.elim (fun _ ↦ pt 0) (fun k : Fin 3 ↦ pt (3 * (k : ℝ))) x.1, ?_⟩
    ext ⟨x, hx⟩ ⟨y, hy⟩
    rw [unitBallGraph_adj, comap_adj]
    rcases x with x | x
    · exact absurd hx (by rw [Subsingleton.elim x 0]; exact hv)
    rcases y with y | y
    · exact absurd hy (by rw [Subsingleton.elim y 0]; exact hv)
    simp only [Function.Embedding.coe_subtype, Sum.elim_inr, dist_pt, ne_eq, Subtype.mk.injEq,
      Sum.inr.injEq, completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr,
      Bool.false_eq_true, false_and, and_false, or_self, iff_false, not_and, not_le]
    intro hxy
    have hne : (x : ℕ) ≠ y := fun e ↦ hxy (Fin.ext e)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have h1 : (x : ℝ) + 1 ≤ y := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      linarith
    · have h1 : (y : ℝ) + 1 ≤ x := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]
      linarith
  · refine ⟨fun x ↦ Sum.elim (fun _ ↦ pt 0) (fun k ↦ pt (leafPos ℓ k)) x.1, ?_⟩
    ext ⟨x, hx⟩ ⟨y, hy⟩
    rw [unitBallGraph_adj, comap_adj]
    rcases x with x | x <;> rcases y with y | y
    · simp [Subsingleton.elim x y]
    · have hyℓ : y ≠ ℓ := fun e ↦ hv (e ▸ hy)
      simp only [Function.Embedding.coe_subtype, Sum.elim_inl, Sum.elim_inr, dist_pt,
        completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr, and_self, true_or,
        iff_true]
      refine ⟨by simp, ?_⟩
      fin_cases y <;> fin_cases ℓ <;> simp_all [leafPos]
    · have hxℓ : x ≠ ℓ := fun e ↦ hv (e ▸ hx)
      simp only [Function.Embedding.coe_subtype, Sum.elim_inl, Sum.elim_inr, dist_pt,
        completeBipartiteGraph_adj, Sum.isRight_inr, Sum.isLeft_inl, and_self, or_true,
        iff_true]
      refine ⟨by simp, ?_⟩
      fin_cases x <;> fin_cases ℓ <;> simp_all [leafPos]
    · have hxℓ : x ≠ ℓ := fun e ↦ hv (e ▸ hx)
      have hyℓ : y ≠ ℓ := fun e ↦ hv (e ▸ hy)
      simp only [Function.Embedding.coe_subtype, Sum.elim_inr, dist_pt, ne_eq,
        Subtype.mk.injEq, Sum.inr.injEq, completeBipartiteGraph_adj, Sum.isLeft_inr,
        Sum.isRight_inr, Bool.false_eq_true, false_and, and_false, or_self, iff_false,
        not_and, not_le]
      intro hxy
      fin_cases x <;> fin_cases y <;> fin_cases ℓ <;> simp_all [leafPos] <;> norm_num

/-- **The path is not a minimal non-unit-interval graph**: it is a unit interval graph.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 3.1 (minimal forbidden induced subgraphs). -/
theorem not_isMinimalNonUnitBallGraph_path : ¬ IsMinimalNonUnitBallGraph 1 (pathGraph 3) :=
  fun h ↦ h.1 isUnitBallGraph_path

/-- **`K_{1,4}` is not a minimal non-unit-interval graph**: removing a leaf leaves a claw.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 3.1 (minimal forbidden induced subgraphs). -/
theorem not_isMinimalNonUnitBallGraph_star_four :
    ¬ IsMinimalNonUnitBallGraph 1 (completeBipartiteGraph (Fin 1) (Fin 4)) := by
  rintro ⟨-, h⟩
  let s : Set (Fin 1 ⊕ Fin 4) := {v | v ≠ Sum.inr 3}
  have hs : s ≠ Set.univ := fun e ↦ (e ▸ Set.mem_univ (Sum.inr 3) : Sum.inr 3 ∈ s) rfl
  obtain ⟨σ, hσ⟩ := h s hs
  let c : s := ⟨Sum.inl 0, by simp [s]⟩
  let leaf : Fin 3 → s := fun k ↦ ⟨Sum.inr k.castSucc, by simp [s, Fin.ext_iff]; omega⟩
  have hadj : ∀ k, |σ (leaf k) 0 - σ c 0| ≤ 1 := by
    intro k
    have hk : (unitBallGraph σ).Adj (leaf k) c := by
      rw [hσ, comap_adj]
      simp [leaf, c]
    rw [← dist_eq_abs]
    exact hk.2
  have hfar : ∀ k l, k ≠ l → 1 < |σ (leaf k) 0 - σ (leaf l) 0| := by
    intro k l hkl
    have hn : ¬ (unitBallGraph σ).Adj (leaf k) (leaf l) := by
      rw [hσ, comap_adj]
      simp [leaf]
    rw [unitBallGraph_adj] at hn
    push Not at hn
    rw [← dist_eq_abs]
    exact hn (by simp [leaf, Fin.ext_iff]; omega)
  exact claw_contra (hadj 0) (hadj 1) (hadj 2) (hfar 0 1 (by decide)) (hfar 0 2 (by decide))
    (hfar 1 2 (by decide))

end MathlibExtTest.Geometry.Euclidean.UnitBallGraph
