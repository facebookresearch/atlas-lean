/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ProteinStructuralAlignment

/-! # Tests for protein structural alignment as low order value optimization

Atoms are placed on the first coordinate axis, `s • e` with `e` the first unit vector, so that
distances are `|s - t|` and STRUCTAL pair scores at distances `0`, `2.24`, `4.48` and `6.72`
are `20`, `10`, `4` and `2`. The tests compute pair scores, gap counts (runs of one kind, runs of
both kinds, separated runs, and a reset by a two-gap column), STRUCTAL scores of one alignment
under two displacements, the numbers of bijective monotone correspondences of small proteins,
the all-gap and diagonal alignments, the scores of a parametrized family, non-bijective scores,
nearest-atom correspondences under two displacements, sums of squared distances (including an
alignment column with different indices), and a Procrustes superposition together with two
displacements that are not one, one of which no translation improves on.
-/

@[expose] public section

open Domains.Biology.ComputationalBiology.ProteinStructuralAlignment Cslib.Algorithms.Lean
open MathlibExt.Analysis.Optimization.LowOrderValue

namespace DomainsTest.Biology.ComputationalBiology.ProteinStructuralAlignment

/-- The first unit vector of `ℝ³`. -/
noncomputable def e : Position := EuclideanSpace.single 0 1

/-- The point `s e` of the first coordinate axis. -/
noncomputable def pt (s : ℝ) : Position := s • e

-- Atom positions are points of three-dimensional space.
example : Module.finrank ℝ Position = 3 := by simp

theorem dist_pt (s t : ℝ) : dist (pt s) (pt t) = |s - t| := by
  rw [pt, pt, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  simp [e]

/-- The translation by `s e`. -/
noncomputable def shift (s : ℝ) : Position ≃ᵃⁱ[ℝ] Position :=
  AffineIsometryEquiv.constVAdd ℝ Position (s • e)

theorem shift_pt (s t : ℝ) : shift s (pt t) = pt (s + t) := by
  simp [shift, pt, add_smul]

/-! ### Pair scores -/

example : pairScore 2.24 = 10 := by norm_num [pairScore]
example : pairScore 4.48 = 4 := by norm_num [pairScore]
example : pairScore 6.72 = 2 := by norm_num [pairScore]

/-! ### Gap counts -/

-- A run of two gaps in the second sequence, then a gap in the first: two gaps.
example : gapCount ([(some 0, none), (some 1, none), (none, some 0), (some 2, some 1)] :
    Alignment ℕ) = 2 := by decide
-- Two runs separated by an aligned pair: two gaps.
example : gapCount ([(some 0, none), (some 1, some 0), (some 2, none)] : Alignment ℕ) = 2 := by
  decide
-- One run of two gap columns: one gap.
example : gapCount ([(some 0, none), (some 1, none)] : Alignment ℕ) = 1 := by decide
-- A run of gaps in the first sequence: one gap.
example : gapCount ([(none, some 0), (none, some 1), (some 0, some 2)] : Alignment ℕ) = 1 := by
  decide
-- No gap columns: no gaps.
example : gapCount ([(some 0, some 0), (some 1, some 1)] : Alignment ℕ) = 0 := by decide
-- A column of two gaps ends a run.
example : gapCount ([(some 0, none), (none, none), (some 1, none)] : Alignment ℕ) = 2 := by
  decide
-- A gap in the first sequence, then one in the second: two gaps.
example : gapCount ([(none, some 0), (some 0, none)] : Alignment ℕ) = 2 := by decide

/-! ### STRUCTAL scores -/

/-- Three atoms at `0`, `5` and `8.96` on the axis. -/
noncomputable def a₁ : List Position := [pt 0, pt 5, pt 8.96]

/-- Two atoms at `-2.24` and `4.48` on the axis. -/
noncomputable def b₁ : List Position := [pt (-2.24), pt 4.48]

/-- Atom `0` with atom `0`, atom `1` against a gap, atom `2` with atom `1`. -/
def A₁ : Alignment ℕ := [(some 0, some 0), (some 1, none), (some 2, some 1)]

theorem isAlignment_A₁ : IsAlignment A₁ (List.range a₁.length) (List.range b₁.length) := by
  simp only [a₁, b₁, List.length_cons, List.length_nil]
  unfold IsAlignment A₁
  decide

-- Shifting `b₁` by `2.24` puts its atoms at `0` and `6.72`: distances `0` and `2.24`, one gap.
theorem structalScore_shift : structalScore a₁ b₁ (shift 2.24) A₁ = 20 := by
  have hg : gapCount A₁ = 1 := by decide
  rw [structalScore, hg]
  simp only [A₁, a₁, b₁, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, matchScore, List.getElem?_cons_zero, List.getElem?_cons_succ, shift_pt,
    dist_pt]
  norm_num [pairScore]

-- Without displacement the distances are `2.24` and `4.48`.
theorem structalScore_id : structalScore a₁ b₁ id A₁ = 4 := by
  have hg : gapCount A₁ = 1 := by decide
  rw [structalScore, hg]
  simp only [A₁, a₁, b₁, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, matchScore, List.getElem?_cons_zero, List.getElem?_cons_succ, id,
    dist_pt]
  norm_num [pairScore]

example : structalScore a₁ b₁ (shift 2.24) A₁ = 20 := structalScore_shift
example : structalScore a₁ b₁ id A₁ = 4 := structalScore_id

-- Columns with indices outside the proteins score `0`.
example : matchScore a₁ b₁ id (some 5, some 0) = 0 := by
  simp [matchScore, a₁]
example : matchScore a₁ b₁ id (some 0, some 7) = 0 := by
  simp [matchScore, a₁, b₁]

/-! ### Bijective monotone correspondences -/

-- One atom against one atom: a match, or two gap columns in either order.
example : Fintype.card (Correspondence 1 1) = 3 := by decide
-- Two atoms against one: the Delannoy number `D(2, 1) = 5`.
example : Fintype.card (Correspondence 2 1) = 5 := by decide

example : gapAlignment 2 1 = [(some 0, none), (some 1, none), (none, some 0)] := by decide
example : diagonal 2 = [(some 0, some 0), (some 1, some 1)] := by decide

/-- Displacements of `b` parametrized by translations along the axis. -/
noncomputable def ρ (x : ℝ) : Position ≃ᵃⁱ[ℝ] Position := shift x

example : dpScores a₁ b₁ ρ ⟨A₁, isAlignment_A₁⟩ 2.24 = 20 := structalScore_shift
example : dpScores a₁ b₁ ρ ⟨A₁, isAlignment_A₁⟩ 0 = 4 := by
  have h : dpScores a₁ b₁ ρ ⟨A₁, isAlignment_A₁⟩ 0 = structalScore a₁ b₁ (shift 0) A₁ := rfl
  have h0 : (⇑(shift 0) : Position → Position) = id := by
    funext p; simp [shift]
  rw [h, h0, structalScore_id]

/-! ### Non-bijective correspondences -/

/-- Two atoms at `0` and `6.72`. -/
noncomputable def a₂ : List Position := [pt 0, pt 6.72]

/-- Two atoms at `-2.24` and `4.48`. -/
noncomputable def b₂ : List Position := [pt (-2.24), pt 4.48]

theorem length_a₂ : a₂.length = 2 := rfl
theorem length_b₂ : b₂.length = 2 := rfl

/-- Both atoms of `a₂` to atom `0` of `b₂`. -/
def σ₀ : Fin a₂.length → Fin b₂.length := fun _ => ⟨0, by simp [b₂]⟩

/-- Atom `i` of `a₂` to atom `i` of `b₂`. -/
def σ₁ : Fin a₂.length → Fin b₂.length :=
  fun i => ⟨i.1, by have := i.2; simpa [a₂, b₂] using this⟩

/-- Both atoms of `a₂` to atom `1` of `b₂`. -/
def σ₂ : Fin a₂.length → Fin b₂.length := fun _ => ⟨1, by simp [b₂]⟩

theorem sum_two (f : Fin a₂.length → ℝ) :
    ∑ i, f i = f ⟨0, by simp [a₂]⟩ + f ⟨1, by simp [a₂]⟩ :=
  Fin.sum_univ_two f

-- Atom `0` at distance `2.24` from atom `0` of `b₂`; atom `1` at distance `8.96` from it.
example : nbScore a₂ b₂ id σ₀ = 10 + 20 / 17 := by
  rw [nbScore, sum_two]
  simp only [σ₀, id, a₂, b₂,
      Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ, dist_pt]
  norm_num [pairScore]

-- Atom `i` to atom `i`: distances `2.24` and `2.24`.
example : nbScore a₂ b₂ id σ₁ = 20 := by
  rw [nbScore, sum_two]
  simp only [σ₁, id, a₂, b₂,
      Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ, dist_pt]
  norm_num [pairScore]

example : nbScores a₂ b₂ ρ σ₁ 0 = 20 := by
  have h0 : (⇑(ρ 0) : Position → Position) = id := by
    funext p; simp [ρ, shift]
  change nbScore a₂ b₂ (ρ 0) σ₁ = 20
  rw [h0, nbScore, sum_two]
  simp only [σ₁, id, a₂, b₂,
      Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ, dist_pt]
  norm_num [pairScore]

-- After shifting `b₂` by `-4.48` its atoms are at `-6.72` and `0`; both atoms of `a₂` go to
-- atom `1`, at distances `0` and `6.72`.
example : nbScore a₂ b₂ (shift (-4.48)) σ₂ = 22 := by
  rw [nbScore, sum_two]
  simp only [σ₂, a₂, b₂, Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ,
    shift_pt, dist_pt]
  norm_num [pairScore]

example : nbScores a₂ b₂ ρ σ₂ (-4.48) = 22 := by
  change nbScore a₂ b₂ (shift (-4.48)) σ₂ = 22
  rw [nbScore, sum_two]
  simp only [σ₂, a₂, b₂, Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ,
    shift_pt, dist_pt]
  norm_num [pairScore]

theorem fin_two_cases (j : Fin b₂.length) :
    j = ⟨0, by simp [b₂]⟩ ∨ j = ⟨1, by simp [b₂]⟩ := by
  rcases j with ⟨_ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · simp [b₂] at hk

theorem fin_two_cases' (i : Fin a₂.length) :
    i = ⟨0, by simp [a₂]⟩ ∨ i = ⟨1, by simp [a₂]⟩ := by
  rcases i with ⟨_ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · simp [a₂] at hk

-- Without displacement, atom `i` of `a₂` is nearest to atom `i` of `b₂`.
example : IsNearest a₂ b₂ id σ₁ := by
  intro i j
  rcases fin_two_cases' i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
    simp only [σ₁, id, a₂, b₂,
        Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ, dist_pt] <;>
    norm_num [abs_of_pos, abs_of_neg]

-- Atom `1` of `a₂` is nearer to atom `1` of `b₂` than to atom `0`.
example : ¬IsNearest a₂ b₂ id σ₀ := by
  intro h
  have := h ⟨1, by simp [a₂]⟩ ⟨1, by simp [b₂]⟩
  simp only [σ₀, id, a₂, b₂,
      Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ, dist_pt] at this
  norm_num [abs_of_pos] at this

-- After shifting `b₂` by `-4.48` its atoms are at `-6.72` and `0`: atom `1` is nearest to both.
example : IsNearest a₂ b₂ (shift (-4.48)) σ₂ := by
  intro i j
  rcases fin_two_cases' i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
    simp only [σ₂, a₂, b₂,
        Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ, shift_pt,
      dist_pt] <;>
    norm_num [abs_of_pos, abs_of_neg]

-- Without displacement, atom `0` of `a₂` is nearer to atom `0` of `b₂` than to atom `1`.
example : ¬IsNearest a₂ b₂ id σ₂ := by
  intro h
  have := h ⟨0, by simp [a₂]⟩ ⟨0, by simp [b₂]⟩
  simp only [σ₂, id, a₂, b₂,
      Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ, dist_pt] at this
  norm_num [abs_of_pos, abs_of_neg] at this

/-! ### Sums of squared distances and Procrustes superpositions -/

/-- Two atoms at `0` and `24`. -/
noncomputable def a₃ : List Position := [pt 0, pt 24]

/-- Two atoms at `0` and `4`. -/
noncomputable def b₃ : List Position := [pt 0, pt 4]

/-- Atom `i` with atom `i`. -/
def A₃ : Alignment ℕ := [(some 0, some 0), (some 1, some 1)]

theorem sumSqDist_shift : sumSqDist a₃ b₃ (shift 10) A₃ = 200 := by
  simp only [sumSqDist, A₃, a₃, b₃, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ, shift_pt, dist_pt]
  norm_num

theorem sumSqDist_id : sumSqDist a₃ b₃ id A₃ = 400 := by
  simp only [sumSqDist, A₃, a₃, b₃, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ, id, dist_pt]
  norm_num

example : sumSqDist a₃ b₃ (shift 10) A₃ = 200 := sumSqDist_shift
example : sumSqDist a₃ b₃ id A₃ = 400 := sumSqDist_id
-- Gap columns and indices outside the proteins contribute nothing.
example : sumSqDist a₃ b₃ id [(some 1, some 1), (some 0, none), (some 0, some 5)] = 400 := by
  simp only [sumSqDist, a₃, b₃, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, id, dist_pt]
  norm_num
-- A column pairs atom `i` of the first protein with atom `j` of the second: `24 - 0 = 24`.
example : sumSqDist a₃ b₃ id [(some 1, some 0)] = 576 := by
  simp only [sumSqDist, a₃, b₃, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ, id, dist_pt]
  norm_num

-- The translation by `10` minimizes the sum of squared distances: for every isometry `g`,
-- `24 ≤ dist 0 (g 0) + 4 + dist (g 4) 24`, so the two distances sum to at least `20`.
example : IsProcrustesSuperposition a₃ b₃ A₃ (shift 10) := by
  intro g
  rw [sumSqDist_shift]
  have hg : dist (g (pt 0)) (g (pt 4)) = 4 := by
    rw [g.dist_map, dist_pt]; norm_num
  have htri := dist_triangle4 (pt 0) (g (pt 0)) (g (pt 4)) (pt 24)
  rw [dist_pt, hg, dist_comm (g (pt 4))] at htri
  simp only [sumSqDist, A₃, a₃, b₃, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  have hs : 20 ≤ dist (pt 0) (g (pt 0)) +
      dist (pt 24) (g (pt 4)) := by
    norm_num at htri; linarith
  nlinarith [sq_nonneg (dist (pt 0) (g (pt 0)) -
      dist (pt 24) (g (pt 4))), mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 20) hs]

-- The identity displacement is not a Procrustes superposition: `400 > 200`.
example : ¬IsProcrustesSuperposition a₃ b₃ A₃ (AffineIsometryEquiv.refl ℝ Position) := by
  intro h
  have := h (shift 10)
  rw [sumSqDist_shift, AffineIsometryEquiv.coe_refl, sumSqDist_id] at this
  norm_num at this

/-- Two atoms at `1` and `-1`. -/
noncomputable def a₄ : List Position := [pt 1, pt (-1)]

/-- Two atoms at `-1` and `1`. -/
noncomputable def b₄ : List Position := [pt (-1), pt 1]

/-- The point reflection `p ↦ -p` of `ℝ³`, an affine isometry. -/
noncomputable def reflect : Position ≃ᵃⁱ[ℝ] Position :=
  (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv

theorem reflect_pt (s : ℝ) : reflect (pt s) = pt (-s) := by
  simp [reflect, pt, neg_smul]

-- The identity leaves squared distances `4 + 4 = 8`, and `p ↦ -p` superposes `b₄` on `a₄`, so the
-- identity is not a Procrustes superposition. A translation by `v` leaves `8 + 2 ‖v‖²`, so no
-- translation improves on the identity.
example : ¬IsProcrustesSuperposition a₄ b₄ A₃ (AffineIsometryEquiv.refl ℝ Position) := by
  intro h
  have := h reflect
  simp only [sumSqDist, A₃, a₄, b₄, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ, AffineIsometryEquiv.coe_refl, id,
    reflect_pt, dist_pt] at this
  norm_num at this

end DomainsTest.Biology.ComputationalBiology.ProteinStructuralAlignment
