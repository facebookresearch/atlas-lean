/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.MonotonePolygons
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests of projected chains, cyclic boundaries, and reflex corners -/

open Cslib.Algorithms.Lean.Geometry.MonotonePolygons
open Cslib.Planning.MotionPlanning (plane)
open Set

private noncomputable def a : plane := !₂[0, 0]
private noncomputable def b : plane := !₂[1, 0]
private noncomputable def c : plane := !₂[1, 1]
private noncomputable def d : plane := !₂[0, 1]

private theorem vertical_ne_zero : vertical ≠ 0 := by
  intro h
  have hy := congrArg (fun p : plane ↦ p 1) h
  norm_num [vertical] at hy

-- Equal consecutive projections are allowed, as is traversing the same chain the other way.
example : IsMonotoneChain vertical [a, b, c] ∧ IsMonotoneChain vertical [c, b, a] := by
  norm_num [IsMonotoneChain, vertical_ne_zero, IncreasingAlong, project_vertical,
    List.pairwise_cons, a, b, c, List.reverse_cons]

-- Rising and then descending is not monotone in either order.
example : ¬ IsMonotoneChain vertical [a, c, b] := by
  norm_num [IsMonotoneChain, IncreasingAlong, project_vertical, List.pairwise_cons,
    a, b, c, List.reverse_cons]

-- The split uses both arcs of the square with a change of starting vertex.
example : IsMonotoneBoundary vertical [c, d, a, b] := by
  refine ⟨vertical_ne_zero, 2, a, c, [b], [d], ?_, by rfl, ?_, ?_⟩
  · intro h
    have hy := congrArg (fun p : plane ↦ p 1) h
    norm_num [a, c] at hy
  · norm_num [IncreasingAlong, project_vertical, List.pairwise_cons, a, b, c]
  · norm_num [IncreasingAlong, project_vertical, List.pairwise_cons, a, c, d]

private noncomputable def hex₂ : plane := !₂[1, 2]
private noncomputable def hex₃ : plane := !₂[0, 3]
private noncomputable def hex₄ : plane := !₂[-1, 2]
private noncomputable def hex₅ : plane := !₂[-1, 1]

-- The second arc has two interior vertices, listed high-to-low before reversal.
private theorem hex_monotone : IsMonotoneBoundary vertical [a, c, hex₂, hex₃, hex₄, hex₅] := by
  refine ⟨vertical_ne_zero, 0, a, hex₃, [c, hex₂], [hex₄, hex₅], ?_, by rfl, ?_, ?_⟩
  · intro h
    have hy := congrArg (fun p : plane ↦ p 1) h
    norm_num [a, hex₃] at hy
  · norm_num [IncreasingAlong, project_vertical, List.pairwise_cons, a, c, hex₂, hex₃]
  · norm_num [IncreasingAlong, project_vertical, List.pairwise_cons, a, hex₃, hex₄, hex₅]

private noncomputable def dart₁ : plane := !₂[2, 3]
private noncomputable def dart₃ : plane := !₂[-2, 3]

-- Exhaust the three possible cuts after each rotation of the dart's four heights.
private theorem dart_no_split (k : ℕ) (hk : k < 4) (s t : ℝ) (f r : List ℝ)
    (h : ([0, 3, 1, 3] : List ℝ).rotate k = s :: (f ++ t :: r))
    (hf : (s :: (f ++ [t])).Pairwise (· ≤ ·))
    (hr : (s :: (r.reverse ++ [t])).Pairwise (· ≤ ·)) : False := by
  have hlen : f.length + r.length + 2 = 4 := by
    have hl := congrArg List.length h
    simp only [List.length_rotate, List.length_cons, List.length_nil, List.length_append] at hl
    omega
  rcases f with _ | ⟨u, _ | ⟨v, _ | ⟨w, ws⟩⟩⟩
  · interval_cases k <;> simp [List.rotate] at h <;>
      obtain ⟨rfl, rfl, rfl⟩ := h <;> norm_num [List.pairwise_cons] at *
  · interval_cases k <;> simp [List.rotate] at h <;>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h <;> norm_num [List.pairwise_cons] at hf
  · interval_cases k <;> simp [List.rotate] at h <;>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h <;> norm_num [List.pairwise_cons] at hf
  · simp only [List.length_cons] at hlen
    omega

private theorem pairwise_heights {l : List plane} (h : IncreasingAlong vertical l) :
    (l.map fun p => p 1).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  simpa only [IncreasingAlong, project_vertical] using h

private theorem dart_not_monotone : ¬ IsMonotoneBoundary vertical [a, dart₁, d, dart₃] := by
  rintro ⟨_, k, s, t, front, back, _, h, hf, hr⟩
  let height := fun p : plane ↦ p 1
  have hm := congrArg (List.map height) h
  simp only [List.map_rotate, List.map_cons, List.map_append, List.map_nil, height] at hm
  have heights : ([a 1, dart₁ 1, d 1, dart₃ 1] : List ℝ) = [0, 3, 1, 3] := by
    norm_num [a, dart₁, d, dart₃]
  rw [heights, ← List.rotate_mod] at hm
  have hf' : ((s 1) :: (front.map height ++ [t 1])).Pairwise (· ≤ ·) := by
    simpa only [List.map_cons, List.map_append, List.map_nil, height] using pairwise_heights hf
  have hr' : ((s 1) :: ((back.map height).reverse ++ [t 1])).Pairwise (· ≤ ·) := by
    simpa only [List.map_cons, List.map_append, List.map_nil, List.map_reverse, height] using
      pairwise_heights hr
  exact dart_no_split (k % 4) (Nat.mod_lt _ (by decide)) _ _ _ _ hm hf' hr'

open Cslib.Planning.MotionPlanning.PolygonalWorkspace (Poly)

-- The polygon-level wrappers preserve the nontrivial positive and negative boundary cases.
example (P : Poly) (h : P.vertices = [a, c, hex₂, hex₃, hex₄, hex₅]) : IsYMonotone P := by
  simpa only [IsYMonotone, IsMonotone, h] using hex_monotone

example (P : Poly) (h : P.vertices = [a, dart₁, d, dart₃]) : ¬ IsMonotone P vertical := by
  simpa only [IsMonotone, h] using dart_not_monotone

private theorem get_of_list_eq {l r : List plane} (h : l = r) (i : Fin l.length) :
    l.get i = r.get ⟨i.val, by simpa only [← h] using i.isLt⟩ := by
  subst r
  rfl

-- At index zero the predecessor wraps to index three; height is coordinate one.
example (P : Poly) (p₀ p₁ p₂ p₃ : plane) (h : P.vertices = [p₀, p₁, p₂, p₃]) :
    IsInteriorCusp P ⟨0, by simp [h]⟩ ↔
      ReflexCorner P.region p₃ p₀ p₁ ∧ HeightExtremum (p₃ 1) (p₀ 1) (p₁ 1) := by
  have hl : P.vertices.length = 4 := by simp [h]
  let i : Fin P.vertices.length := ⟨0, by omega⟩
  let j : Fin P.vertices.length := ⟨3, by omega⟩
  let k : Fin P.vertices.length := ⟨1, by omega⟩
  have hp : (finRotate _).symm i = j := by
    apply Fin.ext
    rw [finRotate_symm_apply, Fin.val_sub]
    simp [i, j, hl]
  have hn : finRotate _ i = k := by
    apply Fin.ext
    rw [finRotate_apply, Fin.val_add]
    simp [i, k, hl]
  change IsInteriorCusp P i ↔ _
  unfold IsInteriorCusp
  simp only [hp, hn, get_of_list_eq h, i, j, k]
  rfl

-- At the last index the successor wraps to zero.
example (P : Poly) (p₀ p₁ p₂ p₃ : plane) (h : P.vertices = [p₀, p₁, p₂, p₃]) :
    IsInteriorCusp P ⟨3, by simp [h]⟩ ↔
      ReflexCorner P.region p₂ p₃ p₀ ∧ HeightExtremum (p₂ 1) (p₃ 1) (p₀ 1) := by
  have hl : P.vertices.length = 4 := by simp [h]
  let i : Fin P.vertices.length := ⟨3, by omega⟩
  let j : Fin P.vertices.length := ⟨2, by omega⟩
  let k : Fin P.vertices.length := ⟨0, by omega⟩
  have hp : (finRotate _).symm i = j := by
    apply Fin.ext
    rw [finRotate_symm_apply, Fin.val_sub]
    simp [i, j, hl]
  have hn : finRotate _ i = k := by
    apply Fin.ext
    rw [finRotate_apply, Fin.val_add]
    simp [i, k, hl]
  change IsInteriorCusp P i ↔ _
  unfold IsInteriorCusp
  simp only [hp, hn, get_of_list_eq h, i, j, k]
  rfl

-- A tie with only one neighbor still counts as a weak extremum; a middle height does not.
example : HeightExtremum 0 0 1 ∧ HeightExtremum 2 2 1 ∧ ¬ HeightExtremum 0 1 2 := by
  norm_num [HeightExtremum]

private theorem not_collinear : ¬ Collinear ℝ ({b, a, d} : Set plane) := by
  intro h
  rw [collinear_iff_of_mem (p₀ := a) (by simp)] at h
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, hr⟩ := hu b (by simp)
  obtain ⟨s, hs⟩ := hu d (by simp)
  have h₀ := congrArg (fun p : plane ↦ p 0) hr
  have h₁ := congrArg (fun p : plane ↦ p 1) hr
  have h₂ := congrArg (fun p : plane ↦ p 0) hs
  have h₃ := congrArg (fun p : plane ↦ p 1) hs
  norm_num [a, b, d] at h₀ h₁ h₂ h₃
  have hr0 : r ≠ 0 := by
    intro hz
    simp [hz] at h₀
  have hzero := h₁.resolve_left hr0
  simp [hzero] at h₃

-- The same two rays make a reflex corner when the open first quadrant is exterior.
example : ReflexCorner {p : plane | p 0 ≤ 0 ∨ p 1 ≤ 0} b a d := by
  refine ⟨not_collinear, 1, by norm_num, ?_⟩
  intro t ht
  have ht0 := ht.1
  simpa [a, b, d, not_le] using And.intro ht0 ht0

-- The two rays make a convex corner instead if that quadrant is the interior.
example : ¬ ReflexCorner {p : plane | 0 ≤ p 0 ∧ 0 ≤ p 1} b a d := by
  rintro ⟨_, ε, hε, h⟩
  have hhalf : ε / 2 ∈ Ioo (0 : ℝ) ε := ⟨by linarith, by linarith⟩
  apply h (ε / 2) hhalf
  have hpos : 0 ≤ ε / 2 := by linarith
  simpa [a, b, d] using And.intro hpos hpos

-- Collinearity rules out a reflex corner, even if the region is empty.
example : ¬ ReflexCorner ∅ b a b := by
  intro h
  exact h.1 (by simpa [Set.insert_comm] using (collinear_pair (k := ℝ) a b))
