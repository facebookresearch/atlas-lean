/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WeightedProjectiveSimplexIDPAlmostIDPExactlyTwoHeightTwo
import Mathlib.Analysis.Convex.Combination

/-!
# Tests for the two Hilbert basis exceptions

For the interior parameter `n = 3`, the height-two slice has cardinality two, and all slices
above height two are empty. For `n = 2`, concrete checks of the cone lattice points and Hilbert
basis elements: a height-two cone lattice point, a vertex that is a Hilbert basis element, and a
height-two multiple of that vertex that is a cone lattice point but not a Hilbert basis element.
-/

namespace MathlibExtTest.Combinatorics.WeightedProjectiveSimplexIDPAlmostIDPExactlyTwoHeightTwo

open MetaMathlibExt

example : Set.ncard {a ∈ hilbertBasis (weightedSimplex (almostIDPWeights 3)) | a.1 = 2} = 2 := by
  have h := almostIDP_exactly_two_height_two 3 (by decide)
  have heq : {a ∈ hilbertBasis (weightedSimplex (almostIDPWeights 3)) | a.1 = 2} =
      {a ∈ hilbertBasis (weightedSimplex (almostIDPWeights 3)) | 1 < a.1} := by
    ext a
    constructor
    · rintro ⟨ha, hk⟩
      exact ⟨ha, by omega⟩
    · rintro ⟨ha, hk⟩
      exact ⟨ha, h.2 a ha hk⟩
  rw [heq]
  exact h.1

example : {a ∈ hilbertBasis (weightedSimplex (almostIDPWeights 3)) | 2 < a.1} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  rintro a ⟨ha, hk⟩
  have h := (almostIDP_exactly_two_height_two 3 (by decide)).2 a ha (by omega)
  omega

/-- A cone lattice point of height zero is zero. -/
private theorem eq_zero_of_height_zero {n : ℕ} {q : Fin n → ℕ} {a : ℕ × (Fin n → ℤ)}
    (ha : IsConeLatticePoint (weightedSimplex q) a) (h : a.1 = 0) : a = 0 := by
  obtain ⟨y, _, hy⟩ := ha
  apply Prod.ext h
  funext i
  have := congrFun hy i
  simpa [h] using this

/-- The vertex `e₀` of the simplex is a cone lattice point at height one. -/
private theorem vertex_mem :
    IsConeLatticePoint (weightedSimplex (almostIDPWeights 2)) (1, Pi.single 0 1) := by
  show IsLatticePoint (polytopeDilate 1 _) _
  rw [polytopeDilate_one]
  unfold IsLatticePoint weightedSimplex
  apply subset_convexHull
  left
  refine ⟨0, ?_⟩
  funext j
  by_cases hj : j = 0 <;> simp [hj]

/-- `(2, (0, 0, 0, -2, -7, -10))` is a cone lattice point for `n = 2`: its slice point
`(0, 0, 0, -1, -7/2, -5)` is the convex combination of the vertices with weight `7/40` on
`-q = (-1, -1, -1, -6, -20, -30)` and weights `7/40, 7/40, 7/40, 1/20, 0, 1/4` on `e₀, …, e₅`. -/
example : IsConeLatticePoint (weightedSimplex (almostIDPWeights 2))
    (2, ![0, 0, 0, -2, -7, -10]) := by
  refine ⟨fun j => ((![0, 0, 0, -2, -7, -10] : Fin 6 → ℤ) j : ℝ) / 2, ?_, ?_⟩
  · let μ : Fin 6 → ℝ := ![7 / 40, 7 / 40, 7 / 40, 1 / 20, 0, 1 / 4]
    let w : Option (Fin (2 * 2 + 2)) → ℝ := fun o => o.elim (7 / 40) μ
    let v : Option (Fin (2 * 2 + 2)) → (Fin (2 * 2 + 2) → ℝ) := fun o =>
      o.elim (fun i => -(almostIDPWeights 2 i : ℝ)) (fun i => Pi.single i 1)
    have hw0 : ∀ o ∈ Finset.univ, 0 ≤ w o := by
      intro o _
      rcases o with _ | i
      · norm_num [w]
      · fin_cases i <;> norm_num [w, μ]
    have hw1 : ∑ o, w o = 1 := by
      simp only [Fintype.sum_option, w, μ, Option.elim, Fin.sum_univ_succ, Fin.sum_univ_zero]
      norm_num
    have hv : ∀ o ∈ Finset.univ, v o ∈ (Set.range (fun i : Fin (2 * 2 + 2) => Pi.single i (1 : ℝ)) ∪
        {fun i => -(almostIDPWeights 2 i : ℝ)}) := by
      intro o _
      rcases o with _ | i
      · exact Or.inr rfl
      · exact Or.inl ⟨i, rfl⟩
    have hmem := Convex.sum_mem (convex_convexHull ℝ _) hw0 hw1
      (fun o ho => subset_convexHull ℝ _ (hv o ho))
    unfold weightedSimplex
    convert hmem using 1
    funext j
    simp only [Finset.sum_apply, Fintype.sum_option, Pi.smul_apply, smul_eq_mul, w, v, μ,
      Option.elim, Fin.sum_univ_succ, Fin.sum_univ_zero]
    fin_cases j <;> simp [almostIDPWeights] <;> norm_num
  · funext j
    simp only
    push_cast
    ring

/-- The vertex `(1, e₀)` is a Hilbert basis element: a decomposition splits its height `1` into
`1 + 0`, and a cone lattice point of height zero is zero. -/
example : IsHilbertBasisElement (weightedSimplex (almostIDPWeights 2)) (1, Pi.single 0 1) := by
  refine ⟨vertex_mem, fun h => by simpa using congrArg Prod.fst h, ?_⟩
  intro b c hb hc hbc
  have h1 : b.1 + c.1 = 1 := by simpa using (congrArg Prod.fst hbc).symm
  rcases Nat.add_eq_one_iff.1 h1 with ⟨hb0, -⟩ | ⟨-, hc0⟩
  · exact Or.inl (eq_zero_of_height_zero hb hb0)
  · exact Or.inr (eq_zero_of_height_zero hc hc0)

/-- `(2, 2 e₀)` is a cone lattice point but not a Hilbert basis element: it is
`(1, e₀) + (1, e₀)`. -/
example : IsConeLatticePoint (weightedSimplex (almostIDPWeights 2)) (2, Pi.single 0 2) ∧
    ¬ IsHilbertBasisElement (weightedSimplex (almostIDPWeights 2)) (2, Pi.single 0 2) := by
  have hsum : ((2, Pi.single 0 2) : ℕ × (Fin (2 * 2 + 2) → ℤ)) =
      (1, Pi.single 0 1) + (1, Pi.single 0 1) := by
    refine Prod.ext rfl ?_
    funext j
    by_cases hj : j = 0 <;> simp [hj]
  refine ⟨?_, fun ⟨_, _, h⟩ => ?_⟩
  · refine ⟨Pi.single 0 1, subset_convexHull ℝ _ (Or.inl ⟨0, rfl⟩), ?_⟩
    funext j
    by_cases hj : j = 0 <;> simp [hj]
  · rcases h _ _ vertex_mem vertex_mem hsum with h | h <;>
      simpa using congrArg Prod.fst h

end MathlibExtTest.Combinatorics.WeightedProjectiveSimplexIDPAlmostIDPExactlyTwoHeightTwo
