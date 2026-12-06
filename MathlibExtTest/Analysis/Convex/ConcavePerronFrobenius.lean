/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.ConcavePerronFrobenius
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Perron–Frobenius theory of homogeneous concave maps

* The swap map `F (x₀, x₁) = (x₁, x₀)`, a linear map with an irreducible matrix, is a
  homogeneous concave self-map of the cone that satisfies condition C2 and is continuous: a
  witness for the hypotheses of `nonlinear_perron_frobenius`, whose eigenvector is `(1, 1) / √2`
  with eigenvalue `1`.
* The identity map is a homogeneous concave self-map of the cone, continuous, that fails
  condition C2 and has eigenvectors in the cone that are not proportional: condition C2 cannot be
  dropped from uniqueness.
* In dimension one, `F = 0` is a continuous homogeneous concave self-map of the cone that satisfies
  condition C2 but has no eigenvector with positive entries and a positive eigenvalue: the theorem
  needs at least two coordinates.
* The two-layer network with both layers complete on two nodes is M-connected; on three nodes,
  the cycle `0 → 1 → 2 → 0` in one layer and the reverse cycle in the other give two strongly
  connected layers that are not M-connected.
* One step of the shifted power iteration of the swap map.
-/

open Matrix Filter Topology ConcavePerronFrobenius

namespace MathlibExtTest.Analysis.Convex.ConcavePerronFrobenius

/-- The swap matrix on two coordinates. -/
def swap : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 0 else 1

theorem swap_nonneg (i j : Fin 2) : 0 ≤ swap i j := by
  fin_cases i <;> fin_cases j <;> simp [swap]

theorem swap_mulVec (x : Fin 2 → ℝ) : swap *ᵥ x = ![x 1, x 0] := by
  ext i; fin_cases i <;> simp [swap, mulVec, dotProduct, Fin.sum_univ_two]

/-- The linear map `x ↦ swap x` is a homogeneous concave self-map of the cone. -/
theorem isConcaveHomogeneous_swap : IsConcaveHomogeneous (fun x : Fin 2 → ℝ => swap *ᵥ x) where
  nonneg x hx i := by
    change 0 ≤ ∑ j, swap i j * x j
    exact Finset.sum_nonneg fun j _ => mul_nonneg (swap_nonneg i j) (hx j)
  homogeneous x _ c _ := mulVec_smul swap c x
  concave := ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => le_of_eq (by
    simp only [mulVec_add, mulVec_smul])⟩

/-- The swap map satisfies condition C2. -/
theorem satisfiesC2_swap : SatisfiesC2 (fun x : Fin 2 → ℝ => swap *ᵥ x) := by
  intro J hJ hJu
  obtain ⟨j, hj⟩ := hJ
  obtain ⟨i, hi⟩ : ∃ i, i ∉ J := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hJu (Finset.eq_univ_of_forall h)
  refine ⟨i, hi, ?_⟩
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  change 0 < (swap *ᵥ indicatorVec J) i
  rw [swap_mulVec]
  fin_cases i <;> fin_cases j <;> simp_all [indicatorVec]

theorem continuousOn_swap : ContinuousOn (fun x : Fin 2 → ℝ => swap *ᵥ x) (Set.Ici 0) := by
  have h : Continuous fun x : Fin 2 → ℝ => swap *ᵥ x := continuous_pi fun i =>
    (continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j) :
      Continuous fun x : Fin 2 → ℝ => ∑ j, swap i j * x j)
  exact h.continuousOn

/-- The theorem applies to the swap map. -/
example : ∃ z : Fin 2 → ℝ, ∃ μ : ℝ, (∀ i, 0 < z i) ∧ ∑ i, z i ^ 2 = 1 ∧
    swap *ᵥ z = μ • z ∧ 0 < μ := by
  obtain ⟨z, μ, hz, hz1, hFz, hμ, -⟩ :=
    isConcaveHomogeneous_swap.nonlinear_perron_frobenius satisfiesC2_swap continuousOn_swap
  exact ⟨z, μ, hz, hz1, hFz, hμ⟩

/-- Its Perron eigenvector is `(1, 1) / √2`, with eigenvalue `1`. -/
example : swap *ᵥ ![1 / √2, 1 / √2] = (1 : ℝ) • ![1 / √2, 1 / √2] := by
  rw [swap_mulVec, one_smul]; ext i; fin_cases i <;> rfl

/-- The identity map is a homogeneous concave self-map of the cone, and continuous. -/
example : IsConcaveHomogeneous (fun x : Fin 2 → ℝ => x) ∧
    ContinuousOn (fun x : Fin 2 → ℝ => x) (Set.Ici 0) :=
  ⟨⟨fun _ hx => hx, fun _ _ _ _ => rfl, concaveOn_id (convex_Ici 0)⟩, continuousOn_id⟩

/-- The identity map fails condition C2. -/
example : ¬ SatisfiesC2 (fun x : Fin 2 → ℝ => x) := by
  intro h
  obtain ⟨i, hi, hpos⟩ := h {0} (Finset.singleton_nonempty 0) (by decide)
  simp [indicatorVec, hi] at hpos

/-- The identity map has the non-proportional eigenvectors `(1, 0)` and `(0, 1)` in the cone. -/
example : (fun x : Fin 2 → ℝ => x) ![1, 0] = (1 : ℝ) • ![1, 0] ∧
    (fun x : Fin 2 → ℝ => x) ![0, 1] = (1 : ℝ) • ![0, 1] ∧
    ∀ t : ℝ, ![(1 : ℝ), 0] ≠ t • ![0, 1] := by
  refine ⟨by simp, by simp, fun t h => ?_⟩
  have := congr_fun h 0
  simp at this

/-! ### Dimension one -/

/-- In dimension one, `F = 0` is a continuous homogeneous concave self-map of the cone that
satisfies condition C2, but no eigenvector with positive entries has a positive eigenvalue. -/
example : IsConcaveHomogeneous (fun _ : Fin 1 → ℝ => (0 : Fin 1 → ℝ)) ∧
    SatisfiesC2 (fun _ : Fin 1 → ℝ => (0 : Fin 1 → ℝ)) ∧
    ContinuousOn (fun _ : Fin 1 → ℝ => (0 : Fin 1 → ℝ)) (Set.Ici 0) ∧
    ¬ ∃ z : Fin 1 → ℝ, ∃ μ : ℝ, (∀ i, 0 < z i) ∧ (0 : Fin 1 → ℝ) = μ • z ∧ 0 < μ := by
  refine ⟨⟨fun _ _ => le_rfl, fun _ _ _ _ => by simp,
    ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ => by simp⟩⟩, ?_, continuousOn_const, ?_⟩
  · intro J hJ hJu
    obtain ⟨j, hj⟩ := hJ
    exact absurd (Finset.eq_univ_of_forall fun u => by rwa [Subsingleton.elim u j]) hJu
  · rintro ⟨z, μ, hz, hFz, hμ⟩
    have := congr_fun hFz 0
    simp at this
    rcases this with h | h
    · linarith
    · linarith [hz 0]

/-! ### M-connectivity -/

/-- Two nodes acting on each other in both layers: M-connected. -/
theorem isMConnected_swap : IsMConnected swap swap := by
  refine isMConnected_of_intersection fun a b => ?_
  by_cases hab : a = b
  · subst hab; exact Relation.ReflTransGen.refl
  · refine Relation.ReflTransGen.single ⟨?_, ?_⟩ <;>
      fin_cases a <;> fin_cases b <;> simp_all [swap]

/-- The swap matrix is irreducible. -/
example : swap.IsIrreducible := isMConnected_swap.isIrreducible_left swap_nonneg

/-- The cycle `0 → 1 → 2 → 0`: `j` acts on `j + 1`. -/
def cycleUp : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if i = j + 1 then 1 else 0

/-- The reverse cycle `0 → 2 → 1 → 0`: `j` acts on `j - 1`. -/
def cycleDown : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if i + 1 = j then 1 else 0

theorem up_one (a : Fin 3) : Relation.ReflTransGen (fun j i => 0 < cycleUp i j) a (a + 1) :=
  Relation.ReflTransGen.single (by simp [cycleUp])

theorem up_two (a : Fin 3) :
    Relation.ReflTransGen (fun j i => 0 < cycleUp i j) a (a + 1 + 1) :=
  (up_one a).tail (by simp [cycleUp])

theorem down_one (a : Fin 3) :
    Relation.ReflTransGen (fun j i => 0 < cycleDown i j) (a + 1) a :=
  Relation.ReflTransGen.single (by simp [cycleDown])

theorem down_two (a : Fin 3) :
    Relation.ReflTransGen (fun j i => 0 < cycleDown i j) (a + 1 + 1) a :=
  (Relation.ReflTransGen.single (b := a + 1) (by simp [cycleDown])).tail (by simp [cycleDown])

/-- Both layers are strongly connected. -/
example (a b : Fin 3) : Relation.ReflTransGen (fun j i => 0 < cycleUp i j) a b ∧
    Relation.ReflTransGen (fun j i => 0 < cycleDown i j) a b := by
  fin_cases a <;> fin_cases b
  · exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  · exact ⟨up_one 0, down_two 1⟩
  · exact ⟨up_two 0, down_one 2⟩
  · exact ⟨up_two 1, down_one 0⟩
  · exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  · exact ⟨up_one 1, down_two 2⟩
  · exact ⟨up_one 2, down_two 0⟩
  · exact ⟨up_two 2, down_one 1⟩
  · exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

/-- ... but the network is not M-connected: no node outside `{0}` is acted on by `0` in both
layers. -/
example : ¬ IsMConnected cycleUp cycleDown := by
  intro h
  obtain ⟨i, hi, j₁, hj₁, j₂, hj₂, h₁, h₂⟩ :=
    h.exists_both {0} (Set.singleton_nonempty 0) (fun hu => by
      have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := hu ▸ Set.mem_univ 1
      simp at this)
  simp only [Set.mem_singleton_iff] at hi hj₁ hj₂
  subst hj₁ hj₂
  fin_cases i <;> simp_all [cycleUp, cycleDown]

/-! ### The shifted power iteration -/

/-- One step from `(1, 0)` with shift `1`: `(swap (1, 0) + (1, 0)) / ‖·‖₂ = (1, 1) / √2`. -/
example : shiftedPowerIter (fun x : Fin 2 → ℝ => swap *ᵥ x) 1 ![1, 0] 1 =
    (√2)⁻¹ • ![1, 1] := by
  have h : swap *ᵥ ![(1 : ℝ), 0] + (1 : ℝ) • ![1, 0] = ![1, 1] := by
    rw [swap_mulVec]; ext i; fin_cases i <;> simp
  simp only [shiftedPowerIter, h, l2Normalize, Fin.sum_univ_two]
  norm_num

end MathlibExtTest.Analysis.Convex.ConcavePerronFrobenius
