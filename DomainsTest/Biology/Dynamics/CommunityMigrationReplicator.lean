/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.CommunityMigrationReplicator
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Dynamics.CommunityMigrationReplicator`

* The Hawk–Dove game of Govaert, Zino and Tegling's case study, with payoffs `(a, b, c, d) =
  (1, 7, 5, 6)` and interior evolutionarily stable state `p = (1/5, 4/5)`, on two communities with
  their interaction matrix `W = [[7/10, 3/10], [3/10, 3/10]]` and constant migration rates `1`:
  every hypothesis of `isLocallySuperior_stable` holds, and the balanced state `x_{ih} = p_i / 2`
  is a solution whose densities stay `1/2`.
* An equilibrium without the density bound: on three communities in a path,
  `W = [[1, 1, 0], [1, 1, 1], [0, 1, 1]]`, with no migration, community `1` empty, community `0`
  playing only action `0` with mass `a` and community `2` only action `1` with mass `1 - a`. For
  every `δ > 0` such a state with `‖y - p‖ < δ` is a solution whose population state does not tend
  to `p`; its population state is mixed but not a restricted Nash equilibrium; the composition
  of community `0` is `(1, 0) ≠ y`; and its densities converge although `x ≠ y ηᵀ`.
-/

namespace DomainsTest.Biology.Dynamics.CommunityMigrationReplicator

open Domains.Biology.Dynamics.CommunityMigrationReplicator Matrix Filter Topology
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted (IsLocallySuperior)

/-- The Hawk–Dove payoffs `(a, b, c, d) = (1, 7, 5, 6)` of the case study. -/
def hawkDove : Matrix (Fin 2) (Fin 2) ℝ := !![1, 7; 5, 6]

/-- The interior evolutionarily stable state `(1/5, 4/5)` of `hawkDove`. -/
noncomputable def hawkDoveESS : Fin 2 → ℝ := ![1 / 5, 4 / 5]

theorem hawkDove_isLocallySuperior : IsLocallySuperior hawkDove hawkDoveESS := by
  refine ⟨⟨fun i => by fin_cases i <;> norm_num [hawkDoveESS],
    by norm_num [hawkDoveESS, Fin.sum_univ_two]⟩, Eventually.of_forall fun y hy hne => ?_⟩
  have h1 : y 1 = 1 - y 0 := by
    have := hy.2
    simp only [Fin.sum_univ_two] at this
    linarith
  have h0 : y 0 ≠ 1 / 5 := fun h => hne (funext fun i => by
    fin_cases i
    · simp [hawkDoveESS, h]
    · simp [hawkDoveESS, h1, h]
      norm_num)
  have hsq : 0 < (y 0 - 1 / 5) ^ 2 := by
    have : y 0 - 1 / 5 ≠ 0 := sub_ne_zero.2 h0
    positivity
  simp only [dotProduct, mulVec, Fin.sum_univ_two, hawkDove, hawkDoveESS, h1]
  simp
  nlinarith

/-- The two-community interaction matrix of the case study. -/
noncomputable def W2 : Matrix (Fin 2) (Fin 2) ℝ := !![7 / 10, 3 / 10; 3 / 10, 3 / 10]

theorem W2_isIrreducible : W2.IsIrreducible := by
  refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [W2], fun i j => ?_⟩
  let : Quiver (Fin 2) := Matrix.toQuiver W2
  have he : ∀ a b : Fin 2, (a ⟶ b) := fun a b => ⟨by fin_cases a <;> fin_cases b <;> norm_num [W2]⟩
  exact ⟨Quiver.Path.nil.cons (he i j), by simp⟩

theorem W2_diag (h : Fin 2) : 0 < W2 h h := by fin_cases h <;> norm_num [W2]

theorem W2_symm : W2ᵀ = W2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W2]

/-- The balanced state `x_{ih} = p_i / 2`. -/
noncomputable def balanced : ℝ → Fin 2 → Fin 2 → ℝ := fun _ i _ => hawkDoveESS i / 2

theorem balanced_isSolution :
    IsSolution W2 (fun v => hawkDove *ᵥ v) (fun _ _ _ => 1) balanced := by
  have hf : ∀ i h, field W2 (fun v => hawkDove *ᵥ v) (fun _ _ => 1) (balanced 0) i h = 0 := by
    intro i h
    fin_cases i <;> fin_cases h <;>
      simp [field, balanced, Fin.sum_univ_two, hawkDoveESS, hawkDove, W2, mulVec, dotProduct] <;>
      norm_num
  refine ⟨fun t _ i h => ?_, fun t _ i h => ?_, fun t _ => ?_⟩
  · rw [show balanced t = balanced 0 from rfl, hf]
    exact hasDerivAt_const t _
  · fin_cases i <;> norm_num [balanced, hawkDoveESS]
  · norm_num [balanced, hawkDoveESS, Fin.sum_univ_two]

-- Every hypothesis of the theorem holds together, with densities `1/2`: clause 3 applies.
example : Tendsto (fun t => fun i => ∑ h, balanced t i h) atTop (𝓝 hawkDoveESS) :=
  (isLocallySuperior_stable W2_isIrreducible W2_diag W2_symm hawkDove_isLocallySuperior
    (fun _ _ _ => 1)).2.2 (fun i => by fin_cases i <;> norm_num [hawkDoveESS]) (1 / 2)
    (by norm_num) balanced balanced_isSolution
    (fun t _ h => by fin_cases h <;> norm_num [balanced, hawkDoveESS, Fin.sum_univ_two])
    (fun i => by fin_cases i <;> norm_num [balanced, hawkDoveESS, Fin.sum_univ_two])

/-- Three communities in a path. -/
def W3 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 1, 1, 1; 0, 1, 1]

theorem W3_isIrreducible : W3.IsIrreducible := by
  refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [W3], fun i j => ?_⟩
  let : Quiver (Fin 3) := Matrix.toQuiver W3
  have e : ∀ a b : Fin 3, 0 < W3 a b → (a ⟶ b) := fun a b h => ⟨h⟩
  have e01 := e 0 1 (by norm_num [W3])
  have e10 := e 1 0 (by norm_num [W3])
  have e12 := e 1 2 (by norm_num [W3])
  have e21 := e 2 1 (by norm_num [W3])
  have ee : ∀ a : Fin 3, (a ⟶ a) := fun a => e a a (by fin_cases a <;> norm_num [W3])
  fin_cases i <;> fin_cases j
  · exact ⟨Quiver.Path.nil.cons (ee 0), by simp⟩
  · exact ⟨Quiver.Path.nil.cons e01, by simp⟩
  · exact ⟨(Quiver.Path.nil.cons e01).cons e12, by simp⟩
  · exact ⟨Quiver.Path.nil.cons e10, by simp⟩
  · exact ⟨Quiver.Path.nil.cons (ee 1), by simp⟩
  · exact ⟨Quiver.Path.nil.cons e12, by simp⟩
  · exact ⟨(Quiver.Path.nil.cons e21).cons e10, by simp⟩
  · exact ⟨Quiver.Path.nil.cons e21, by simp⟩
  · exact ⟨Quiver.Path.nil.cons (ee 2), by simp⟩

theorem W3_diag (h : Fin 3) : 0 < W3 h h := by fin_cases h <;> norm_num [W3]

theorem W3_symm : W3ᵀ = W3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W3]

/-- Community `0` plays action `0` with mass `a`, community `2` plays action `1` with mass
`1 - a`, community `1` is empty. -/
def separated (a : ℝ) : Fin 2 → Fin 3 → ℝ := ![![a, 0, 0], ![0, 0, 1 - a]]

theorem separated_isSolution {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IsSolution W3 (fun v => hawkDove *ᵥ v) (fun _ _ _ => 0) fun _ => separated a := by
  have hf : ∀ i h, field W3 (fun v => hawkDove *ᵥ v) (fun _ _ => 0) (separated a) i h = 0 := by
    intro i h
    fin_cases i <;> fin_cases h <;>
      simp [field, separated, Fin.sum_univ_two, Fin.sum_univ_three, W3, hawkDove, mulVec,
        dotProduct]
  refine ⟨fun t _ i h => ?_, fun t _ i h => ?_, fun t _ => ?_⟩
  · rw [hf]
    exact hasDerivAt_const t _
  · fin_cases i <;> fin_cases h <;> simp [separated, ha0]
    linarith
  · simp [separated, Fin.sum_univ_two, Fin.sum_univ_three]

-- Without the density bound the population state need not approach the interior ESS: for
-- every `δ > 0` a solution starts within `δ` of `p` and stays at a state `≠ p`.
example (δ : ℝ) (hδ : 0 < δ) : ∃ x : ℝ → Fin 2 → Fin 3 → ℝ,
    IsSolution W3 (fun v => hawkDove *ᵥ v) (fun _ _ _ => 0) x ∧
      ‖(fun i => ∑ h, x 0 i h) - hawkDoveESS‖ < δ ∧
        ¬ Tendsto (fun t => fun i => ∑ h, x t i h) atTop (𝓝 hawkDoveESS) := by
  set η := min (δ / 2) (1 / 10)
  have hη : 0 < η := lt_min (half_pos hδ) (by norm_num)
  have hη' : η ≤ 1 / 10 := min_le_right _ _
  refine ⟨fun _ => separated (1 / 5 + η), separated_isSolution (by linarith) (by linarith),
    ?_, ?_⟩
  · refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hη.le).2 fun i => ?_)
      ((min_le_left _ _).trans_lt (half_lt_self hδ))
    fin_cases i
    · simp [separated, hawkDoveESS, Fin.sum_univ_three, abs_of_pos hη]
    · simp only [separated, hawkDoveESS, Fin.sum_univ_three, Pi.sub_apply]
      simp
      rw [show 1 - (5⁻¹ + η) - 4 / 5 = -η by ring, abs_neg, abs_of_pos hη]
  · intro h
    have h0 := (tendsto_pi_nhds.1 h 0)
    rw [tendsto_const_nhds_iff] at h0
    simp [separated, hawkDoveESS, Fin.sum_univ_three] at h0
    linarith

-- Its population state is mixed but not a restricted Nash equilibrium (the two actions earn
-- different rewards), the composition of the occupied community `0` is `(1, 0)`, not the
-- population state, and `x ≠ y ηᵀ` although the densities are constant.
example {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (ha : a ≠ 1 / 5) :
    let y : Fin 2 → ℝ := fun i => ∑ h, separated a i h
    let η : Fin 3 → ℝ := fun h => ∑ i, separated a i h
    0 < y 0 ∧ 0 < y 1 ∧ (hawkDove *ᵥ y) 0 ≠ (hawkDove *ᵥ y) 1 ∧
      separated a 0 0 / η 0 ≠ y 0 ∧ separated a 1 0 ≠ y 1 * η 0 := by
  intro y η
  have hy0 : y 0 = a := by simp [y, separated, Fin.sum_univ_three]
  have hy1 : y 1 = 1 - a := by simp [y, separated, Fin.sum_univ_three]
  have hη0 : η 0 = a := by simp [η, separated, Fin.sum_univ_two]
  refine ⟨by rw [hy0]; exact ha0, by rw [hy1]; linarith, ?_, ?_, ?_⟩
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, hy0, hy1, hawkDove]
    simp
    intro h
    exact ha (by linarith)
  · rw [hη0, hy0, show separated a 0 0 = a from rfl, div_self ha0.ne']
    exact ha1.ne'
  · rw [hy1, hη0, show separated a 1 0 = 0 from rfl]
    exact (mul_pos (by linarith) ha0).ne

end DomainsTest.Biology.Dynamics.CommunityMigrationReplicator
