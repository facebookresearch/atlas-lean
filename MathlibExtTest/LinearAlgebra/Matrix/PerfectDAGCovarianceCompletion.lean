/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PerfectDAGCovarianceCompletion
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The chain and the collider

Use the same strictly positive definite representative in both examples. Only its diagonal
and skeleton entries are specified. On the chain the missing covariance is forced to be
$9 / 16$. On the unshielded collider the parents must have zero covariance, which makes the
candidate's determinant negative.
-/

open Finset Matrix
namespace Matrix.PerfectDAGCompletion.Examples

private abbrev F := Fin 3
private abbrev Sq := Matrix F F ℝ
private def chain : F → Finset F := ![∅, {0}, {1}]
private def collider : F → Finset F := ![∅, ∅, {0, 1}]
private def seen (P : F → Finset F) (i j : F) := i = j ∨ i ∈ P j ∨ j ∈ P i
private noncomputable def data : Sq := (1 / 4 : ℝ) • 1 + (3 / 4 : ℝ) • vecMulVec 1 1
private lemma data_pd : data.PosDef := by
  apply PosDef.add_posSemidef (PosDef.one.smul (by norm_num : 0 < (1 / 4 : ℝ)))
  have h : (vecMulVec (1 : F → ℝ) 1).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star (1 : F → ℝ)
  exact h.smul (by norm_num : 0 ≤ (3 / 4 : ℝ))

private def agrees (P : F → Finset F) (S : Sq) := ∀ i j, seen P i j → S i j = data i j
private def fitted (P : F → Finset F) (S : Sq) := ∀ i v, i < v → i ∉ P v →
  let T := S.submatrix (fun j : P v ↦ j.val) (↑)
  S i v = ∑ j : P v, S i j * (T⁻¹ *ᵥ (fun j : P v ↦ S j v)) j

private theorem chain_exists : ∃ S : Sq, S.PosDef ∧ agrees chain S ∧ fitted chain S := by
  have h := (universal_completion_iff chain (by decide)).2 (by decide)
  exact h data (isHermitian_iff_isSymm.mp data_pd.isHermitian)
    (fun _ _ ↦ data_pd.submatrix Subtype.val_injective)

private lemma chain_corner {S : Sq} (h : agrees chain S) (hr : fitted chain S) :
    S 0 2 = 9 / 16 := by
  have he (i j : F) (hs : seen chain i j) : S i j = data i j := h i j hs
  have h01 : S 0 1 = 3 / 4 := by
    rw [he _ _ (Or.inr (Or.inl (by decide)) : seen chain 0 1)]
    norm_num [data, vecMulVec, Matrix.one_apply]
  have h12 : S 1 2 = 3 / 4 := by
    rw [he _ _ (Or.inr (Or.inl (by decide)) : seen chain 1 2)]
    norm_num [data, vecMulVec, Matrix.one_apply]
  have h11 : S 1 1 = 1 := by rw [he _ _ (Or.inl rfl)]; norm_num [data, vecMulVec]
  let e : chain 2 := ⟨1, by decide⟩
  have hu (j : chain 2) : j = e := Subtype.ext (by simpa [chain, e] using j.property)
  have hs : S.submatrix (fun j : chain 2 ↦ j.val) (fun j : chain 2 ↦ j.val) = 1 := by
    ext i j; rw [hu i,hu j]; simpa [e] using h11
  have eq := hr 0 2 (by decide) (by decide)
  change S 0 2 = ∑ j : chain 2, S 0 j *
    ((S.submatrix (fun j : chain 2 ↦ j.val) (fun j : chain 2 ↦ j.val))⁻¹ *ᵥ _) j at eq
  rw [hs, inv_one, Matrix.one_mulVec, Finset.sum_eq_single e] at eq
  · change S 0 2 = S 0 1 * S 1 2 at eq
    rw [eq,h01,h12]; norm_num
  · intro j _ hj; exact (hj (hu j)).elim
  · simp

-- The unconstrained entry 3 / 4 in the representative is deliberately not retained.
example : ∃ S : Sq, S.PosDef ∧ agrees chain S ∧ fitted chain S ∧ S 0 2 ≠ data 0 2 := by
  obtain ⟨S, hp, hm, hr⟩ := chain_exists
  refine ⟨S, hp, hm, hr, ?_⟩
  rw [chain_corner hm hr]; norm_num [data, vecMulVec, Matrix.one_apply]

private theorem collider_impossible :
    ¬∃ S : Sq, S.PosDef ∧ agrees collider S ∧ fitted collider S := by
  rintro ⟨S, hp, h, hr⟩
  have h01 := hr 0 1 (by decide) (by decide)
  change S 0 1 = ∑ j : (∅ : Finset F), _ at h01
  have hzero : S 0 1 = 0 := h01.trans (by simp)
  have hd (i : F) : S i i = 1 := by rw [h i i (Or.inl rfl)]; norm_num [data, vecMulVec]
  have hac : S 0 2 = 3 / 4 := by
    rw [h _ _ (Or.inl (by decide : 0 ∈ collider 2) |> Or.inr)]
    norm_num [data, vecMulVec, Matrix.one_apply]
  have hbc : S 1 2 = 3 / 4 := by
    rw [h _ _ (Or.inl (by decide : 1 ∈ collider 2) |> Or.inr)]
    norm_num [data, vecMulVec, Matrix.one_apply]
  have sy := isHermitian_iff_isSymm.mp hp.isHermitian
  have hd' := hp.det_pos
  rw [det_fin_three] at hd'
  norm_num [hd,sy.apply 0 1,sy.apply 0 2,sy.apply 1 2,hzero,hac,hbc] at hd'

end Matrix.PerfectDAGCompletion.Examples
