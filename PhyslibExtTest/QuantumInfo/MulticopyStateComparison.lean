/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.MulticopyStateComparison
import Mathlib.Tactic.NormNum

noncomputable section

open MulticopyComparison Matrix Complex Finset
open scoped Matrix ComplexOrder

namespace MulticopyStateComparisonExamples

private abbrev Q := Fin 2
private def yKet : Ket Q := ⟨![(1+I)/2, (-1+I)/2], by
  norm_num [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]⟩

private def probability {S : Type*} [Fintype S] [DecidableEq S] (s : Finset S) (p q : Ket Q)
    (E : Matrix (S → Q) (S → Q) ℂ) : ℝ :=
  let x : (S → Q) → ℂ := Ket.piProd (fun i ↦ if i ∈ s then p else q)
  (star x ⬝ᵥ E *ᵥ x).re

-- Two copies of |0⟩ versus two copies of +Y. Their squared overlap is 1/2. All three
-- exchange counts contribute (1 + 4 · 1/2 + 1/4)/6 to the inconclusive probability.
example : let s : Finset (Fin 4) := {0,2}
    IsGreatest {r : ℝ | ∃ E, IsComparisonEffect E ∧ probability s (Ket.basis 0) yKet E = r}
      (11/24) := by
  intro s
  have h := (optimal_comparison s (Ket.basis 0) yKet).1
  have hs : s.card = 2 := by change ({0,2} : Finset (Fin 4)).card = 2; decide
  have hc : sᶜ.card = 2 := by rw [Finset.card_compl, hs]; decide
  have hz : Complex.normSq (Braket.dot (Ket.basis 0 : Ket Q) yKet) = 1/2 := by
    change Complex.normSq (∑ i, star ((Ket.basis 0 : Ket Q) i) * yKet i) = _
    norm_num [Fin.sum_univ_two, Ket.basis, Ket.apply, yKet, Complex.normSq_apply]
  change IsGreatest _ (1 - _ / _) at h
  simp only [hs, hc, hz] at h
  have calcValue : (1 : ℝ) - (∑ j : Fin 3,
      (Nat.choose 2 j : ℝ) * (Nat.choose 2 j : ℝ) * (1/2)^(j:ℕ)) / 6 = 11/24 := by
    norm_num [Fin.sum_univ_three, Nat.choose]
  exact calcValue ▸ h

-- Three copies against one, in orthogonal states: the symmetric projection retains weight 1/4.
example : let s : Finset (Fin 4) := {1}
    probability s (Ket.basis 0) (Ket.basis 1) (1 - symmetrizer (Fin 4) Q) = 3/4 := by
  intro s
  have h := (optimal_comparison s (Ket.basis 0 : Ket Q) (Ket.basis 1)).2
  have hs : s.card = 1 := Finset.card_singleton _
  have hc : sᶜ.card = 3 := by rw [Finset.card_compl, hs]; decide
  have hz : Braket.dot (Ket.basis 0 : Ket Q) (Ket.basis 1 : Ket Q) = 0 := by
    change ∑ i, star ((Ket.basis 0 : Ket Q) i) * (Ket.basis 1 : Ket Q) i = _
    norm_num [Fin.sum_univ_two, Ket.basis, Ket.apply]
  change probability s _ _ _ = _ at h
  simp only [hs, hc, hz, Complex.normSq_zero] at h
  apply h.trans
  change (1 : ℝ) - (∑ j : Fin 2, (Nat.choose 1 j : ℝ) * (Nat.choose 3 j : ℝ) * 0^(j:ℕ)) / 4 = _
  norm_num [Fin.sum_univ_two, Nat.choose]

-- Testing only equal computational-basis inputs would miss this false positive. The
-- projector on the word 01 clicks with probability 1/4 on the identical input +Y ⊗ +Y.
example : ¬ IsComparisonEffect (Matrix.single ![0,1] ![0,1] 1 : Matrix (Q → Q) (Q → Q) ℂ) := by
  intro h
  have bad := h.2.2 yKet
  change (star ⇑(Ket.piProd (fun _ : Q ↦ yKet)) ⬝ᵥ
    (Matrix.single (![0,1] : Q → Q) ![0,1] (1 : ℂ) *ᵥ ⇑(Ket.piProd (fun _ : Q ↦ yKet)))).re = 0
    at bad
  rw [Matrix.single_mulVec_eq, one_mul, dotProduct_smul, dotProduct_single_one] at bad
  simp only [Pi.star_apply, smul_eq_mul, Ket.piProd_apply, Fin.prod_univ_two] at bad
  norm_num [yKet, Ket.apply, Complex.mul_re, Complex.mul_im, map_ofNat] at bad

end MulticopyStateComparisonExamples
