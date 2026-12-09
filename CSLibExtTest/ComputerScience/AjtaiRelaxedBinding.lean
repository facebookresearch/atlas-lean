/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.AjtaiRelaxedBinding
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Ajtai relaxed-binding tests

In the degree-two quotient over `ZMod 7`, the challenge set `{0, 1}` is strong.
For a row matrix with both entries one and witness bound `3 / 2`, extraction from a binding
violation gives a nonzero vector whose two coordinates sum to zero and whose norm is below `3`.
The witnesses `![1, 0]` and `![0, 1]`, with commitment `![1]` and both challenge differences `1`,
form a concrete violation and extract to `![1, -1]`. The challenge bound is `1`. The final
corollary transfers a success bound of `1 / 2` for a fixed extracted solver to the corresponding
binding adversary.

Sources: Dan Boneh and Binyi Chen, *LatticeFold: A Lattice-Based Folding Scheme and Its
Applications to Succinct Proof Systems*, ASIACRYPT 2025, IACR ePrint 2024/257; and
*LatticeFold+: Faster, Simpler, Shorter Lattice-Based Folding for Succinct Proof Systems*,
CRYPTO 2025, IACR ePrint 2025/247.
-/

public section

namespace CSLibExtTest.ComputerScience.AjtaiRelaxedBinding

open Polynomial Cslib.Crypto.Protocols.LatticeFolding
open scoped NNReal ENNReal

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma modular_monic : (X ^ (2 ^ 1) + 1 : (ZMod 7)[X]).Monic := by
  simpa using monic_X_pow_add_C (1 : ZMod 7) (by decide : (2 : ℕ) ^ 1 ≠ 0)

private noncomputable instance : Fintype (AjtaiRing 7 1) :=
  Fintype.ofEquiv _ (AdjoinRoot.powerBasis' modular_monic).basis.equivFun.toEquiv.symm

private instance : Nontrivial (AjtaiRing 7 1) :=
  AdjoinRoot.nontrivial _ (by
    rw [← Polynomial.C_1, degree_X_pow_add_C (by decide : 0 < (2 : ℕ) ^ 1)]
    decide)

private noncomputable def challenges : Finset (AjtaiRing 7 1) := by
  classical
  exact {0, 1}

private lemma strong : IsStrongSamplingSet challenges := by
  classical
  apply isStrongSamplingSet_iff.mpr
  intro a ha b hb hab
  simp only [challenges, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · simpa only [zero_sub] using (isUnit_one.neg : IsUnit (-(1 : AjtaiRing 7 1)))
  · simpa only [sub_zero] using (isUnit_one : IsUnit (1 : AjtaiRing 7 1))
  · exact (hab rfl).elim

private noncomputable def row : Matrix (Fin 1) (Fin 2) (AjtaiRing 7 1) := fun _ _ => 1

private lemma centered_constant (c : ZMod 7) :
    AdjoinRoot.centeredLift (ajtaiMonic 1)
      (AdjoinRoot.mk ((X ^ (2 ^ 1) + 1 : ℤ[X]).map (Int.castRingHom (ZMod 7))) (C c)) =
        AdjoinRoot.mk (X ^ (2 ^ 1) + 1 : ℤ[X]) (C c.valMinAbs) := by
  rw [AdjoinRoot.centeredLift_mk]
  have hd : (C c : (ZMod 7)[X]).degree <
      ((X ^ (2 ^ 1) + 1 : ℤ[X]).map (Int.castRingHom (ZMod 7))).degree := by
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    rw [← Polynomial.C_1, degree_X_pow_add_C (by decide : 0 < (2 : ℕ) ^ 1)]
    exact degree_C_le.trans_lt (by norm_num)
  rw [(modByMonic_eq_self_iff ((ajtaiMonic 1).map _)).2 hd]
  simp

private lemma centered_constant_transport (c : ZMod 7) {g : (ZMod 7)[X]}
    (hfg : (X ^ (2 ^ 1) + 1 : ℤ[X]).map (Int.castRingHom (ZMod 7)) = g)
    (hf : (X ^ (2 ^ 1) + 1 : ℤ[X]).Monic)
    (h : AdjoinRoot ((X ^ (2 ^ 1) + 1 : ℤ[X]).map (Int.castRingHom (ZMod 7))) =
      AdjoinRoot g) :
    AdjoinRoot.centeredLift hf (h.mpr (AdjoinRoot.mk g (C c))) =
      AdjoinRoot.mk (X ^ (2 ^ 1) + 1 : ℤ[X]) (C c.valMinAbs) := by
  subst g
  have hh : h = rfl := Subsingleton.elim _ _
  rw [hh]
  exact centered_constant c

private lemma lift_constant (c : ZMod 7) :
    ajtaiLift (AdjoinRoot.mk (X ^ (2 ^ 1) + 1 : (ZMod 7)[X]) (C c)) =
      AdjoinRoot.mk (X ^ (2 ^ 1) + 1 : ℤ[X]) (C c.valMinAbs) := by
  unfold ajtaiLift
  generalize_proofs hf h
  exact centered_constant_transport c
    (by simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one])
    hf h

private lemma lift_zero : ajtaiLift (0 : AjtaiRing 7 1) = 0 := by
  simpa using lift_constant 0

private lemma lift_one : ajtaiLift (1 : AjtaiRing 7 1) = 1 := by
  have hc : (1 : ZMod 7).valMinAbs = 1 := by decide
  simpa only [C_1, map_one, hc] using lift_constant 1

private lemma lift_neg_one : ajtaiLift (-1 : AjtaiRing 7 1) = -1 := by
  have hc : (-1 : ZMod 7).valMinAbs = -1 := by decide
  simpa only [C_neg, C_1, map_neg, map_one, hc] using lift_constant (-1)

private lemma norm_constant (c : ℤ) :
    AdjoinRoot.coeffSupNorm (ajtaiMonic 1)
      (AdjoinRoot.mk (X ^ (2 ^ 1) + 1 : ℤ[X]) (C c)) = ‖c‖ := by
  rw [AdjoinRoot.coeffSupNorm_mk]
  have hd : (C c : ℤ[X]).degree < (X ^ (2 ^ 1) + 1 : ℤ[X]).degree := by
    rw [← Polynomial.C_1, degree_X_pow_add_C (by decide : 0 < (2 : ℕ) ^ 1)]
    exact degree_C_le.trans_lt (by norm_num)
  rw [(modByMonic_eq_self_iff (ajtaiMonic 1)).2 hd]
  have hn : (X ^ (2 ^ 1) + 1 : ℤ[X]).natDegree = 2 := by
    simp
  simp only [coeff_C]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg c)).2
    intro i
    split_ifs <;> simp
  · have hi : 0 < (X ^ (2 ^ 1) + 1 : ℤ[X]).natDegree := by rw [hn]; decide
    simpa using norm_le_pi_norm
      (fun i : Fin (X ^ (2 ^ 1) + 1 : ℤ[X]).natDegree => if i.val = 0 then c else 0) ⟨0, hi⟩

private lemma norm_zero : AdjoinRoot.coeffSupNorm (ajtaiMonic 1) 0 = 0 := by
  simpa using norm_constant 0

private lemma norm_one : AdjoinRoot.coeffSupNorm (ajtaiMonic 1) 1 = 1 := by
  simpa using norm_constant 1

private lemma op_zero : AdjoinRoot.mulCoeffOpNorm (ajtaiMonic 1) 0 = 0 := by
  apply le_antisymm
  · exact (AdjoinRoot.mulCoeffOpNorm_le_iff (ajtaiMonic 1) (by norm_num : (0 : ℝ) ≤ 0)).2
      (by intro b; simp only [zero_mul, norm_zero, le_refl])
  · simpa only [zero_mul, norm_zero, zero_div] using
      AdjoinRoot.div_le_mulCoeffOpNorm (ajtaiMonic 1) 0 0

private lemma op_one : AdjoinRoot.mulCoeffOpNorm (ajtaiMonic 1) 1 = 1 := by
  apply le_antisymm
  · exact (AdjoinRoot.mulCoeffOpNorm_le_iff (ajtaiMonic 1) (by norm_num : (0 : ℝ) ≤ 1)).2
      (by intro b; simp)
  · simpa only [one_mul, norm_one, div_self (by norm_num : (1 : ℝ) ≠ 0)] using
      AdjoinRoot.div_le_mulCoeffOpNorm (ajtaiMonic 1) 1 1

private lemma op_neg_one : AdjoinRoot.mulCoeffOpNorm (ajtaiMonic 1) (-1) = 1 := by
  have hn (a : AdjoinRoot (X ^ (2 ^ 1) + 1 : ℤ[X])) :
      AdjoinRoot.coeffSupNorm (ajtaiMonic 1) (-a) =
        AdjoinRoot.coeffSupNorm (ajtaiMonic 1) a := by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
    rw [← map_neg, AdjoinRoot.coeffSupNorm_mk, AdjoinRoot.coeffSupNorm_mk, neg_modByMonic]
    simpa only [coeff_neg, Pi.neg_def] using
      norm_neg (fun i : Fin (X ^ (2 ^ 1) + 1 : ℤ[X]).natDegree =>
        (p %ₘ (X ^ (2 ^ 1) + 1)).coeff i)
  apply le_antisymm
  · exact (AdjoinRoot.mulCoeffOpNorm_le_iff (ajtaiMonic 1) (by norm_num : (0 : ℝ) ≤ 1)).2
      (by intro b; simp [hn])
  · simpa only [mul_one, hn, norm_one, div_self (by norm_num : (1 : ℝ) ≠ 0)] using
      AdjoinRoot.div_le_mulCoeffOpNorm (ajtaiMonic 1) (-1) 1

private lemma challenge_bound : ajtaiChallengeBound challenges = 1 := by
  classical
  norm_num [ajtaiChallengeBound, challenges, lift_zero, lift_one, lift_neg_one,
    op_zero, op_one, op_neg_one]

private noncomputable def opening : AjtaiOpeningPair 7 1 1 2 where
  commitment := ![1]
  witness := ![1, 0]
  challenge := 1
  witness' := ![0, 1]
  challenge' := 1

private lemma violation : IsAjtaiBindingViolation challenges (3 / 2) row opening := by
  classical
  have hc : ∃ a ∈ challenges, ∃ b ∈ challenges, a ≠ b ∧ (1 : AjtaiRing 7 1) = a - b :=
    ⟨1, by simp [challenges], 0, by simp [challenges], one_ne_zero, by simp⟩
  refine ⟨⟨hc, ?_, ?_⟩, ⟨hc, ?_, ?_⟩, ?_⟩
  · ext i
    simp [opening, Matrix.mulVec, dotProduct, row, Fin.sum_univ_two]
  · norm_num [opening, ajtaiVectorNorm, Finset.univ_fin2, lift_zero, lift_one, norm_zero, norm_one]
  · ext i
    simp [opening, Matrix.mulVec, dotProduct, row, Fin.sum_univ_two]
  · norm_num [opening, ajtaiVectorNorm, Finset.univ_fin2, lift_zero, lift_one, norm_zero, norm_one]
  · intro h
    have h0 := congrFun h 0
    simp [opening] at h0

example : ajtaiExtract opening = ![1, -1] ∧
    IsAjtaiModuleSIS 3 row (ajtaiExtract opening) := by
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i <;> simp [ajtaiExtract, opening]
  · have h := (ajtaiRelaxedBinding (κ := 1) (m := 2) (by decide) (by decide)
      challenges strong (3 / 2) (by norm_num)).1 row opening violation
    simpa only [challenge_bound, show (2 : ℝ) * (3 / 2) * 1 = 3 by norm_num] using h

example (o : AjtaiOpeningPair 7 1 1 2)
    (ho : IsAjtaiBindingViolation challenges (3 / 2) row o) :
    ajtaiExtract o ≠ 0 ∧ (ajtaiExtract o) 0 + (ajtaiExtract o) 1 = 0 ∧
      ajtaiVectorNorm (ajtaiExtract o) < 3 := by
  have h := (ajtaiRelaxedBinding (κ := 1) (m := 2) (by decide) (by decide)
    challenges strong (3 / 2) (by norm_num)).1 row o ho
  refine ⟨h.1, ?_, ?_⟩
  · have hk := congrFun h.2.1 0
    simpa only [Matrix.mulVec, dotProduct, row, one_mul, Fin.sum_univ_two,
      Pi.zero_apply] using hk
  · simpa only [challenge_bound, show (2 : ℝ) * (3 / 2) * 1 = 3 by norm_num] using h.2.2

example (run : Matrix (Fin 1) (Fin 2) (AjtaiRing 7 1) → PMF (AjtaiOpeningPair 7 1 1 2))
    (hsolve : ajtaiSuccess (fun A => (run A).map ajtaiExtract)
      (IsAjtaiModuleSIS 3) ≤ (1 / 2 : ℝ≥0∞)) :
    ajtaiSuccess run (IsAjtaiBindingViolation challenges (3 / 2)) ≤ (1 / 2 : ℝ≥0∞) := by
  apply (ajtaiRelaxedBinding (κ := 1) (m := 2) (by decide) (by decide)
    challenges strong (3 / 2) (by norm_num)).2
    (fun r => r = run) (fun s => s = fun A => (run A).map ajtaiExtract) (1 / 2)
  · intro r hr
    subst r
    rfl
  · intro solve hs
    subst solve
    simpa only [challenge_bound, show (2 : ℝ) * (3 / 2) * 1 = 3 by norm_num] using hsolve
  · rfl

end CSLibExtTest.ComputerScience.AjtaiRelaxedBinding
