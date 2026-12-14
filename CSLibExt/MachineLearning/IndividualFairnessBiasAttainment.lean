/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import CSLibExt.MachineLearning.IndividualFairnessBias
public import CSLibExt.MachineLearning.IndividualFairnessLP
import Mathlib.Algebra.BigOperators.Fin

/-!
# Individual fairness: attainment of maximal binary bias

Attainment of the Dwork et al. (2012), Definition 3.2, eq. (8) maximum over binary
individually fair classifiers: for finite individuals `V`, genuine probability weights
`S T : V → ℝ` (`IsDist`), and nonnegative task cost `d`, some classifier `M` satisfying
exactly the native `IsLipschitzFair d M` achieves exactly the native `maximalBias d S T`
at its signed output-`0` gap. Companion to the upper dual certificate. The argument works
over any broader nonnegative-cost domain, not only metrics.
-/

open scoped BigOperators Matrix

namespace Cslib.MachineLearning.IndividualFairness

@[expose] public section

noncomputable section

open MathlibExt.Probability.FiniteTransport

/-- **Maximal bias is attained.** For finite individuals, probability weights `S T`, and
nonnegative `d`, one fair binary classifier achieves `maximalBias d S T` at its signed
output-`0` gap. See Dwork, Hardt, Pitassi, Reingold and Zemel, Fairness Through
Awareness (ITCS 2012), Definition 3.2, equation (8); the classifier achieves the signed
output-zero gap for nonnegative cost without a diameter bound. -/
public theorem exists_isLipschitzFair_gap_eq_maximalBias {V : Type*} [Fintype V]
    {d : V → V → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    {S T : V → ℝ} (hS : IsDist S) (_hT : IsDist T) :
    ∃ M : V → Fin 2 → ℝ, IsLipschitzFair d M ∧
      (S ᵥ* Matrix.of M) 0 - (T ᵥ* Matrix.of M) 0 = maximalBias d S T := by
  classical
  have hneV : Nonempty V := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have hsum := hS.2
    rw [Finset.univ_eq_empty_iff.mpr hcon] at hsum
    simp at hsum
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hneV)
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ := inv_pos.mpr hcard
  let L : V → Fin 2 → ℝ := fun x o => if o = 0 then (T x - S x) else 0
  obtain ⟨Mstar, hfair, hopt⟩ := exists_isLipschitzFair_expectedLoss_eq_fairnessOpt hd L
  obtain ⟨_, hbeat⟩ := isSlackFeasible_abs_and_le_of_expectedLoss_eq_fairnessOpt hfair hopt
  have hgap : ∀ N : V → Fin 2 → ℝ,
      (S ᵥ* Matrix.of N) 0 - (T ᵥ* Matrix.of N) 0 =
        ∑ x, S x * N x 0 - ∑ x, T x * N x 0 := by
    intro N
    simp only [Matrix.vecMul_apply_eq_sum, Matrix.of_apply]
  have hloss : ∀ N : V → Fin 2 → ℝ, expectedLoss L N =
      (Fintype.card V : ℝ)⁻¹ * (∑ x, N x 0 * (T x - S x)) := by
    intro N
    unfold expectedLoss
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [Fin.sum_univ_two]
    simp [L, show (1 : Fin 2) ≠ 0 by decide]
  have hsum_eq : ∀ N : V → Fin 2 → ℝ,
      (∑ x, N x 0 * (T x - S x)) =
        (∑ x, T x * N x 0) - (∑ x, S x * N x 0) := by
    intro N
    have hpt : ∀ x : V, N x 0 * (T x - S x) =
        (T x * N x 0) - (S x * N x 0) := fun x => by ring
    rw [Finset.sum_congr rfl (fun x _ => hpt x)]
    rw [Finset.sum_sub_distrib]
  have hmax : ∀ N : V → Fin 2 → ℝ, IsLipschitzFair d N →
      (S ᵥ* Matrix.of N) 0 - (T ᵥ* Matrix.of N) 0 ≤
        (S ᵥ* Matrix.of Mstar) 0 - (T ᵥ* Matrix.of Mstar) 0 := by
    intro N hN
    have hle : expectedLoss L Mstar ≤ expectedLoss L N :=
      hbeat N _ (isSlackFeasible_abs hN)
    rw [hloss Mstar, hloss N, hsum_eq Mstar, hsum_eq N] at hle
    have hsub : (∑ x, T x * Mstar x 0) - (∑ x, S x * Mstar x 0) ≤
        (∑ x, T x * N x 0) - (∑ x, S x * N x 0) :=
      le_of_mul_le_mul_left hle hpos
    rw [hgap N, hgap Mstar]
    linarith
  have hbdd : BddAbove (Set.range (fun M : {M : V → Fin 2 → ℝ // IsLipschitzFair d M} =>
      (S ᵥ* Matrix.of M.1) 0 - (T ᵥ* Matrix.of M.1) 0)) := by
    refine ⟨(S ᵥ* Matrix.of Mstar) 0 - (T ᵥ* Matrix.of Mstar) 0, ?_⟩
    intro b hb
    obtain ⟨N, rfl⟩ := hb
    exact hmax N.1 N.2
  have hneF : Nonempty {M : V → Fin 2 → ℝ // IsLipschitzFair d M} :=
    ⟨⟨Mstar, hfair⟩⟩
  refine ⟨Mstar, hfair, le_antisymm ?_ ?_⟩
  · unfold maximalBias
    exact le_ciSup hbdd ⟨Mstar, hfair⟩
  · unfold maximalBias
    exact @ciSup_le _ _ _ hneF _ _ (fun M => hmax M.1 M.2)

end

end

end Cslib.MachineLearning.IndividualFairness
