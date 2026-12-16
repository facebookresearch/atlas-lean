/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.LWEWithSecretDistribution
import CSLibExtTest.Crypto.PublicKey.Assumptions.LWETests
import Mathlib.Tactic.NormNum

/-!
# Tests for prescribed-secret LWE

Concrete masses, integer recovery, supported and unsupported weights, Gaussian nonrecovery,
and sign collapse exercise the prescribed-secret theorem.
-/

open Cslib.Crypto.PublicKey.Assumptions
open Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret
open Cslib.Probability.PMF (uniformOfFinset uniformOfFintype)
open scoped Matrix ENNReal NNReal

namespace CSLibExtTest.ComputerScience.LWEWithSecretDistribution

local notation "spec" => lweWithSecretDistribution (n := 3) (m := 2) (q := 7)
  (by decide) (by decide) (by decide)
  (uniformOfFintype (Fin 3 → ZMod 7)) (PMF.pure 0)

example : secretJoint (m := 2) (PMF.pure (fun _ : Fin 2 => (1 : ZMod 3)))
    (uniformOfFintype (ZMod 3)) ((0, 0), fun _ => 1) = (729 : ℝ≥0∞)⁻¹ := by
  have h := (lweWithSecretDistribution (n := 2) (m := 2) (q := 3)
    (by decide) (by decide) (by decide) (PMF.pure (fun _ => 1))
    (uniformOfFintype (ZMod 3))).1
  rw [h]
  have hc : Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 3)) = 81 := by
    have he := Fintype.card_congr (α := Matrix (Fin 2) (Fin 2) (ZMod 3))
      (β := Fin 2 → Fin 2 → ZMod 3) (Equiv.refl _)
    simpa using he
  rw [hc]
  norm_num [Fin.prod_univ_succ]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

example : secretLaw (m := 2) (PMF.pure (fun _ : Fin 2 => (1 : ZMod 3)))
    (uniformOfFintype (ZMod 3)) (0, 0) = (729 : ℝ≥0∞)⁻¹ := by
  classical
  have h := (lweWithSecretDistribution (n := 2) (m := 2) (q := 3)
    (by decide) (by decide) (by decide) (PMF.pure (fun _ => 1))
    (uniformOfFintype (ZMod 3))).2.1
  rw [h]
  have hc : Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 3)) = 81 := by
    have he := Fintype.card_congr (α := Matrix (Fin 2) (Fin 2) (ZMod 3))
      (β := Fin 2 → Fin 2 → ZMod 3) (Equiv.refl _)
    simpa using he
  rw [hc]
  simp only [PMF.pure_apply]
  simp
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

example : Cslib.Crypto.Framework.winProb
    (secretSearchGame (n := 1) (m := 1) (uniformOfFintype (Fin 1 → ZMod 3)) (PMF.pure 0)
      Cslib.Crypto.PublicKey.Assumptions.LWETests.solver) = 7 / 9 := by
  rw [(lweWithSecretDistribution (n := 1) (m := 1) (q := 3)
    (by decide) (by decide) (by decide) (uniformOfFintype (Fin 1 → ZMod 3))
    (PMF.pure 0)).2.2.1 Unit]
  rw [Cslib.Crypto.PublicKey.Assumptions.LWETests.lweSearchGame_pure_zero,
    Cslib.Crypto.Framework.winProb_map_uniform]
  have hc : Fintype.card (Matrix (Fin 1) (Fin 1) (ZMod 3) × (Fin 1 → ZMod 3) × Unit) = 9 := rfl
  have hw : (Finset.univ.filter fun ω :
      Matrix (Fin 1) (Fin 1) (ZMod 3) × (Fin 1 → ZMod 3) × Unit =>
        decide (Cslib.Crypto.PublicKey.Assumptions.LWETests.solver
          ω.1 (ω.1 *ᵥ ω.2.1) ω.2.2 = ω.2.1) = true).card = 7 := by decide
  rw [hc, hw]
  norm_num

example : Cslib.Crypto.Framework.winProb
    (secretReal (n := 1) (m := 1) (uniformOfFintype (Fin 1 → ZMod 3)) (PMF.pure 0)
      (fun _ b (_ : Unit) => decide (b 0 = 0))) = 5 / 9 := by
  rw [(lweWithSecretDistribution (n := 1) (m := 1) (q := 3)
    (by decide) (by decide) (by decide) (uniformOfFintype (Fin 1 → ZMod 3))
    (PMF.pure 0)).2.2.2.1 Unit]
  rw [Cslib.Crypto.PublicKey.Assumptions.LWETests.lweReal_pure_zero,
    Cslib.Crypto.Framework.winProb_map_uniform]
  have hc : Fintype.card (Matrix (Fin 1) (Fin 1) (ZMod 3) × (Fin 1 → ZMod 3) × Unit) = 9 := rfl
  have hw : (Finset.univ.filter fun ω :
      Matrix (Fin 1) (Fin 1) (ZMod 3) × (Fin 1 → ZMod 3) × Unit =>
        decide ((ω.1 *ᵥ ω.2.1) 0 = 0) = true).card = 5 := by decide
  rw [hc, hw]
  norm_num

example : integerIID 3 (uniformOfFinset ({0, 1} : Finset ℤ) (by simp)) ![0, 1, 1] =
    (8 : ℝ≥0∞)⁻¹ := by
  rw [spec.2.2.2.2.1]
  norm_num [Fin.prod_univ_succ]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

open scoped Classical in
example : RecoversIntegerSecret 7
    (uniformOfFinset ({![8, 1, -6], ![9, 1, -6]} : Finset (Fin 3 → ℤ)) (by simp)) := by
  classical
  apply spec.2.2.2.2.2.1
  intro s hs t ht he
  rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at hs ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  all_goals first | rfl | exact False.elim (absurd he (by decide))

example : RecoversIntegerSecret 7
    (integerIID 3 (uniformOfFinset ({-3, 3} : Finset ℤ) (by simp))) := by
  classical
  apply spec.2.2.2.2.2.2.1
  intro s hs i
  have hp := (PMF.mem_support_iff _ _).mp hs
  rw [spec.2.2.2.2.1] at hp
  have hi := Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ i)
  have hs := (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff (by simp) (s i)).mp
    ((PMF.mem_support_iff _ _).mpr hi)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with hs | hs <;> rw [hs] <;> omega

example : RecoversIntegerSecret 2 (binarySecrets 3) :=
  (lweWithSecretDistribution (n := 3) (m := 2) (q := 2)
    (by decide) (by decide) (by decide)
    (uniformOfFintype (Fin 3 → ZMod 2)) (PMF.pure 0)).2.2.2.2.2.2.2.1

example : RecoversIntegerSecret 3 (signSecrets 3) ∧
    RecoversIntegerSecret 3 (ternarySecrets 3) :=
  (lweWithSecretDistribution (n := 3) (m := 2) (q := 3)
    (by decide) (by decide) (by decide)
    (uniformOfFintype (Fin 3 → ZMod 3)) (PMF.pure 0)).2.2.2.2.2.2.2.2.1 (by decide)

example : RecoversIntegerSecret 7 (centeredBinomialSecrets 3 ⟨3, by decide⟩) :=
  spec.2.2.2.2.2.2.2.2.2.1 ⟨3, by decide⟩ (by decide)

example : (![7, -7, 14] : Fin 3 → ℤ) ∈ (roundedGaussianSecrets 3 2).support ∧
    ¬ RecoversIntegerSecret 7 (roundedGaussianSecrets 3 2) := by
  obtain ⟨hs, hr⟩ := spec.2.2.2.2.2.2.2.2.2.2.1 2 (by norm_num)
  exact ⟨by rw [hs]; trivial, hr⟩

example : WeightSupported (binarySecrets 3) 2 ∧ ¬ WeightSupported (binarySecrets 3) 4 ∧
    WeightSupported (ternarySecrets 3) 2 ∧ ¬ WeightSupported (ternarySecrets 3) 4 ∧
    WeightSupported (signSecrets 3) 3 ∧ ¬ WeightSupported (signSecrets 3) 2 := by
  have h := spec.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨(h 2).1.mpr (by decide), fun hc => by have := (h 4).1.mp hc; omega,
    (h 2).2.1.mpr (by decide), fun hc => by have := (h 4).2.1.mp hc; omega,
    (h 3).2.2.mpr rfl, fun hc => by have := (h 2).2.2.mp hc; omega⟩

example (hh : WeightSupported (ternarySecrets 3) 2) :
    fixedWeightSecrets (ternarySecrets 3) 2 hh (![-1, 0, 1] : Fin 3 → ℤ) = (12 : ℝ≥0∞)⁻¹ ∧
    fixedWeightSecrets (ternarySecrets 3) 2 hh (![-1, 1, 1] : Fin 3 → ℤ) = 0 ∧
    fixedWeightSecrets (ternarySecrets 3) 2 hh (![2, 0, 1] : Fin 3 → ℤ) = 0 := by
  classical
  have h := spec.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [h]
  have hw1 : integerWeight (![-1, 0, 1] : Fin 3 → ℤ) = 2 := by decide
  have hw2 : integerWeight (![-1, 1, 1] : Fin 3 → ℤ) = 3 := by decide
  norm_num [hw1, hw2, Fin.forall_fin_succ]

example (hh : WeightSupported (signSecrets 3) 3) :
    (modularSecrets 2 (fixedWeightSecrets (signSecrets 3) 3 hh)).support =
      {fun _ : Fin 3 => (1 : ZMod 2)} := by
  classical
  rw [(lweWithSecretDistribution (n := 3) (m := 2) (q := 2)
    (by decide) (by decide) (by decide) (uniformOfFintype (Fin 3 → ZMod 2))
    (PMF.pure 0)).2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have collapse := spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  ext s
  constructor
  · rintro ⟨t, ⟨_, ht⟩, rfl⟩
    exact collapse t ht
  · intro hs
    change s = (fun _ => 1) at hs
    subst s
    refine ⟨![-1, 1, -1], ⟨?_, ?_⟩, ?_⟩
    · decide
    · rw [signSecrets, PMF.mem_support_iff, spec.2.2.2.2.1]
      norm_num [Fin.prod_univ_succ]
    · ext i
      fin_cases i <;> decide

example : integerWeight (![-1, 1, -1] : Fin 3 → ℤ) = 3 ∧
    reduceSecret 2 (![-1, 1, -1] : Fin 3 → ℤ) = fun _ => 1 := by
  classical
  constructor
  · decide
  · apply spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [signSecrets, PMF.mem_support_iff, spec.2.2.2.2.1]
    norm_num [Fin.prod_univ_succ]

end CSLibExtTest.ComputerScience.LWEWithSecretDistribution
