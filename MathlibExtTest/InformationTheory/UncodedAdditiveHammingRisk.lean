/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.UncodedAdditiveHammingRisk
import Mathlib.Tactic.NormNum

open InformationTheory
open scoped BigOperators

private abbrev W := Fin 2 → Bool

private noncomputable def risk (ν : PMF W) (f : W → W) : ℝ :=
  (∑ z : W, ∑ x : W, (ν z).toReal *
    ∑ i, if f (fun j => Bool.xor (x j) (z j)) i = x i then (0 : ℝ) else 1) /
      (2 : ℝ) ^ 2

-- Perfectly correlated noise that flips both coordinates with certainty.
-- The optimal decoder flips them both back and has zero total loss.
example : risk (PMF.pure (fun _ : Fin 2 => true)) (fun y i => !(y i)) = 0 := by
  classical
  let z₁ : W := fun _ => true
  let ν : PMF W := PMF.pure z₁
  have hp (i : Fin 2) :
      (∑ z : W, if z i = true then (ν z).toReal else 0) = 1 := by
    rw [Finset.sum_eq_single z₁]
    · simp [ν, z₁, PMF.pure_apply]
    · intro z _ hz
      simp [ν, PMF.pure_apply, hz]
    · simp
  have hb := (uncoded_additive_hamming_risk ν).2.1
  change risk ν (fun y i => !(y i)) = 0
  norm_num [risk, hp] at hb ⊢; assumption

-- With fair marginal flips, even a decoder that uses the entire received word
-- incurs one expected bit error out of two. Independence of the flips is not assumed.
example (ν : PMF W) (f : W → W)
    (hp : ∀ i : Fin 2, (∑ z : W, if z i = true then (ν z).toReal else 0) = 1 / 2) :
    risk ν f = 1 := by
  have h := (uncoded_additive_hamming_risk ν).1 f
  norm_num [risk, hp, nsmul_eq_mul] at h ⊢; assumption

-- Dependent noise with one tied and one strict marginal: the noise words `00, 01, 10, 11`
-- (coordinate `0` first) have masses `1/4, 1/4, 0, 1/2`, so the marginals are `1/2` and `3/4`.
private noncomputable def mixed : PMF W :=
  PMF.ofFintype (fun z => if z 0 then (if z 1 then 2⁻¹ else 0) else 4⁻¹) (by
    rw [← (piFinTwoEquiv fun _ => Bool).symm.sum_comp]
    simp [Fintype.sum_prod_type, piFinTwoEquiv]
    rw [show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, ENNReal.inv_two_add_inv_two])

private theorem sum_W (g : W → ℝ) :
    ∑ z : W, g z = g ![false, false] + g ![false, true] + g ![true, false] + g ![true, true] := by
  rw [← (piFinTwoEquiv fun _ => Bool).symm.sum_comp]
  have e (a b : Bool) : (Fin.cons a (Fin.cons b finZeroElim) : W) = ![a, b] := by
    ext i; fin_cases i <;> rfl
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, piFinTwoEquiv, Equiv.coe_fn_symm_mk, e]
  ring

private theorem mixed_marginal (i : Fin 2) :
    (∑ z : W, if z i = true then (mixed z).toReal else 0) = ![1 / 2, 3 / 4] i := by
  rw [sum_W]
  fin_cases i <;> norm_num [mixed]

-- The coordinatewise rule for this fixture keeps the first received bit and flips the second.
private def ruleMixed (y : W) : W := ![y 0, !(y 1)]

private theorem rule_mixed :
    (fun (y : W) (i : Fin 2) => if (1 / 2 : ℝ) < ![1 / 2, 3 / 4] i then !(y i) else y i) =
      ruleMixed := by
  funext y i
  fin_cases i <;> norm_num [ruleMixed]

private theorem mixed_risk :
    (∀ f, risk mixed f = 3 / 4 + (∑ y : W, ∑ i,
      if f y i = ruleMixed y i then (0 : ℝ) else |1 - 2 * ![1 / 2, 3 / 4] i|) / 2 ^ 2) ∧
    risk mixed ruleMixed = 3 / 4 ∧
    ∀ f, risk mixed f = risk mixed ruleMixed ↔ ∀ y, f y 1 = !(y 1) := by
  let P := fun i : Fin 2 => ∑ z : W, if z i = true then (mixed z).toReal else 0
  have hP : P = ![1 / 2, 3 / 4] := funext mixed_marginal
  have hrule (y : W) (i : Fin 2) :
      (if (1 / 2 : ℝ) < P i then !(y i) else y i) = ruleMixed y i := by
    rw [hP, ← rule_mixed]
  obtain ⟨h1, h2, -, h4⟩ : (∀ f, risk mixed f = ∑ i, min (P i) (1 - P i) +
        (∑ y : W, ∑ i, if f y i = (if (1 / 2 : ℝ) < P i then !(y i) else y i) then (0 : ℝ)
          else |1 - 2 * P i|) / 2 ^ 2) ∧
      risk mixed (fun y i => if (1 / 2 : ℝ) < P i then !(y i) else y i) =
        ∑ i, min (P i) (1 - P i) ∧
      (∀ f, risk mixed (fun y i => if (1 / 2 : ℝ) < P i then !(y i) else y i) ≤ risk mixed f) ∧
      ∀ f, risk mixed f = risk mixed (fun y i => if (1 / 2 : ℝ) < P i then !(y i) else y i) ↔
        ∀ y i, P i ≠ 1 / 2 → f y i = (if (1 / 2 : ℝ) < P i then !(y i) else y i) :=
    uncoded_additive_hamming_risk mixed
  have hB : ∑ i, min (P i) (1 - P i) = 3 / 4 := by
    rw [hP, Fin.sum_univ_two]; norm_num
  simp only [hrule, hB] at h1 h2 h4
  refine ⟨fun f => by rw [h1 f, hP], h2, fun f => ?_⟩
  rw [h4 f, hP]
  constructor
  · intro h y
    simpa [ruleMixed] using h y 1 (by norm_num)
  · intro h y i _
    fin_cases i
    · norm_num at *
    · simpa [ruleMixed] using h y

-- The optimum is `1/2 + 1/4 = 3/4`. At the tied first coordinate a decoder may copy the second
-- received bit at no cost, as long as it flips the second received bit.
example : risk mixed (fun y => ![y 1, !(y 1)]) = 3 / 4 := by
  rw [(mixed_risk.2.2 _).2 fun y => by simp, mixed_risk.2.1]

-- Failing to flip the second bit at the single received word `00` breaks the criterion and
-- costs `|1 - 2 * (3/4)| / 4 = 1/8`: the risk rises to `7/8`.
example :
    let f : W → W := fun y => ![y 0, if y 0 = false ∧ y 1 = false then y 1 else !(y 1)]
    risk mixed f ≠ risk mixed ruleMixed ∧ risk mixed f = 7 / 8 := by
  intro f
  refine ⟨fun h => ?_, ?_⟩
  · simpa [f] using (mixed_risk.2.2 f).1 h ![false, false]
  · rw [mixed_risk.1, sum_W]
    norm_num [f, ruleMixed]
