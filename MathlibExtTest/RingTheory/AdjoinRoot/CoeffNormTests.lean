/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AdjoinRoot.CoeffNorm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests of polynomial quotient coefficient norms and centered lifts

Because `X² = -1`, multiplication by `1 + X` sends coordinates `(x,y)` to `(x-y,x+y)`.
Both coordinates have absolute value at most `2 max(|x|,|y|)`, and `(1,1)` attains the bound.
Folding `1 + X` with challenge and second input both `1 + X` gives `1 + 3X`, of norm three.
The class of `3` modulo `5` lifts to `-2` and reduces back to `3`. The class of `2` modulo `4`
lifts to `+2`, and at modulus zero the integer `-7` lifts to itself. In the quotient by the
constant polynomial `1`, both the coefficient and operator norms vanish.
-/

open AdjoinRoot Polynomial

noncomputable section

private instance : Fact (1 < (5 : ℕ)) := ⟨by decide⟩
private instance : Fact (1 < (4 : ℕ)) := ⟨by decide⟩

private abbrev f : ℤ[X] := X ^ 2 + 1

private lemma hf : f.Monic := by
  simpa only [map_one] using monic_X_pow_add_C (1 : ℤ) (n := 2) (by decide)

private lemma hdegree : f.degree = ↑(2 : ℕ) := by
  simpa only [map_one] using degree_X_pow_add_C (R := ℤ) (n := 2) (by decide) 1

private lemma hnatDegree : f.natDegree = 2 := by
  simpa only [map_one] using natDegree_X_pow_add_C (R := ℤ) (n := 2) (r := 1)

private def pair (x y : ℤ) : AdjoinRoot f := mk f (C x + C y * X)

private lemma pair_degree (x y : ℤ) : degree (C x + C y * X) < f.degree := by
  rw [hdegree]
  apply (degree_add_le _ _).trans_lt
  rw [max_lt_iff]
  have hy : degree (C y * X) ≤ ↑(1 : ℕ) := by
    simpa only [pow_one] using degree_C_mul_X_pow_le 1 y
  exact ⟨degree_C_le.trans_lt (by decide), hy.trans_lt (by decide)⟩

private lemma norm_pair (x y : ℤ) : coeffSupNorm hf (pair x y) = max ‖x‖ ‖y‖ := by
  rw [pair, coeffSupNorm_mk, (modByMonic_eq_self_iff hf).2 (pair_degree x y), hnatDegree]
  let v : Fin 2 → ℤ := fun i => (C x + C y * X).coeff i
  change ‖v‖ = max ‖x‖ ‖y‖
  have h₀ : v 0 = x := by
    change (C x + C y * X).coeff 0 = x
    simp
  have h₁ : v 1 = y := by
    change (C x + C y * X).coeff (0 + 1) = y
    rw [coeff_add, coeff_mul_X, coeff_C_succ, coeff_C_zero, zero_add]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonempty v).2
    intro i
    fin_cases i
    · change ‖v 0‖ ≤ _
      rw [h₀]
      exact le_max_left ..
    · change ‖v 1‖ ≤ _
      rw [h₁]
      exact le_max_right ..
  · apply max_le
    · simpa only [h₀] using norm_le_pi_norm v 0
    · simpa only [h₁] using norm_le_pi_norm v 1

private lemma exists_pair (b : AdjoinRoot f) : ∃ x y : ℤ, b = pair x y := by
  let p := modByMonicHom hf b
  refine ⟨p.coeff 0, p.coeff 1, ?_⟩
  have hdeg : p.degree < ↑(2 : ℕ) := by
    obtain ⟨q, rfl⟩ := (mk_surjective (g := f)) b
    simpa only [p, modByMonicHom_mk, hdegree] using degree_modByMonic_lt q hf
  have hp : p = C (p.coeff 0) + C (p.coeff 1) * X := by
    ext i
    cases i with
    | zero => simp
    | succ i =>
      cases i with
      | zero =>
        rw [coeff_add, coeff_mul_X, coeff_C_succ, coeff_C_zero]
        simp only [zero_add]
      | succ i =>
        rw [coeff_eq_zero_of_degree_lt (hdeg.trans_le (by exact_mod_cast Nat.le_add_left 2 i)),
          coeff_add, coeff_mul_X, coeff_C_succ, coeff_C_succ, add_zero]
  rw [pair, ← hp]
  exact (mk_leftInverse hf b).symm

private lemma add_pair (x y z w : ℤ) : pair x y + pair z w = pair (x + z) (y + w) := by
  unfold pair
  rw [← map_add]
  congr 1
  rw [C.map_add, C.map_add]
  ring

private lemma mul_pair (x y : ℤ) : pair 1 1 * pair x y = pair (x - y) (x + y) := by
  rw [pair, pair, pair, ← map_mul, mk_eq_mk]
  refine ⟨C y, ?_⟩
  simp only [f, map_one, one_mul, map_sub, map_add]
  ring

private lemma opNorm_one_add_X : mulCoeffOpNorm hf (pair 1 1) = 2 := by
  apply le_antisymm
  · apply (mulCoeffOpNorm_le_iff hf (by norm_num : (0 : ℝ) ≤ 2)).2
    intro b
    obtain ⟨x, y, rfl⟩ := exists_pair b
    rw [mul_pair, norm_pair, norm_pair, two_mul]
    apply max_le
    · exact (norm_sub_le x y).trans (add_le_add (le_max_left ..) (le_max_right ..))
    · exact (norm_add_le x y).trans (add_le_add (le_max_left ..) (le_max_right ..))
  · have h := div_le_mulCoeffOpNorm hf (pair 1 1) (pair 1 1)
    rw [mul_pair, norm_pair, norm_pair] at h
    norm_num [Int.norm_eq_abs] at h
    exact h

example : mulCoeffOpNorm hf (pair 1 1) = 2 := opNorm_one_add_X

-- An independent check of the output norm, without the general folding inequality.
example : coeffSupNorm hf (pair 1 1 + pair 1 1 * pair 1 1) = 3 := by
  rw [mul_pair, add_pair, norm_pair]
  norm_num [Int.norm_eq_abs]

-- A client of the inequality; the exact independently computed bound is attained above.
example : coeffSupNorm hf (pair 1 1 + pair 1 1 * pair 1 1) ≤ 3 := by
  have h := coeffSupNorm_add_mul_le hf (pair 1 1) (pair 1 1) (pair 1 1)
  rw [opNorm_one_add_X, norm_pair] at h
  norm_num [Int.norm_eq_abs] at h
  exact h

private lemma centeredLift_const (q : ℕ) [Nontrivial (ZMod q)] (z : ZMod q) :
    centeredLift hf (mk (f.map (Int.castRingHom (ZMod q))) (C z)) = mk f (C z.valMinAbs) := by
  have hmap : f.map (Int.castRingHom (ZMod q)) = X ^ 2 + 1 := by simp [f]
  rw [centeredLift_mk, (modByMonic_eq_self_iff (hf.map _)).2]
  · rw [sum_C_index (by simp), monomial_zero_left]
  · rw [hmap, ← map_one C, degree_X_pow_add_C (by decide : 0 < 2)]
    exact degree_C_le.trans_lt (by decide)

private lemma centeredLift_three_mod_five :
    centeredLift hf (mk (f.map (Int.castRingHom (ZMod 5))) (C 3)) = mk f (C (-2)) := by
  rw [centeredLift_const]
  exact congrArg (fun z => mk f (C z)) (by decide)

example : centeredLift hf (mk (f.map (Int.castRingHom (ZMod 4))) (C 2)) = mk f (C 2) := by
  rw [centeredLift_const]
  exact congrArg (fun z => mk f (C z)) (by decide)

-- Compute the round trip independently: lift `3` to `-2`, then cast `-2` back to `3`.
example : AdjoinRoot.map (Int.castRingHom (ZMod 5)) f _ dvd_rfl
      (centeredLift hf (mk (f.map (Int.castRingHom (ZMod 5))) (C 3))) =
    mk (f.map (Int.castRingHom (ZMod 5))) (C 3) := by
  rw [centeredLift_three_mod_five]
  simp only [mk_C, map_of]
  have h : Int.castRingHom (ZMod 5) (-2) = 3 := by decide
  rw [h]

-- At modulus zero the negative integer is unchanged, with no residue reduction.
example : centeredLift hf (mk (f.map (Int.castRingHom (ZMod 0))) (C (-7))) = mk f (C (-7)) := by
  rw [centeredLift_const]
  rfl

example (r : AdjoinRoot (f.map (Int.castRingHom (ZMod 5)))) :
    AdjoinRoot.map (Int.castRingHom (ZMod 5)) f _ dvd_rfl (centeredLift hf r) = r :=
  map_centeredLift hf r

-- The quotient by the monic constant `1` has zero remainder for every input.
private lemma coeffSupNorm_mod_one (a : AdjoinRoot (1 : ℤ[X])) :
    coeffSupNorm monic_one a = 0 := by
  obtain ⟨p, rfl⟩ := (mk_surjective (g := (1 : ℤ[X]))) a
  simp only [coeffSupNorm_mk, modByMonic_one, coeff_zero]
  exact norm_zero

example : coeffSupNorm monic_one (mk (1 : ℤ[X]) (C 7)) = 0 :=
  coeffSupNorm_mod_one _

example (a : AdjoinRoot (1 : ℤ[X])) : mulCoeffOpNorm monic_one a = 0 := by
  apply le_antisymm
  · apply (mulCoeffOpNorm_le_iff monic_one le_rfl).2
    intro b
    simp only [coeffSupNorm_mod_one, mul_zero, le_refl]
  · simpa only [coeffSupNorm_mod_one, zero_div] using div_le_mulCoeffOpNorm monic_one a 0
