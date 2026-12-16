/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.DDHWorstCaseDecider
import Mathlib.Algebra.Group.TypeTags.Finite

/-! # Regression checks for the worst-case DDH decider

With no samples, the decider always answers false. In the group `Multiplicative (ZMod 5)` of
prime order 5 with generator `g = ofAdd 1`, the distinguisher that tests `z = x y` on
`(g ^ x, g ^ y, g ^ z)` accepts every real triple and one random triple in five, so its DDH
advantage is `4/5`. With `n = 1` and `N = 59` samples (`25 · 3 ≤ 2 · 59 · (4/5)²`), the decider
built from it errs with probability at most `e⁻¹` on every input. -/

namespace Cslib.Crypto.PublicKey.DDHRerandomization

open Cslib.Probability.PMF

-- With no samples every fraction is `0`, so the decider always answers false.
private theorem worstCaseDecider_zero {G : Type*} [CommGroup G] {S : Type} [Fintype S]
    [Nonempty S] (q : ℕ) [NeZero q] (g : G) (D : G → G → G → S → Bool) (u v w : G) :
    worstCaseDecider q g D 0 u v w = PMF.pure false := by
  simp only [worstCaseDecider, CharP.cast_eq_zero, div_zero, sub_self, lt_self_iff_false,
    decide_false]
  exact PMF.map_const _ false

private abbrev G₅ := Multiplicative (ZMod 5)
private abbrev g : G₅ := Multiplicative.ofAdd 1

private instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem generating (X : G₅) : X ∈ Subgroup.zpowers g := by
  refine Subgroup.mem_zpowers_iff.mpr ⟨X.toAdd.val, ?_⟩
  apply Multiplicative.toAdd.injective
  rw [toAdd_zpow, show (g.toAdd : ZMod 5) = 1 from rfl, zsmul_one, Int.cast_natCast,
    ZMod.natCast_zmod_val]

private theorem order_five : Fintype.card G₅ = 5 := by simp [G₅, ZMod.card]

private theorem gpow_g (a : ZMod 5) : gpow g a = Multiplicative.ofAdd a := by
  apply Multiplicative.toAdd.injective
  rw [gpow, toAdd_pow, show (g.toAdd : ZMod 5) = 1 from rfl, nsmul_one, ZMod.natCast_zmod_val]
  rfl

-- The distinguisher accepts exactly the Diffie–Hellman triples.
private def dhTest (X Y Z : G₅) (_ : Unit) : Bool := decide (Z.toAdd = X.toAdd * Y.toAdd)

-- It accepts every real triple.
private theorem real_eq : (ElGamal.ddhReal 5 g dhTest true).toReal = 1 := by
  have h : (fun ω : ZMod 5 × ZMod 5 × Unit =>
      dhTest (gpow g ω.1) (gpow g ω.2.1) (gpow g (ω.1 * ω.2.1)) ω.2.2) = fun _ => true := by
    funext ω
    simp [dhTest, gpow_g]
  rw [ElGamal.ddhReal, h, show (fun _ : ZMod 5 × ZMod 5 × Unit => true) = Function.const _ true from
    rfl, PMF.map_const, PMF.pure_apply_self, ENNReal.toReal_one]

-- It accepts a random triple with probability `1/5`: 25 of the 125 exponent triples.
private theorem rand_eq : (ElGamal.ddhRand 5 g dhTest true).toReal = 1 / 5 := by
  have h : (fun ω : ZMod 5 × ZMod 5 × ZMod 5 × Unit =>
      dhTest (gpow g ω.1) (gpow g ω.2.1) (gpow g ω.2.2.1) ω.2.2.2) =
      fun ω => decide (ω.2.2.1 = ω.1 * ω.2.1) := by
    funext ω
    simp [dhTest, gpow_g]
  have hcount : (Finset.univ.filter fun ω : ZMod 5 × ZMod 5 × ZMod 5 × Unit =>
      true = decide (ω.2.2.1 = ω.1 * ω.2.1)).card = 25 := by decide
  rw [ElGamal.ddhRand, h, PMF.map_apply, tsum_fintype]
  simp only [uniformOfFintype_apply, Fintype.card_prod, ZMod.card, Fintype.card_unit]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcount]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

private theorem advantage : (4 / 5 : ℝ) ≤ ElGamal.ddhAdvantage 5 g dhTest := by
  rw [ElGamal.ddhAdvantage, real_eq, rand_eq]
  norm_num [abs_of_pos]

-- With 59 samples, the decider built from `dhTest` errs with probability at most `e⁻¹`.
private theorem dhTest_decider (u v w : G₅) :
    (IsDHTriple 5 g u v w → (worstCaseDecider 5 g dhTest 59 u v w false).toReal ≤ Real.exp (-1)) ∧
      (¬ IsDHTriple 5 g u v w →
        (worstCaseDecider 5 g dhTest 59 u v w true).toReal ≤ Real.exp (-1)) := by
  have h := worstCaseDecider_spec generating order_five dhTest (ε := 4 / 5) (by norm_num)
    advantage (n := 1) (N := 59) (by norm_num) u v w
  simpa using h

end Cslib.Crypto.PublicKey.DDHRerandomization
