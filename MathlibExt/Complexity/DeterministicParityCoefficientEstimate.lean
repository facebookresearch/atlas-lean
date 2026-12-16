/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import MathlibExt.Combinatorics.FiniteField.SmallBias
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open scoped symmDiff

private def sign (z : ZMod 2) : ℝ := if z = 1 then -1 else 1
private lemma sign_add (u v : ZMod 2) : sign (u+v) = sign u * sign v := by
  have cases₂ : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  rcases cases₂ u with e|e <;> rcases cases₂ v with h|h <;>
    simp [e,h,sign,show (1+1 : ZMod 2)=0 by decide]
private lemma charSum {n} (v : Fin n → ZMod 2) (S : Finset (Fin n)) :
    cubeChi n S (fun i => decide (v i ≠ 1)) = sign (∑ i ∈ S, v i) := by
  induction S using Finset.induction_on with
  | empty => simp [sign]
  | @insert i S hi ih =>
    simp only [cubeChi,prod_insert hi] at ih ⊢
    rw [sum_insert hi,sign_add,ih]; by_cases e : v i = 1 <;> simp [sign,e]

private lemma pairProduct {n} (S T : Finset (Fin n)) (x : BoolCube n) :
    cubeChi n S x * cubeChi n T x = cubeChi n (S ∆ T) x := by
  have all (R : Finset (Fin n)) : cubeChi n R x = ∏ i, if i ∈ R then cubeVal (x i) else 1 := by
    simp [cubeChi]
  simp_rw [all]; rw [← prod_mul_distrib]; apply prod_congr rfl; intro i _
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [Finset.mem_symmDiff,hs,ht]

private lemma generator_bias {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] {n s : ℕ}
    (enc : F ≃ₗ[ZMod 2] (Fin s → ZMod 2)) (V : Finset (Fin n)) (hV : V.Nonempty) :
    |𝔼 u : F × F, cubeChi n V (fun i => decide (dotProduct (enc (u.1^i.val)) (enc u.2) ≠ 1))| ≤
      (n-1 : ℕ) / (Fintype.card F : ℝ) := by
  classical
  let bit (u : F × F) (i : Fin n) := dotProduct (enc (u.1^i.val)) (enc u.2)
  let χ (u : F × F) := cubeChi n V (fun i => decide (bit u i ≠ 1))
  let odd (u : F × F) := Odd (V.filter fun i => bit u i = 1).card
  have parity (u) : odd u ↔ ∑ i ∈ V, bit u i = 1 := by
    rw [show odd u ↔ _ from ZMod.natCast_eq_one_iff_odd.symm,natCast_card_filter]
    simp_rw [(by decide : ∀ c : ZMod 2, (if c = 1 then 1 else 0) = c)]
  have signed (u) : χ u = 1 - 2 * (if odd u then (1 : ℝ) else 0) := by
    dsimp only [χ]; rw [charSum]; by_cases h : odd u <;> norm_num [sign,← parity,h]
  have avg (v : Fin s → ZMod 2) : 0 ≤ 𝔼 b : F, sign (dotProduct v (enc b)) := by
    by_cases z : v = 0
    · simp [z,sign]
    · obtain ⟨j,hj⟩ := Function.ne_iff.mp z
      have one : v j = 1 := (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _ hj
      let d := enc.symm (Pi.single j 1)
      have eq := Fintype.expect_equiv (Equiv.addRight d) (fun b => sign (dotProduct v (enc b)))
        (fun b => -sign (dotProduct v (enc b))) (fun b => by
          change sign (dotProduct v (enc b)) = -sign (dotProduct v (enc (b + d)))
          rw [map_add,dotProduct_add,sign_add]
          simp [d,one,show sign 1 = -1 by simp [sign]])
      rw [expect_neg_distrib] at eq; linarith
  have nn : 0 ≤ 𝔼 u, χ u := by
    rw [← univ_product_univ,expect_product]; apply expect_nonneg; intro a _
    have point (b : F) : χ (a,b) = sign (dotProduct (enc (∑ i ∈ V, a^i.val)) (enc b)) := by
      dsimp only [χ,bit]; rw [charSum,map_sum,sum_dotProduct]
    simp_rw [point]; exact avg _
  change |𝔼 u, χ u| ≤ _; rw [abs_of_nonneg nn]
  have h := FiniteField.odd_dotProduct_power_count enc V hV
  let O := (univ : Finset (F × F)).filter odd
  have bound : (Fintype.card F : ℝ)^2 ≤ 2 * (O.card : ℝ) + ((n-1 : ℕ) : ℝ) * Fintype.card F := by
    exact_mod_cast h
  have eq : (𝔼 u, if odd u then (1 : ℝ) else 0) = (O.card : ℝ)/(Fintype.card F : ℝ)^2 := by
    rw [Fintype.expect_eq_sum_div_card, ← sum_filter]; simp [O,sq]
  simp_rw [signed,expect_sub_distrib,Fintype.expect_const, ← mul_expect,eq]
  have fc : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  field_simp; nlinarith only [bound,fc]

/-- **Deterministic coefficient estimation from field-pair queries.** Encode a field $F$ of
order $2^s$ by $s$ binary coordinates through an $\mathbb F_2$-linear bijection. For every pair
of field elements $a,b$, query $f$ on the bits obtained by taking the binary dot products of the
encodings of $a^i$ and $b$, for $0\le i<n$, a bit being true exactly when its dot product is $0$.
Average the replies multiplied by the target parity $\chi_U$ to estimate $\widehat f(U)$. Using
$2^{2s}$ queries, the additive error is at most $(n-1)2^{-s}\sum_T|\widehat f(T)|$, with the
numerator truncated to zero when $n=0$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Proposition 6.40, p. 157, gives deterministic coefficient estimation with
error $\varepsilon$ under a spectral one-norm promise, using the small-bias construction of
Theorem 6.30, p. 153. The exact bound with zero-based powers, supplied field and encoding, and
the empty-input convention are proved here; no runtime is asserted. -/
theorem deterministic_parity_coefficient_estimate {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {s n : ℕ} (enc : F ≃ₗ[ZMod 2] (Fin s → ZMod 2))
    (f : BoolCube n → ℝ) (U : Finset (Fin n)) :
    let x := fun (u : F × F) (i : Fin n) => decide (dotProduct (enc (u.1^i.val)) (enc u.2) ≠ 1)
    let est := 𝔼 u : F × F, f (x u) * cubeChi n U (x u)
    Fintype.card (F × F) = 2^(2*s) ∧ |est - boolFourierCoeff n f U| ≤
      (((n-1 : ℕ) : ℝ) / 2^s) * ∑ T, |boolFourierCoeff n f T| := by
  intro x est
  have card : Fintype.card F = 2^s := by rw [Fintype.card_congr enc.toEquiv]; simp [ZMod.card]
  refine ⟨by rw [Fintype.card_prod,card,two_mul,pow_add],?_⟩
  let a := boolFourierCoeff n f
  let b (T) := 𝔼 u : F × F, cubeChi n (T ∆ U) (x u)
  have diagonal : b U = 1 := by simp [b]
  have eq : est = ∑ T, a T * b T := by
    change (𝔼 u, f (x u) * cubeChi n U (x u)) = _
    conv_lhs => enter [2,u,1]; rw [← sum_boolFourierCoeff_mul_cubeChi f (x u)]
    simp only [sum_mul,mul_assoc,pairProduct,expect_sum_comm, ← mul_expect,a,b]
  rw [eq, ← sum_erase_add _ _ (mem_univ U),diagonal,mul_one,
    show boolFourierCoeff n f U = a U from rfl,
    add_sub_cancel_right]
  let β : ℝ := ((n-1 : ℕ) : ℝ) / 2^s
  calc _ ≤ ∑ T ∈ univ.erase U, |a T * b T| := abs_sum_le_sum_abs ..
       _ ≤ ∑ T ∈ univ.erase U, β * |a T| := by
         apply sum_le_sum; intro T hT
         have ne := (mem_erase.mp hT).1
         have bound := generator_bias enc (T ∆ U) (nonempty_iff_ne_empty.mpr (by simpa using ne))
         rw [card] at bound; push_cast at bound
         rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_right bound (abs_nonneg _)
       _ ≤ ∑ T, β * |a T| := sum_le_sum_of_subset_of_nonneg (erase_subset ..) fun T _ _ => by
         dsimp [β]; positivity
       _ = _ := (mul_sum ..).symm

end BooleanCube
