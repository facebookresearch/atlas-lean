/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Digits.DigitRepresentationsConnectedDigraphs
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTypeThreeTwoCyclicIff
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphNegabinaryDigitsOneACompleteIff

/-!
# Negabinary representations with two digits

A characterization of complete pairs of integer digits whose difference in absolute
value is not one. The proof uses a modular obstruction, translation of the digit
digraph, reflection of digit expansions, and the cyclic-vertex criterion for the
normalized digraph.

Statements from Dana Neidmann, [*Exact Covering System Digraphs of Degree 2 and
Non-Standard Binary Representations of
Integers*](https://math.colgate.edu/~integers/aa107/aa107.pdf),
INTEGERS 26 (2026), Article A107.
-/

namespace MetaMathlibExt

private def Complete (a₁ a₂ : ℤ) : Prop :=
  ∀ z : ℤ, ∃ (k : ℕ) (b : ℕ → ℤ), (∀ j ≤ k, b j = a₁ ∨ b j = a₂) ∧
    z = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j

private theorem residue_identity (p : ℕ) (a₁ a₂ z : ℤ)
    (hd : (p : ℤ) ∣ a₂ - a₁) (k : ℕ) (b : ℕ → ℤ)
    (hb : ∀ j ≤ k, b j = a₁ ∨ b j = a₂)
    (hz : z = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j) :
    3 * (z : ZMod p) = (a₁ : ZMod p) * (1 - (-2 : ZMod p) ^ (k + 1)) := by
  have ha : (a₂ : ZMod p) = a₁ := by
    apply sub_eq_zero.mp
    simpa only [Int.cast_sub] using (ZMod.intCast_zmod_eq_zero_iff_dvd (a₂ - a₁) p).mpr hd
  have he : (z : ZMod p) =
      (a₁ : ZMod p) * ∑ j ∈ Finset.range (k + 1), (-2 : ZMod p) ^ j := by
    rw [hz, Int.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hdigit : (b j : ZMod p) = a₁ := by
      rcases hb j (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj) with h | h
      · simp only [h]
      · simpa only [h] using ha
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat, hdigit]
  have hg := geom_sum_mul_neg (-2 : ZMod p) (k + 1)
  rw [he]
  calc
    3 * ((a₁ : ZMod p) * ∑ j ∈ Finset.range (k + 1), (-2 : ZMod p) ^ j) =
        (a₁ : ZMod p) * ((∑ j ∈ Finset.range (k + 1), (-2 : ZMod p) ^ j) *
          (1 - (-2 : ZMod p))) := by ring
    _ = _ := by rw [hg]

private theorem complete_prime_divisor (a₁ a₂ : ℤ) (hc : Complete a₁ a₂)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ (a₁ - a₂).natAbs) : p = 3 := by
  have hd' : (p : ℤ) ∣ a₂ - a₁ := by
    have h := (Int.natAbs_dvd_natAbs (a := (p : ℤ))).mp (by simpa using hd)
    simpa only [neg_sub, dvd_neg] using (dvd_neg.mpr h)
  have ha : (a₁ : ZMod p) ≠ 0 := by
    intro ha
    obtain ⟨k, b, hb, hz⟩ := hc 1
    have he := residue_identity p a₁ a₂ 1 hd' k b hb hz
    have hp3 : p ∣ 3 := by
      apply (ZMod.natCast_eq_zero_iff 3 p).mp
      simpa only [Int.cast_one, mul_one, ha, zero_mul, Nat.cast_ofNat] using he
    have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
    subst p
    have hbzero : ∀ j ≤ k, (b j : ZMod 3) = 0 := by
      intro j hj
      rcases hb j hj with h | h
      · simpa only [h] using ha
      · rw [h]
        have heq := (ZMod.intCast_zmod_eq_zero_iff_dvd (a₂ - a₁) 3).mpr hd'
        simpa only [Int.cast_sub, ha, sub_zero] using heq
    have : (1 : ZMod 3) = 0 := by
      rw [show (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) by rfl, hz, Int.cast_sum]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Int.cast_mul, hbzero j (by simpa only
        [Finset.mem_range, Nat.lt_succ_iff] using hj), zero_mul]
    exact one_ne_zero this
  by_cases h2 : p = 2
  · subst p
    obtain ⟨k, b, hb, hz⟩ := hc (a₁ + 1)
    have he := residue_identity 2 a₁ a₂ (a₁ + 1) hd' k b hb hz
    have hr : (a₁ : ZMod 2) + 1 = a₁ := by
      simpa only [Int.cast_add, Int.cast_one, show (3 : ZMod 2) = 1 by decide,
        one_mul, show (-2 : ZMod 2) = 0 by decide, zero_pow (Nat.succ_ne_zero k),
        sub_zero, mul_one] using he
    have hz : (1 : ZMod 2) = 0 := add_left_cancel (by simpa only [add_zero] using hr)
    exact False.elim (one_ne_zero hz)
  · by_contra h3
    let : Fact p.Prime := ⟨hp⟩
    have hthree : (3 : ZMod p) ≠ 0 := by
      intro ht
      have hd3 := (ZMod.natCast_eq_zero_iff 3 p).mp ht
      exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd3)
    have htwo : (-2 : ZMod p) ≠ 0 := by
      intro ht
      have hd2 := (ZMod.natCast_eq_zero_iff 2 p).mp (neg_eq_zero.mp ht)
      exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2)
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective ((a₁ : ZMod p) / (3 : ZMod p))
    obtain ⟨k, b, hb, he⟩ := hc z
    have hr := residue_identity p a₁ a₂ z hd' k b hb he
    have hcancel : (3 : ZMod p) * ((a₁ : ZMod p) / (3 : ZMod p)) = a₁ :=
      mul_div_cancel₀ _ hthree
    rw [hz, hcancel] at hr
    have hn := pow_ne_zero (k + 1) htwo
    have : (a₁ : ZMod p) * (-2 : ZMod p) ^ (k + 1) = 0 := by
      apply sub_eq_self.mp
      simpa only [mul_sub, mul_one] using hr.symm
    exact (mul_ne_zero ha hn) this

private theorem complete_difference (a₁ a₂ : ℤ) (hc : Complete a₁ a₂) :
    ∃ m : ℕ, |a₁ - a₂| = 3 ^ m := by
  have hn : (a₁ - a₂).natAbs ≠ 0 := by
    intro hn
    have hd : 5 ∣ (a₁ - a₂).natAbs := by rw [hn]; exact dvd_zero 5
    have he := complete_prime_divisor a₁ a₂ hc 5 (by decide) hd
    norm_num at he
  have he := Nat.eq_prime_pow_of_unique_prime_dvd hn
    (fun {p} hp hd => complete_prime_divisor a₁ a₂ hc p hp hd)
  exact ⟨(a₁ - a₂).natAbs.primeFactorsList.length, by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Int.natCast_natAbs] using
      congrArg (fun n : ℕ => (n : ℤ)) he⟩

private theorem complete_not_dvd_three (a₁ a₂ : ℤ) (hc : Complete a₁ a₂)
    (hd : (3 : ℤ) ∣ a₁ - a₂) : ¬ 3 ∣ a₁ ∧ ¬ 3 ∣ a₂ := by
  have h1 : ¬ (3 : ℤ) ∣ a₁ := by
    intro h1
    have h2 : (3 : ℤ) ∣ a₂ := by omega
    obtain ⟨k, b, hb, hz⟩ := hc 1
    have hdiv : (3 : ℤ) ∣ (1 : ℤ) := by
      rw [hz]
      apply Finset.dvd_sum
      intro j hj
      apply dvd_mul_of_dvd_left
      rcases hb j (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj) with h | h
      · simpa only [h] using h1
      · simpa only [h] using h2
    norm_num at hdiv
  exact ⟨h1, fun h2 => h1 (by omega)⟩

private theorem exact_cover (a₁ a₂ : ℤ) (ho : Odd (a₁ - a₂)) :
    ∀ n : ℤ, ∃! i : Fin 2, (-2 : ℤ) ∣ n - (![a₁, a₂] i) := by
  intro n
  have hodd := Int.odd_iff.mp ho
  by_cases hx : (n - a₁) % 2 = 0
  · refine ⟨0, ?_, ?_⟩
    · change (-2 : ℤ) ∣ n - a₁
      rw [neg_dvd]
      omega
    · intro i hi
      rw [neg_dvd] at hi
      fin_cases i
      · rfl
      · change (2 : ℤ) ∣ n - a₂ at hi
        omega
  · refine ⟨1, ?_, ?_⟩
    · change (-2 : ℤ) ∣ n - a₂
      rw [neg_dvd]
      omega
    · intro i hi
      rw [neg_dvd] at hi
      fin_cases i
      · change (2 : ℤ) ∣ n - a₁ at hi
        omega
      · rfl

private theorem complete_iff_graph (a₁ a₂ : ℤ) (ho : Odd (a₁ - a₂)) :
    Complete a₁ a₂ ↔
      (∀ m n : ℤ, Relation.EqvGen (ecsdAdj ![-2, -2] ![a₁, a₂]) m n) ∧
        Relation.TransGen (ecsdAdj ![-2, -2] ![a₁, a₂]) 0 0 := by
  have he := ecsd_digit_representation_iff 2 (by decide) (-2) (by norm_num)
    ![a₁, a₂] (exact_cover a₁ a₂ ho)
  have hvec : (fun _ : Fin 2 => (-2 : ℤ)) = ![-2, -2] := by
    funext i
    fin_cases i <;> rfl
  rw [hvec] at he
  simpa only [Complete, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] using he

private theorem connected_transport (R S : ℤ → ℤ → Prop) (e : R ≃r S)
    (hc : ∀ m n : ℤ, Relation.EqvGen R m n) :
    ∀ m n : ℤ, Relation.EqvGen S m n := by
  intro m n
  let T : ℤ → ℤ → Prop := fun x y => Relation.EqvGen S (e x) (e y)
  let : IsEquiv ℤ T := ((Relation.EqvGen.is_equivalence S).comap e).isEquiv
  have h := Relation.EqvGen.eqvGen_le (r' := T)
    (fun _ _ h => Relation.EqvGen.rel _ _ (e.map_rel_iff.mpr h))
    _ _ (hc (e.symm m) (e.symm n))
  simpa only [T, e.apply_symm_apply] using h

private theorem complete_mod_one (x y : ℤ) (hx : x % 3 = 1)
    (m : ℕ) (hm : 0 < m) (hd : y - x = (3 : ℤ) ^ m) :
    Complete x y ↔ max |x| |y| ≤ 2 * (y - x) - 1 := by
  let a : ℕ := 3 ^ m + 1
  let k : ℤ := (1 - x) / 3
  have hk : 3 * k = 1 - x := by dsimp [k]; omega
  have haCast : (a : ℤ) = y - x + 1 := by
    dsimp [a]
    rw [hd]
  have haEven : Even a := (show Odd (3 : ℕ) by decide).pow.add_odd (by decide)
  have haMod : a % 3 = 1 := by
    have hp : (3 : ℕ) ∣ 3 ^ m := dvd_pow_self 3 (Nat.ne_of_gt hm)
    dsimp [a]
    omega
  have ho : Odd (x - y) := by
    have hp : Odd ((3 : ℤ) ^ m) := (show Odd (3 : ℤ) by decide).pow
    rw [← hd] at hp
    simpa only [neg_sub] using hp.neg
  have hnorm : (fun i : Fin 2 => ![x, y] i - ((![-2, -2] : Fin 2 → ℤ) i - 1) * k) =
      ![1, (a : ℤ)] := by
    funext i
    fin_cases i
    · change x - ((-2 : ℤ) - 1) * k = 1
      omega
    · change y - ((-2 : ℤ) - 1) * k = (a : ℤ)
      omega
  obtain ⟨e, he⟩ : ∃ e : ecsdAdj ![-2, -2] ![x, y] ≃r
      ecsdAdj ![-2, -2] ![1, (a : ℤ)], ∀ n, e n = n + k := by
    have hs := ecsdAdj_shift_relIso (![-2, -2] : Fin 2 → ℤ) ![x, y] k
    rw [hnorm] at hs
    exact hs
  have hbase : Complete 1 (a : ℤ) :=
    (negabinary_digits_one_a_complete_iff (a : ℤ)).mpr ⟨m, Or.inl (by
      rw [haCast, hd]
      ring)⟩
  have haEvenInt : Even (a : ℤ) := haEven.natCast
  have hbaseOdd : Odd (1 - (a : ℤ)) := (show Odd (1 : ℤ) by decide).sub_even haEvenInt
  have hconn := ((complete_iff_graph 1 (a : ℤ) hbaseOdd).mp hbase).1
  have hsource := connected_transport _ _ e.symm hconn
  have he0 : e 0 = k := by simpa only [zero_add] using he 0
  have hek : e.symm k = 0 := by
    apply e.injective
    simpa only [e.apply_symm_apply] using he0.symm
  have hcyc : Relation.TransGen (ecsdAdj ![-2, -2] ![x, y]) 0 0 ↔
      Relation.TransGen (ecsdAdj ![-2, -2] ![1, (a : ℤ)]) k k := by
    constructor
    · intro h
      simpa only [Function.onFun, he0] using Relation.TransGen.lift e
        (fun _ _ h => e.map_rel_iff.mpr h) _ _ h
    · intro h
      simpa only [Function.onFun, hek] using Relation.TransGen.lift e.symm
        (fun _ _ h => e.symm.map_rel_iff.mpr h) _ _ h
  rw [complete_iff_graph x y ho]
  rw [and_iff_right hsource, hcyc, ecsd_type_three_two_cyclic_iff a haEven haMod k]
  have hy : y % 3 = 1 := by
    have hp : (3 : ℤ) ∣ y - x := by
      rw [hd]
      exact dvd_pow_self 3 (Nat.ne_of_gt hm)
    omega
  rw [max_le_iff, abs_le, abs_le]
  rw [haCast]
  omega

private theorem complete_swap (x y : ℤ) : Complete x y ↔ Complete y x := by
  simp only [Complete, or_comm]

private theorem complete_neg (x y : ℤ) (hc : Complete x y) : Complete (-x) (-y) := by
  intro z
  obtain ⟨k, b, hb, hz⟩ := hc (-z)
  refine ⟨k, fun j => -b j, ?_, ?_⟩
  · intro j hj
    rcases hb j hj with h | h
    · exact Or.inl (congrArg Neg.neg h)
    · exact Or.inr (congrArg Neg.neg h)
  · simpa only [neg_mul, Finset.sum_neg_distrib, neg_neg] using congrArg Neg.neg hz

private theorem complete_ordered_power (x y : ℤ) (m : ℕ)
    (hm : 0 < m) (hd : y - x = (3 : ℤ) ^ m) (hx : ¬ (3 : ℤ) ∣ x) :
    Complete x y ↔ max |x| |y| ≤ 2 * (y - x) - 1 := by
  by_cases hmod : x % 3 = 1
  · exact complete_mod_one x y hmod m hm hd
  · have hdiv : (3 : ℤ) ∣ y - x := by
      rw [hd]
      exact dvd_pow_self 3 (Nat.ne_of_gt hm)
    have hy : (-y) % 3 = 1 := by omega
    have hneg : Complete x y ↔ Complete (-y) (-x) := by
      constructor
      · intro h
        exact complete_neg y x ((complete_swap x y).mp h)
      · intro h
        have hn : Complete y x := by simpa only [neg_neg] using complete_neg (-y) (-x) h
        exact (complete_swap y x).mp hn
    rw [hneg]
    simpa only [abs_neg, neg_sub_neg, max_comm] using
      complete_mod_one (-y) (-x) hy m hm (by simpa only [neg_sub_neg] using hd)

private theorem complete_power_iff (x y : ℤ) (m : ℕ) (hm : 0 < m)
    (hd : |x - y| = (3 : ℤ) ^ m) (hx : ¬ (3 : ℤ) ∣ x) (hy : ¬ (3 : ℤ) ∣ y) :
    Complete x y ↔ max |x| |y| ≤ 2 * |x - y| - 1 := by
  have hp : 0 < (3 : ℤ) ^ m := pow_pos (by norm_num) m
  have hn : x ≠ y := by
    intro he
    rw [he, sub_self, abs_zero] at hd
    omega
  rcases lt_or_gt_of_ne hn with hlt | hlt
  · have habs : |x - y| = y - x := by rw [abs_of_nonpos (by omega)]; omega
    rw [habs] at hd ⊢
    exact complete_ordered_power x y m hm hd hx
  · have habs : |x - y| = x - y := abs_of_nonneg (by omega)
    rw [complete_swap x y, habs]
    rw [habs] at hd
    simpa only [max_comm] using complete_ordered_power y x m hm hd hy

/-- **Negabinary representations with two digits.** Let $a_1, a_2 \in \mathbb{Z}$ with
$|a_1 - a_2| \ne 1$. Every integer $z$ can be written as $z = \sum_{j=0}^{k} b_j (-2)^j$ for some
$k \in \mathbb{N}$ and digits $b_0, \dots, b_k \in \{a_1, a_2\}$ if and only if
$|a_1 - a_2| = 3^m$ for some integer $m \ge 0$, neither $a_1$ nor $a_2$ is divisible by $3$, and
$\max\{|a_1|, |a_2|\} \le 2|a_1 - a_2| - 1$.

The hypothesis $|a_1 - a_2| \ne 1$ restricts the printed statement, which fails when
$|a_1 - a_2| = 1$: the digits $\{1, 2\}$ represent every integer, yet $\max\{1, 2\} = 2 > 1$.
The paper's alternative $\{a_1, a_2\} = \{0, \pm 1\}$ lies in the excluded case and is dropped.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Corollary 2
(`integers-2026-A107-cor-2`). -/
public theorem negabinary_two_digits_complete_iff (a₁ a₂ : ℤ) (h : |a₁ - a₂| ≠ 1) :
    (∀ z : ℤ, ∃ (k : ℕ) (b : ℕ → ℤ), (∀ j ≤ k, b j = a₁ ∨ b j = a₂) ∧
        z = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j) ↔
      (∃ m : ℕ, |a₁ - a₂| = 3 ^ m) ∧ ¬ 3 ∣ a₁ ∧ ¬ 3 ∣ a₂ ∧
        max |a₁| |a₂| ≤ 2 * |a₁ - a₂| - 1
 := by
  constructor
  · intro hc
    obtain ⟨m, hd⟩ := complete_difference a₁ a₂ hc
    have hm : 0 < m := by
      cases m with
      | zero => exact False.elim (h (by simpa only [pow_zero] using hd))
      | succ n => omega
    have hdiv : (3 : ℤ) ∣ a₁ - a₂ := by
      apply (dvd_abs (3 : ℤ) (a₁ - a₂)).mp
      rw [hd]
      exact dvd_pow_self 3 (Nat.ne_of_gt hm)
    obtain ⟨h1, h2⟩ := complete_not_dvd_three a₁ a₂ hc hdiv
    exact ⟨⟨m, hd⟩, h1, h2, (complete_power_iff a₁ a₂ m hm hd h1 h2).mp hc⟩
  · rintro ⟨⟨m, hd⟩, h1, h2, hb⟩
    have hm : 0 < m := by
      cases m with
      | zero => exact False.elim (h (by simpa only [pow_zero] using hd))
      | succ n => omega
    exact (complete_power_iff a₁ a₂ m hm hd h1 h2).mpr hb

end MetaMathlibExt
