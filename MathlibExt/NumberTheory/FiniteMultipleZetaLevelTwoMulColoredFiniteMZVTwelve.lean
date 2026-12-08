/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Bernoulli
public import MathlibExt.NumberTheory.FiniteMultipleZetaLevelColoredFiniteMZVOneEqPowMulSumProd
import Mathlib.NumberTheory.ZetaValues
import MathlibExt.NumberTheory.Bernoulli.TruncatedSumModPrime


/-!
# Level-12 colored finite zeta values and Bernoulli numbers

For every odd natural weight `k ≥ 3`, both level-12 identities hold modulo all sufficiently
large primes. The proof converts the colored sums to interval sums, replaces inverse powers
by powers in the finite field, and evaluates the sums with Bernoulli polynomials. Reflection
at the even index `p - k` identifies the endpoints, and the multiplication identities give
the values at one third, one quarter, and one sixth. Reduction takes place in the subring
of rational numbers whose denominators are prime to `p`.

Statements from Shin-ichiro Seki, *Regular Primes, Non-Wieferich Primes, and Finite
Multiple Zeta Values of Level N*, INTEGERS 24 (2024), Article A22 (arXiv:2310.06809).
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Finset Polynomial

private noncomputable def integralReduction (p : ℕ) [Fact p.Prime] :
    (Rat.padicValuation p).integer →+* ZMod p where
  toFun x := (x.val : ZMod p)
  map_zero' := Rat.cast_zero
  map_one' := Rat.cast_one
  map_add' x y := Rat.cast_add_of_ne_zero
    (mt (ZMod.natCast_eq_zero_iff _ _).mp (Rat.padicValuation_le_one_iff.mp x.property))
    (mt (ZMod.natCast_eq_zero_iff _ _).mp (Rat.padicValuation_le_one_iff.mp y.property))
  map_mul' x y := Rat.cast_mul_of_ne_zero
    (mt (ZMod.natCast_eq_zero_iff _ _).mp (Rat.padicValuation_le_one_iff.mp x.property))
    (mt (ZMod.natCast_eq_zero_iff _ _).mp (Rat.padicValuation_le_one_iff.mp y.property))

private lemma bernoulli_coeff_integral (p n : ℕ) [Fact p.Prime] (hn : n + 1 < p) :
    (↑(Polynomial.bernoulli n).coeffs : Set ℚ) ⊆ (Rat.padicValuation p).integer := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Polynomial.mem_coeffs_iff.mp hx
  rw [Polynomial.coeff_bernoulli]
  split_ifs with hi
  · apply (Rat.padicValuation p).integer.mul_mem
    · by_cases h : n - i = 1
      · rw [h, _root_.bernoulli_one]
        change Rat.padicValuation p (-1 / 2 : ℚ) ≤ 1
        rw [Rat.padicValuation_le_one_iff]
        norm_num
        exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
      · rw [bernoulli_eq_bernoulli'_of_ne_one h]
        exact padicValuation_bernoulli'_le_one _ (by omega)
    · exact natCast_mem _ _
  · exact (Rat.padicValuation p).integer.zero_mem

private noncomputable def integralBernoulli (p n : ℕ) [Fact p.Prime]
    (hn : n + 1 < p) : Polynomial (Rat.padicValuation p).integer :=
  (Polynomial.bernoulli n).toSubring _ (bernoulli_coeff_integral p n hn)

private lemma integralBernoulli_map (p n : ℕ) [Fact p.Prime] (hn : n + 1 < p) :
    (integralBernoulli p n hn).map (Rat.padicValuation p).integer.subtype =
      Polynomial.bernoulli n :=
  Polynomial.map_toSubring _ _ _

private lemma integralBernoulli_eval (p n : ℕ) [Fact p.Prime] (hn : n + 1 < p)
    (x : (Rat.padicValuation p).integer) :
    ((integralBernoulli p n hn).eval x).val = (Polynomial.bernoulli n).eval (x : ℚ) := by
  rw [← integralBernoulli_map p n hn]
  exact (Polynomial.eval_map_apply (Rat.padicValuation p).integer.subtype x).symm

private lemma inv_nat_integral (p d : ℕ) [Fact p.Prime] (hd : 0 < d) (hdp : d < p) :
    (d : ℚ)⁻¹ ∈ (Rat.padicValuation p).integer := by
  change Rat.padicValuation p (d : ℚ)⁻¹ ≤ 1
  rw [map_inv₀, Rat.padicValuation_natCast]
  have hu : Int.padicValuation p (d : ℤ) = 1 := by
    rw [Int.padicValuation_eq_one_iff, Int.natCast_dvd_natCast]
    exact Nat.not_dvd_of_pos_of_lt hd hdp
  simp [hu]

private lemma bernoulli_fraction_values (n : ℕ) (hn : Even n) :
    2 * (Polynomial.bernoulli n).eval (1 / 4) =
        ((2 / (2 : ℚ) ^ n) ^ 2 - 2 / (2 : ℚ) ^ n) * _root_.bernoulli n ∧
      2 * (Polynomial.bernoulli n).eval (1 / 6) =
        (2 / (2 : ℚ) ^ n - 1) * (3 / (3 : ℚ) ^ n - 1) * _root_.bernoulli n ∧
      2 * (Polynomial.bernoulli n).eval (1 / 3) =
        (3 / (3 : ℚ) ^ n - 1) * _root_.bernoulli n := by
  have hr (x : ℚ) : bernoulliFun n (x : ℝ) =
      ((Polynomial.bernoulli n).eval x : ℚ) :=
    Polynomial.eval_map_apply (algebraMap ℚ ℝ) x
  have hf (a b : ℕ) : bernoulliFun n ((a : ℝ) / b) =
      ((Polynomial.bernoulli n).eval ((a : ℚ) / b) : ℚ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using hr ((a : ℚ) / b)
  have hf12 := hf 1 2
  have hf14 := hf 1 4
  have hf34 := hf 3 4
  have hf13 := hf 1 3
  have hf23 := hf 2 3
  have hf16 := hf 1 6
  norm_num only [Nat.cast_ofNat] at hf12 hf14 hf34 hf13 hf23 hf16
  have hs (x : ℚ) : (Polynomial.bernoulli n).eval (1 - x) =
      (Polynomial.bernoulli n).eval x := by
    rw [Polynomial.bernoulli_eval_one_sub, hn.neg_one_pow, one_mul]
  have hhalf : (Polynomial.bernoulli n).eval (1 / 2) =
      (2 / (2 : ℚ) ^ n - 1) * _root_.bernoulli n := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rw [← hr]
    simpa using bernoulliFun_eval_half n
  have hquarter := bernoulliFun_mul n (m := 2) (by decide) (1 / 4)
  norm_num [Finset.sum_range_succ] at hquarter
  rw [hf12, hf14, hf34,
    show (3 / 4 : ℚ) = 1 - 1 / 4 by norm_num, hs] at hquarter
  have hq : (Polynomial.bernoulli n).eval (1 / 2) =
      (2 : ℚ) ^ n / 2 * (2 * (Polynomial.bernoulli n).eval (1 / 4)) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    simpa only [← two_mul, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_ofNat] using hquarter
  have hthird := bernoulliFun_mul n (m := 3) (by decide) 0
  norm_num [Finset.sum_range_succ] at hthird
  have ht : _root_.bernoulli n = (3 : ℚ) ^ n / 3 *
      (_root_.bernoulli n + 2 * (Polynomial.bernoulli n).eval (1 / 3)) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rw [hf13, hf23, show (2 / 3 : ℚ) = 1 - 1 / 3 by norm_num, hs] at hthird
    simp only [bernoulliFun_eval_zero] at hthird
    linear_combination hthird
  have hsixth := bernoulliFun_mul n (m := 2) (by decide) (1 / 6)
  norm_num [Finset.sum_range_succ] at hsixth
  have hv : (Polynomial.bernoulli n).eval (1 / 3) = (2 : ℚ) ^ n / 2 *
      ((Polynomial.bernoulli n).eval (1 / 6) + (Polynomial.bernoulli n).eval (1 / 3)) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rw [hf13, hf16, hf23, show (2 / 3 : ℚ) = 1 - 1 / 3 by norm_num, hs]
      at hsixth
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div,
      Rat.cast_pow, Rat.cast_ofNat] using hsixth
  have h2 : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 : (3 : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hhalf] at hq
  generalize ha : (2 : ℚ) ^ n = a at *
  generalize hb : (3 : ℚ) ^ n = b at *
  field_simp at hq ht hv
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination -hq
  · field_simp
    linear_combination -2 * b * hv - (2 - a) * ht
  · field_simp
    linear_combination -ht

private noncomputable def reducedBernoulli (p n : ℕ) [Fact p.Prime] (hn : n + 1 < p) :
    Polynomial (ZMod p) :=
  (integralBernoulli p n hn).map (integralReduction p)

private lemma integralReduction_inv (p d : ℕ) [Fact p.Prime] (hd : 0 < d) (hdp : d < p) :
    integralReduction p ⟨(d : ℚ)⁻¹, inv_nat_integral p d hd hdp⟩ = (d : ZMod p)⁻¹ := by
  change (Rat.cast ((d : ℚ)⁻¹) : ZMod p) = _
  rw [Rat.cast_inv_of_ne_zero, Rat.cast_natCast]
  rw [Rat.num_natCast, Int.cast_natCast]
  exact mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt hd hdp)

private lemma reducedBernoulli_step (p n a : ℕ) [Fact p.Prime] (hn : n + 1 < p) :
    (reducedBernoulli p n hn).eval ((a + 1 : ℕ) : ZMod p) -
        (reducedBernoulli p n hn).eval (a : ZMod p) = (n : ZMod p) * (a : ZMod p) ^ (n - 1) := by
  have h : (integralBernoulli p n hn).eval ((a : (Rat.padicValuation p).integer) + 1) -
      (integralBernoulli p n hn).eval (a : (Rat.padicValuation p).integer) =
        (n : (Rat.padicValuation p).integer) * (a : (Rat.padicValuation p).integer) ^ (n - 1) := by
    apply Subtype.ext
    simp only [AddSubgroupClass.coe_sub, Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast,
      integralBernoulli_eval, Subring.coe_add, Subring.coe_one]
    rw [add_comm (a : ℚ) 1]
    linear_combination Polynomial.bernoulli_eval_one_add n (a : ℚ)
  have h' := congrArg (integralReduction p) h
  simpa only [reducedBernoulli, map_sub, map_mul, map_pow, map_natCast, map_add, map_one,
    ← Polynomial.eval_map_apply, Nat.cast_add, Nat.cast_one] using h'

private lemma reducedBernoulli_sum (p n a b : ℕ) [Fact p.Prime]
    (hn : n + 1 < p) (hab : a ≤ b) :
    (n : ZMod p) * ∑ m ∈ Finset.Ico a b, (m : ZMod p) ^ (n - 1) =
      (reducedBernoulli p n hn).eval (b : ZMod p) -
        (reducedBernoulli p n hn).eval (a : ZMod p) := by
  rw [Finset.mul_sum]
  simp_rw [← reducedBernoulli_step p n _ hn]
  exact Finset.sum_Ico_sub (fun a => (reducedBernoulli p n hn).eval (a : ZMod p)) hab

private lemma reducedBernoulli_reflect (p n : ℕ) [Fact p.Prime]
    (hn : n + 1 < p) (he : Even n) (x : ZMod p) :
    (reducedBernoulli p n hn).eval (1 - x) = (reducedBernoulli p n hn).eval x := by
  have h : (integralBernoulli p n hn).comp (1 - X) = integralBernoulli p n hn := by
    apply Polynomial.map_injective (Rat.padicValuation p).integer.subtype Subtype.val_injective
    simpa only [Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, integralBernoulli_map, he.neg_one_pow, one_mul] using
      Polynomial.bernoulli_comp_one_sub_X n
  have h' := congrArg (fun q => (q.map (integralReduction p)).eval x) h
  simpa only [reducedBernoulli, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_X, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X] using h'

private lemma reducedBernoulli_fraction_values (p n : ℕ) [Fact p.Prime]
    (hp : 12 < p) (hn : n + 1 < p) (he : Even n) :
    let B := reducedBernoulli p n hn
    let A : ZMod p := 2 * ((2 : ZMod p)⁻¹) ^ n
    let C : ZMod p := 3 * ((3 : ZMod p)⁻¹) ^ n
    2 * B.eval (4 : ZMod p)⁻¹ = (A ^ 2 - A) * B.eval 0 ∧
      2 * B.eval (6 : ZMod p)⁻¹ = (A - 1) * (C - 1) * B.eval 0 ∧
      2 * B.eval (3 : ZMod p)⁻¹ = (C - 1) * B.eval 0 := by
  let d2 : (Rat.padicValuation p).integer :=
    ⟨(2 : ℚ)⁻¹, inv_nat_integral p 2 (by decide) (by omega)⟩
  let d3 : (Rat.padicValuation p).integer :=
    ⟨(3 : ℚ)⁻¹, inv_nat_integral p 3 (by decide) (by omega)⟩
  let d4 : (Rat.padicValuation p).integer :=
    ⟨(4 : ℚ)⁻¹, inv_nat_integral p 4 (by decide) (by omega)⟩
  let d6 : (Rat.padicValuation p).integer :=
    ⟨(6 : ℚ)⁻¹, inv_nat_integral p 6 (by decide) (by omega)⟩
  have h2 : integralReduction p d2 = (2 : ZMod p)⁻¹ :=
    integralReduction_inv p 2 (by decide) (by omega)
  have h3 : integralReduction p d3 = (3 : ZMod p)⁻¹ :=
    integralReduction_inv p 3 (by decide) (by omega)
  have h4 : integralReduction p d4 = (4 : ZMod p)⁻¹ :=
    integralReduction_inv p 4 (by decide) (by omega)
  have h6 : integralReduction p d6 = (6 : ZMod p)⁻¹ :=
    integralReduction_inv p 6 (by decide) (by omega)
  have h := bernoulli_fraction_values n he
  have hc2 : ((2 : (Rat.padicValuation p).integer) : ℚ) = 2 := by
    simpa only [Nat.cast_ofNat] using Subring.coe_natCast (Rat.padicValuation p).integer 2
  have hc3 : ((3 : (Rat.padicValuation p).integer) : ℚ) = 3 := by
    simpa only [Nat.cast_ofNat] using Subring.coe_natCast (Rat.padicValuation p).integer 3
  have hq : 2 * (integralBernoulli p n hn).eval d4 =
      ((2 * d2 ^ n) ^ 2 - 2 * d2 ^ n) * (integralBernoulli p n hn).eval 0 ∧
      2 * (integralBernoulli p n hn).eval d6 =
        (2 * d2 ^ n - 1) * (3 * d3 ^ n - 1) * (integralBernoulli p n hn).eval 0 ∧
      2 * (integralBernoulli p n hn).eval d3 =
        (3 * d3 ^ n - 1) * (integralBernoulli p n hn).eval 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> apply Subtype.ext <;>
      norm_num only [Subring.coe_mul, AddSubgroupClass.coe_sub, Subring.coe_pow,
        Subring.coe_natCast, Subring.coe_one, integralBernoulli_eval, Subring.coe_zero,
        Polynomial.bernoulli_eval_zero, d2, d3, d4, d6, hc2, hc3]
    · simpa only [div_eq_mul_inv, inv_pow, one_mul] using h.1
    · simpa only [div_eq_mul_inv, inv_pow, one_mul] using h.2.1
    · simpa only [div_eq_mul_inv, inv_pow, one_mul] using h.2.2
  have reduce {x y : (Rat.padicValuation p).integer} (hxy : x = y) :=
    congrArg (integralReduction p) hxy
  refine ⟨?_, ?_, ?_⟩
  · simpa only [reducedBernoulli, map_mul, map_sub, map_pow, map_ofNat,
      ← Polynomial.eval_map_apply, h2, h4, map_zero] using reduce hq.1
  · simpa only [reducedBernoulli, map_mul, map_sub, map_pow, map_ofNat, map_one,
      ← Polynomial.eval_map_apply, h2, h3, h6, map_zero] using reduce hq.2.1
  · simpa only [reducedBernoulli, map_mul, map_sub, map_pow, map_ofNat, map_one,
      ← Polynomial.eval_map_apply, h3, map_zero] using reduce hq.2.2

private lemma depth_one_interval_sum (p j k : ℕ) (hj : j < 12)
    (hr : (j + 1) * p % 12 ≠ 0) :
    (∑ m ∈ (Finset.univ : Finset (Fin 1 → Fin p)).filter
        (fun m : Fin 1 → Fin p => StrictMono m ∧ ∀ i, j * p < 12 * (m i : ℕ) ∧
          12 * (m i : ℕ) < (j + 1) * p),
      ∏ i, (((m i : ℕ) : ZMod p)⁻¹) ^ (![k] : Fin 1 → ℕ) i) =
      ∑ m ∈ Finset.Ico (j * p / 12 + 1) ((j + 1) * p / 12 + 1),
        ((m : ZMod p)⁻¹) ^ k := by
  classical
  have hl := Nat.mod_add_div (j * p) 12
  have hu := Nat.mod_add_div ((j + 1) * p) 12
  have hrl := Nat.mod_lt (j * p) (by decide : 0 < 12)
  have hru := Nat.mod_lt ((j + 1) * p) (by decide : 0 < 12)
  have hbound : (j + 1) * p ≤ 12 * p := Nat.mul_le_mul_right p (by omega)
  refine Finset.sum_bij (fun m _ => (m 0 : ℕ)) ?_ ?_ ?_ ?_
  · intro m hm
    have h := (Finset.mem_filter.mp hm).2.2 0
    simp only [Finset.mem_Ico]
    omega
  · intro m hm m' hm' he
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    rw [hi]
    exact Fin.ext he
  · intro m hm
    obtain ⟨hma, hmb⟩ := Finset.mem_Ico.mp hm
    have hmp : m < p := by omega
    refine ⟨fun _ => ⟨m, hmp⟩, ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subsingleton.strictMono _, ?_⟩
    intro i
    change j * p < 12 * m ∧ 12 * m < (j + 1) * p
    omega
  · intro m hm
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero]

private lemma reducedBernoulli_endpoint (p n d : ℕ) [hp : Fact p.Prime]
    (hn : n + 1 < p) (he : Even n) (hd : d = 3 ∨ d = 4 ∨ d = 6) (hdp : d < p) :
    (reducedBernoulli p n hn).eval ((p / d + 1 : ℕ) : ZMod p) =
      (reducedBernoulli p n hn).eval (d : ZMod p)⁻¹ := by
  have hd0 : 0 < d := by rcases hd with rfl | rfl | rfl <;> decide
  have hc : p.Coprime d := hp.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hd0 hdp)
  have hcm : (p % d).Coprime d := by
    exact (ZMod.coprime_mod_iff_coprime p d).mpr hc
  have hmod : p % d = 1 ∨ p % d = d - 1 := by
    have hr := Nat.mod_lt p hd0
    generalize hr' : p % d = r at hcm hr ⊢
    rcases hd with rfl | rfl | rfl <;> interval_cases r <;> norm_num at hcm <;> omega
  have hdz : (d : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt hd0 hdp)
  have hdiv := congrArg (fun a : ℕ => (a : ZMod p)) (Nat.mod_add_div p d)
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] at hdiv
  rcases hmod with hmod | hmod
  · rw [hmod, Nat.cast_one] at hdiv
    have hx : ((p / d + 1 : ℕ) : ZMod p) = 1 - (d : ZMod p)⁻¹ := by
      apply mul_left_cancel₀ hdz
      simp only [Nat.cast_add, Nat.cast_one, mul_sub, mul_one, mul_inv_cancel₀ hdz]
      linear_combination hdiv
    rw [hx, reducedBernoulli_reflect p n hn he]
  · rw [hmod, Nat.cast_sub hd0, Nat.cast_one] at hdiv
    have hx : ((p / d + 1 : ℕ) : ZMod p) = (d : ZMod p)⁻¹ := by
      apply mul_left_cancel₀ hdz
      simp only [Nat.cast_add, Nat.cast_one, mul_inv_cancel₀ hdz]
      linear_combination hdiv
    rw [hx]

private lemma inverse_power (p k : ℕ) [Fact p.Prime] (hkp : k < p)
    (x : ZMod p) (hx : x ≠ 0) : (x⁻¹) ^ k = x ^ (p - k - 1) := by
  apply mul_right_cancel₀ (pow_ne_zero k hx)
  rw [← mul_pow, inv_mul_cancel₀ hx, one_pow, ← pow_add,
    show p - k - 1 + k = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hx]

private lemma fermat_complement (p k : ℕ) [Fact p.Prime] (hkp : k < p)
    (x : ZMod p) (hx : x ≠ 0) : x * (x⁻¹) ^ (p - k) = x ^ k := by
  apply mul_right_cancel₀ (pow_ne_zero (p - k) hx)
  rw [inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hx), mul_one, ← pow_add,
    Nat.add_sub_of_le hkp.le, ZMod.pow_card]

private lemma reducedBernoulli_zero (p n : ℕ) [Fact p.Prime]
    (hn : n + 1 < p) (hn1 : n ≠ 1) :
    (reducedBernoulli p n hn).eval 0 =
      ((bernoulli' n).num : ZMod p) * ((bernoulli' n).den : ZMod p)⁻¹ := by
  have h := Polynomial.eval_map_apply (integralReduction p)
    (0 : (Rat.padicValuation p).integer) (p := integralBernoulli p n hn)
  simp only [map_zero] at h
  rw [reducedBernoulli, h]
  change (Rat.cast (((integralBernoulli p n hn).eval 0).val) : ZMod p) = _
  rw [integralBernoulli_eval, Subring.coe_zero, Polynomial.bernoulli_eval_zero,
    bernoulli_eq_bernoulli'_of_ne_one hn1, Rat.cast_def, div_eq_mul_inv]

/-- **Level-$12$ colored finite zeta values and Bernoulli numbers.** Let $k \ge 3$ be odd. For a
prime $p > k$ write $Z_p(k) = B_{p-k}/k \in \mathbb{Z}/p\mathbb{Z}$, where $B_n$ is the $n$-th
Bernoulli number, and for $\alpha \in \mathbb{Z}/12\mathbb{Z}$ let
$\zeta^{\alpha}_{p,12}(k) \in \mathbb{Z}/p\mathbb{Z}$ be the sum of $m^{-k}$ over $0 < m < p$ with
$m \equiv \alpha \pmod{12}$. Then for all but finitely many primes $p$, in $\mathbb{Z}/p\mathbb{Z}$,
$2\zeta^{-2p}_{p,12}(k) = (2^{-k} - 3^{-k} - 4^{-k} + 12^{-k}) Z_p(k)$ and
$2\zeta^{-3p}_{p,12}(k) = (3^{-k} - 4^{-k} - 6^{-k} + 12^{-k}) Z_p(k)$.

Source: Seki, *Regular Primes, Non-Wieferich Primes, and Finite Multiple Zeta Values of
Level N*, INTEGERS 24 (2024), Article A22, Proposition 3 (`integers-2024-A22-prop-3`). -/
public theorem two_mul_coloredFiniteMZV_twelve {k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) :
    ∀ᶠ p in atTop, p.Prime →
      let Z : ZMod p := ((bernoulli' (p - k)).num : ZMod p) *
        ((bernoulli' (p - k)).den : ZMod p)⁻¹ * (k : ZMod p)⁻¹
      2 * coloredFiniteMZV p 12 ![k] ![-(2 : ZMod 12) * p] =
          (((2 : ZMod p) ^ k)⁻¹ - ((3 : ZMod p) ^ k)⁻¹ - ((4 : ZMod p) ^ k)⁻¹ +
            ((12 : ZMod p) ^ k)⁻¹) * Z ∧
        2 * coloredFiniteMZV p 12 ![k] ![-(3 : ZMod 12) * p] =
          (((3 : ZMod p) ^ k)⁻¹ - ((4 : ZMod p) ^ k)⁻¹ - ((6 : ZMod p) ^ k)⁻¹ +
            ((12 : ZMod p) ^ k)⁻¹) * Z
    := by
  classical
  filter_upwards [eventually_gt_atTop (max (k + 2) 12),
    sum_Ioo_eq_pow_mul_coloredFiniteMZV (N := 12) (j := 2) (by decide) (by decide) ![k],
    sum_Ioo_eq_pow_mul_coloredFiniteMZV (N := 12) (j := 3) (by decide) (by decide) ![k]]
    with p hbound htwo hthree hp
  let : Fact p.Prime := ⟨hp⟩
  have hp12 : 12 < p := lt_of_le_of_lt (le_max_right _ _) hbound
  have hkp2 : k + 2 < p := lt_of_le_of_lt (le_max_left _ _) hbound
  have hkp : k < p := by omega
  have hn : p - k + 1 < p := by omega
  have he : Even (p - k) := Nat.Odd.sub_odd (hp.odd_of_ne_two (by omega)) hk
  have hunit (d : ℕ) (hd : 0 < d) (hdp : d < p) : (d : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt hd hdp)
  have h2z : (2 : ZMod p) ≠ 0 := hunit 2 (by decide) (by omega)
  have h3z : (3 : ZMod p) ≠ 0 := hunit 3 (by decide) (by omega)
  have hkz : (k : ZMod p) ≠ 0 := hunit k (by omega) hkp
  have hc : (12 : ℕ).Coprime p := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 12) hp12)).symm
  have hr3 : 3 * p % 12 ≠ 0 := by
    intro h
    have := hc.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h)
    omega
  have hr4 : 4 * p % 12 ≠ 0 := by
    intro h
    have := hc.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h)
    omega
  have hd2 : 2 * p / 12 = p / 6 := Nat.mul_div_mul_left p 6 (by decide)
  have hd3 : 3 * p / 12 = p / 4 := Nat.mul_div_mul_left p 4 (by decide)
  have hd4 : 4 * p / 12 = p / 3 := Nat.mul_div_mul_left p 3 (by decide)
  have hcolor (a : ZMod 12) : (fun _ : Fin 1 => a) = ![a] := by
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    simp only [hi, Matrix.cons_val_zero]
  have ht := htwo hp
  have hu := hthree hp
  rw [depth_one_interval_sum p 2 k (by decide) hr3] at ht
  rw [depth_one_interval_sum p 3 k (by decide) hr4] at hu
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, hcolor, hd2, hd3, hd4] at ht hu
  have hpower :
      ∑ m ∈ Finset.Ico (p / 4 + 1) (p / 3 + 1), ((m : ZMod p)⁻¹) ^ k =
        ∑ m ∈ Finset.Ico (p / 4 + 1) (p / 3 + 1), (m : ZMod p) ^ (p - k - 1) := by
    apply Finset.sum_congr rfl
    intro m hm
    have hm0 : 0 < m := by have := (Finset.mem_Ico.mp hm).1; omega
    have hmp : m < p := by
      have := (Finset.mem_Ico.mp hm).2
      have := Nat.mod_add_div p 3
      omega
    exact inverse_power p k hkp (m : ZMod p) (hunit m hm0 hmp)
  have htp :
      ∑ m ∈ Finset.Ico (p / 6 + 1) (p / 4 + 1), ((m : ZMod p)⁻¹) ^ k =
        ∑ m ∈ Finset.Ico (p / 6 + 1) (p / 4 + 1), (m : ZMod p) ^ (p - k - 1) := by
    apply Finset.sum_congr rfl
    intro m hm
    have hm0 : 0 < m := by have := (Finset.mem_Ico.mp hm).1; omega
    have hmp : m < p := by
      have := (Finset.mem_Ico.mp hm).2
      have := Nat.mod_add_div p 4
      omega
    exact inverse_power p k hkp (m : ZMod p) (hunit m hm0 hmp)
  rw [htp] at ht
  rw [hpower] at hu
  have hab64 : p / 6 + 1 ≤ p / 4 + 1 := by
    have := Nat.div_le_div_left (a := p) (by decide : 4 ≤ 6)
    omega
  have hab43 : p / 4 + 1 ≤ p / 3 + 1 := by
    have := Nat.div_le_div_left (a := p) (by decide : 3 ≤ 4)
    omega
  have hs2 := reducedBernoulli_sum p (p - k) (p / 6 + 1) (p / 4 + 1) hn hab64
  have hs3 := reducedBernoulli_sum p (p - k) (p / 4 + 1) (p / 3 + 1) hn hab43
  rw [ht, reducedBernoulli_endpoint p (p - k) 4 hn he (by simp) (by omega),
    reducedBernoulli_endpoint p (p - k) 6 hn he (by simp) (by omega)] at hs2
  rw [hu, reducedBernoulli_endpoint p (p - k) 3 hn he (by simp) (by omega),
    reducedBernoulli_endpoint p (p - k) 4 hn he (by simp) (by omega)] at hs3
  have hnz : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
    rw [Nat.cast_sub hkp.le, ZMod.natCast_self, zero_sub]
  rw [hnz] at hs2 hs3
  simp only [Nat.cast_ofNat] at hs2 hs3
  have hf := reducedBernoulli_fraction_values p (p - k) hp12 hn he
  dsimp only at hf
  rw [fermat_complement p k hkp _ h2z, fermat_complement p k hkp _ h3z] at hf
  have hB := reducedBernoulli_zero p (p - k) hn (by omega)
  dsimp only
  rw [← hB]
  have h4 : (4 : ZMod p) = 2 * 2 := by norm_num
  have h6 : (6 : ZMod p) = 2 * 3 := by norm_num
  have h12 : (12 : ZMod p) = (2 * 2) * 3 := by norm_num
  rw [h12, mul_pow, mul_pow] at hs2 hs3
  rw [h4, h6, h12, mul_pow, mul_pow, mul_pow, mul_pow]
  have h2pow : (2 : ZMod p) ^ k ≠ 0 := pow_ne_zero _ h2z
  have h3pow : (3 : ZMod p) ^ k ≠ 0 := pow_ne_zero _ h3z
  generalize ha : (2 : ZMod p) ^ k = a at *
  generalize hb : (3 : ZMod p) ^ k = b at *
  obtain ⟨hf4, hf6, hf3⟩ := hf
  constructor
  · field_simp
    linear_combination -2 * hs2 + hf6 - hf4
  · field_simp
    linear_combination -2 * hs3 + hf4 - hf3


end

end MetaMathlibExt
