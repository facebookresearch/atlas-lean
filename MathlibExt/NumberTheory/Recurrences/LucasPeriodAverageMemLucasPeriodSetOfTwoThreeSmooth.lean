/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol


/-!
# Smooth moduli in Lucas period sets

This module proves period membership and integral averages for the four families of
moduli formed from powers of two and three in Theorem 2.12.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.12.
-/

namespace MetaMathlibExt

private def residues (m : ℕ) (p q : ZMod m) : ℕ → ZMod m × ZMod m × ZMod m × ZMod m
  | 0 => (0, 1, 0, 0)
  | n + 1 =>
    let s := residues m p q n
    (s.2.1, p * s.2.1 - q * s.1, s.2.2.1 + s.2.1,
      s.2.2.2 + (p * s.2.1 - q * s.1))

private theorem residues_correct (params : LucasSequenceParams) (m n : ℕ) :
    residues m params.p params.q n =
      ((lucasU params n : ZMod m), (lucasU params (n + 1) : ZMod m),
        ((∑ i ∈ Finset.Icc 1 n, lucasU params i : ℤ) : ZMod m),
        ((∑ i ∈ Finset.Icc 1 n, lucasU params (i + 1) : ℤ) : ZMod m)) := by
  induction n with
  | zero => simp [residues, lucasU]
  | succ n ih =>
    simp only [residues, ih, lucasU_add_two, Nat.add_assoc,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
    push_cast
    rfl

private theorem good_of_residues (params : LucasSequenceParams) (m : ℕ) (hm : 0 < m)
    (hq : IsCoprime (m : ℤ) params.q)
    (h : residues m params.p params.q m = (0, 1, 0, 0)) :
    m ∈ lucasPeriodSet params ∧ lucasAllAveragesIntegral params m := by
  rw [residues_correct] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h
  refine ⟨⟨hm, hq, (lucasUPeriod_dvd_iff params m m).mpr ⟨?_, ?_⟩⟩,
    (lucasAllAveragesIntegral_iff_dvd_lucas_sums params m).mpr ⟨?_, ?_⟩⟩
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp h₀
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
    simp only [Int.cast_sub, Int.cast_one, h₁, sub_self]
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp h₂
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp h₃

private theorem residues_six : ∀ p q : ZMod 6,
    (p = 1 ∧ q = 1 ∨ p = 3 ∧ q = -1) → residues 6 p q 6 = (0, 1, 0, 0) := by
  decide +kernel

private theorem residues_twelve : ∀ p q : ZMod 12,
    (ZMod.cast p : ZMod 6) = 3 → (ZMod.cast q : ZMod 6) = 1 →
      residues 12 p q 12 = (0, 1, 0, 0) := by
  decide +kernel

private theorem residues_twenty_four : ∀ p q : ZMod 24,
    ((ZMod.cast p : ZMod 6) = 1 ∨ (ZMod.cast p : ZMod 6) = -1) →
      (ZMod.cast q : ZMod 6) = -1 →
      residues 24 p q 24 = (0, 1, 0, 0) := by
  decide +kernel

private theorem shift_congruence (params : LucasSequenceParams) (m : ℕ)
    (hm : m ∈ lucasPeriodSet params) (w : ℕ → ℤ)
    (hw : ∀ j, w (j + 2) = params.p * w (j + 1) - params.q * w j) :
    ∀ j, w (j + m) ≡ w j [ZMOD m] := by
  have h := (lucasUPeriod_isPeriod_of_secondOrder params m hm.1 hm.2.1 w hw).2.2.1
  have hp : Function.Periodic (fun j => (w j : ZMod m)) (lucasUPeriod params m) := by
    intro j
    exact (ZMod.intCast_eq_intCast_iff _ _ m).mpr (h j)
  obtain ⟨t, ht⟩ := hm.2.2
  intro j
  apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
  have hh := hp.nat_mul t j
  simp only [Nat.cast_id] at hh
  rw [Nat.mul_comm, ← ht] at hh
  exact hh

private theorem lift_good (params : LucasSequenceParams) (m k : ℕ)
    (hm : m ∈ lucasPeriodSet params) (ha : lucasAllAveragesIntegral params m)
    (hk : 0 < k) (hkm : k ∣ m) :
    m * k ∈ lucasPeriodSet params ∧ lucasAllAveragesIntegral params (m * k) := by
  have hm0 : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm.1.ne'
  have hdiv : (m * k : ℤ) ∣ (m : ℤ) * m :=
    mul_dvd_mul_left (m : ℤ) (Int.natCast_dvd_natCast.mpr hkm)
  have hreturn (w : ℕ → ℤ)
      (hw : ∀ j, w (j + 2) = params.p * w (j + 1) - params.q * w j) :
      (∀ j, w (j + m * k) ≡ w j [ZMOD m * k]) ∧
      (m * k : ℤ) ∣ ∑ i ∈ Finset.Icc 1 (m * k), w i := by
    have hd (j : ℕ) : (m : ℤ) ∣ w (j + m) - w j :=
      dvd_sub_comm.mp (Int.modEq_iff_dvd.mp (shift_congruence params m hm w hw j))
    choose v hv using hd
    have heq (j : ℕ) : w (j + m) = w j + (m : ℤ) * v j := by
      linear_combination hv j
    have hvrec (j : ℕ) : v (j + 2) = params.p * v (j + 1) - params.q * v j := by
      apply mul_left_cancel₀ hm0
      have h₀ := heq j
      have h₁ := heq (j + 1)
      have h₂ := heq (j + 2)
      have hw' := hw (j + m)
      rw [Nat.add_right_comm j 2 m] at h₂
      rw [Nat.add_right_comm j 1 m] at h₁
      linear_combination hw' - hw j - h₂ + params.p * h₁ - params.q * h₀
    have hvper (t j : ℕ) : v (j + m * t) ≡ v j [ZMOD m] := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc]
        exact (shift_congruence params m hm v hvrec _).trans ih
    have hval (t j : ℕ) :
        w (j + m * t) ≡ w j + (m : ℤ) * t * v j [ZMOD m * k] := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, heq]
        have hscale := ((hvper t j).mul_left' (c := (m : ℤ))).of_dvd hdiv
        have h := ih.add hscale
        simpa only [Nat.cast_succ] using h.trans (by
          apply Int.modEq_iff_dvd.mpr
          refine ⟨0, ?_⟩
          ring)
    have hblock (t : ℕ) :
        (∑ i ∈ Finset.range m, w (m * t + (i + 1))) ≡
          ∑ i ∈ Finset.range m, w (i + 1) [ZMOD m * k] := by
      have hs := Int.ModEq.sum (s := Finset.range m) (fun i _ => hval t (i + 1))
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
      have hvsum : (m : ℤ) ∣ ∑ i ∈ Finset.range m, v (i + 1) := by
        simpa only [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
          Nat.add_sub_cancel, Nat.add_comm 1] using ha v hvrec
      have hc : (m * k : ℤ) ∣ (m : ℤ) * t * ∑ i ∈ Finset.range m, v (i + 1) := by
        exact hdiv.trans (by
          obtain ⟨a, ha⟩ := hvsum
          refine ⟨(t : ℤ) * a, ?_⟩
          rw [ha]
          ring)
      have hz := Int.modEq_zero_iff_dvd.mpr hc
      simpa [Finset.sum_add_distrib, ← Finset.mul_sum, Nat.add_comm] using hs.trans
        ((Int.ModEq.refl (∑ i ∈ Finset.range m, w (i + 1))).add hz)
    have hsum (t : ℕ) :
        (∑ i ∈ Finset.range (m * t), w (i + 1)) ≡
          (t : ℤ) * ∑ i ∈ Finset.range m, w (i + 1) [ZMOD m * k] := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, Nat.cast_succ, add_mul, one_mul]
        exact ih.add (hblock t)
    constructor
    · intro j
      have hz : w j + (m : ℤ) * k * v j ≡ w j [ZMOD m * k] := by
        apply Int.modEq_iff_dvd.mpr
        refine ⟨-v j, ?_⟩
        ring
      exact (hval k j).trans hz
    · have hs : (m : ℤ) ∣ ∑ i ∈ Finset.range m, w (i + 1) := by
        simpa only [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
          Nat.add_sub_cancel, Nat.add_comm 1] using ha w hw
      have hd : (m * k : ℤ) ∣ (k : ℤ) * ∑ i ∈ Finset.range m, w (i + 1) := by
        simpa only [mul_comm (k : ℤ) (m : ℤ)] using mul_dvd_mul_left (k : ℤ) hs
      have hh := (hsum k).trans (Int.modEq_zero_iff_dvd.mpr hd)
      have hz := Int.modEq_zero_iff_dvd.mp hh
      simpa only [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
        Nat.add_sub_cancel, Nat.add_comm 1, Nat.cast_mul] using hz
  have hu := hreturn (lucasU params) (lucasU_add_two params)
  refine ⟨⟨Nat.mul_pos hm.1 hk, ?_, ?_⟩, fun w hw => ?_⟩
  · rw [Nat.cast_mul]
    exact hm.2.1.mul_left (hm.2.1.of_isCoprime_of_dvd_left
      (Int.natCast_dvd_natCast.mpr hkm))
  · apply (lucasUPeriod_dvd_iff params (m * k) (m * k)).mpr
    constructor
    · simpa only [Nat.zero_add, lucasU, Nat.cast_mul] using
        Int.modEq_zero_iff_dvd.mp (hu.1 0)
    · simpa only [Nat.add_comm 1, lucasU, Nat.cast_mul, sub_zero] using
        dvd_sub_comm.mp (Int.modEq_iff_dvd.mp (hu.1 1))
  · simpa only [Nat.cast_mul] using (hreturn w hw).2

private theorem coprime_twenty_four (q : ℤ)
    (hq : q ≡ 1 [ZMOD 6] ∨ q ≡ -1 [ZMOD 6]) : IsCoprime (24 : ℤ) q := by
  have h6 : IsCoprime (6 : ℤ) q := by
    rcases hq with hq | hq
    · simpa only [sub_add_cancel] using
        IsCoprime.add_one_right_of_dvd (Int.modEq_iff_dvd.mp hq.symm)
    · have hd : (6 : ℤ) ∣ q + 1 := by
        simpa only [sub_neg_eq_add] using Int.modEq_iff_dvd.mp hq.symm
      simpa only [add_sub_cancel_right] using IsCoprime.sub_one_right_of_dvd hd
  have h2 : IsCoprime (2 : ℤ) q :=
    h6.of_isCoprime_of_dvd_left (by decide)
  convert h6.mul_left (h2.mul_left h2) using 1
  rfl

private theorem good_mul_pow (params : LucasSequenceParams) (m k : ℕ)
    (hm : m ∈ lucasPeriodSet params) (ha : lucasAllAveragesIntegral params m)
    (hk : 0 < k) (hkm : k ∣ m) (t : ℕ) :
    m * k ^ t ∈ lucasPeriodSet params ∧ lucasAllAveragesIntegral params (m * k ^ t) := by
  induction t with
  | zero => simpa only [pow_zero, mul_one] using And.intro hm ha
  | succ t ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    exact lift_good params (m * k ^ t) k ih.1 ih.2 hk (dvd_mul_of_dvd_left hkm _)

private theorem family_of_base (params : LucasSequenceParams) (s : ℕ) (hs : 1 ≤ s)
    (hb : 2 ^ s * 3 ∈ lucasPeriodSet params ∧ lucasAllAveragesIntegral params (2 ^ s * 3)) :
    ∀ n, (n = 1 ∨ ∃ i j : ℕ, n = 2 ^ (i + s) * 3 ^ (j + 1)) →
      n ∈ lucasPeriodSet params ∧ lucasAllAveragesIntegral params n := by
  rintro n (rfl | ⟨i, j, rfl⟩)
  · refine ⟨⟨by decide, ?_, ?_⟩, fun w _ => ?_⟩
    · exact isCoprime_one_left
    · exact (lucasUPeriod_dvd_iff params 1 1).mpr ⟨one_dvd _, one_dvd _⟩
    · exact one_dvd _
  · have h2 : 2 ∣ 2 ^ s * 3 :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : s ≠ 0)) 3
    have h3 : 3 ∣ 2 ^ s * 3 * 2 ^ i := dvd_mul_of_dvd_left (dvd_mul_left 3 _) _
    have hi := good_mul_pow params (2 ^ s * 3) 2 hb.1 hb.2 (by decide) h2 i
    have hij := good_mul_pow params (2 ^ s * 3 * 2 ^ i) 3 hi.1 hi.2 (by decide) h3 j
    have heq : 2 ^ s * 3 * 2 ^ i * 3 ^ j = 2 ^ (i + s) * 3 ^ (j + 1) := by
      rw [pow_add, pow_add, pow_one]
      ring
    simpa only [heq] using hij

@[expose] public section

/-- **Members of $S(U)$ of the form $2^i 3^j$.** Let $P, Q$ be integers with $Q \ne 0$ such that
the Lucas pair $(P, Q)$ is nondegenerate, let $U = U(P, Q)$ be its Lucas sequence, write $a = P$
and $b = -Q$, and suppose $a + b - 1 \ne 0$. Call a positive integer $n$ good if $n$ lies in the
Lucas period set $S(U)$ (the positive integers $n$ coprime to $Q$ whose period $\pi_U(n)$ modulo
$n$ divides $n$) and $n$ divides $w_1 + \dots + w_n$ for every integer sequence $w$ with
$w_{k+2} = a w_{k+1} + b w_k$ for all $k \ge 0$. Then, for all integers $i, j \ge 0$: (i) if
$a \equiv \pm 1$ and $b \equiv 1 \pmod 6$, then $1$ and $2^{i+3} 3^{j+1}$ are good; (ii) if
$a \equiv 1$ and $b \equiv -1 \pmod 6$, then $1$ and $2^{i+1} 3^{j+1}$ are good; (iii) if
$a \equiv 3$ and $b \equiv -1 \pmod 6$, then $1$ and $2^{i+2} 3^{j+1}$ are good; (iv) if $e \ge 1$,
$a \equiv 3 \pmod 6$, $3^e$ divides $a$ but $3^{e+1}$ does not, and
$b \equiv 1 \pmod{2 \cdot 3^{e+1}}$, then $1$ and $2^{i+1} 3^{j+1}$ are good.

The paper's condition $\operatorname{rad}(n) \mid 6$ is implied by these forms of $n$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.12
(`integers-2024-A36-thm-2-12`). -/
public theorem mem_lucasPeriodSet_of_two_three_smooth (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (hab : params.p - params.q - 1 ≠ 0) :
    ((params.p ≡ 1 [ZMOD 6] ∨ params.p ≡ -1 [ZMOD 6]) → -params.q ≡ 1 [ZMOD 6] →
      ∀ n, (n = 1 ∨ ∃ i j : ℕ, n = 2 ^ (i + 3) * 3 ^ (j + 1)) →
        n ∈ lucasPeriodSet params ∧ lucasAllAveragesIntegral params n) ∧
    (params.p ≡ 1 [ZMOD 6] → -params.q ≡ -1 [ZMOD 6] →
      ∀ n, (n = 1 ∨ ∃ i j : ℕ, n = 2 ^ (i + 1) * 3 ^ (j + 1)) →
        n ∈ lucasPeriodSet params ∧ lucasAllAveragesIntegral params n) ∧
    (params.p ≡ 3 [ZMOD 6] → -params.q ≡ -1 [ZMOD 6] →
      ∀ n, (n = 1 ∨ ∃ i j : ℕ, n = 2 ^ (i + 2) * 3 ^ (j + 1)) →
        n ∈ lucasPeriodSet params ∧ lucasAllAveragesIntegral params n) ∧
    (∀ e : ℕ, 1 ≤ e → params.p ≡ 3 [ZMOD 6] → (3 : ℤ) ^ e ∣ params.p →
      ¬ (3 : ℤ) ^ (e + 1) ∣ params.p → -params.q ≡ 1 [ZMOD 2 * 3 ^ (e + 1)] →
      ∀ n, (n = 1 ∨ ∃ i j : ℕ, n = 2 ^ (i + 1) * 3 ^ (j + 1)) →
        n ∈ lucasPeriodSet params ∧ lucasAllAveragesIntegral params n)
    := by
  have _ := hnd
  have _ := hab
  have hcast (a b : ℤ) (h : a ≡ b [ZMOD 6]) : (a : ZMod 6) = b :=
    (ZMod.intCast_eq_intCast_iff _ _ 6).mpr h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp hq
    have hq' : params.q ≡ -1 [ZMOD 6] := by simpa only [neg_neg] using hq.neg
    apply family_of_base params 3 (by decide)
    apply good_of_residues params 24 (by decide) (coprime_twenty_four params.q (Or.inr hq'))
    apply residues_twenty_four
    · simpa only [ZMod.cast_intCast (by decide : 6 ∣ 24), Int.cast_one, Int.cast_neg] using
        hp.imp (hcast _ _) (hcast _ _)
    · simpa only [ZMod.cast_intCast (by decide : 6 ∣ 24), Int.cast_neg, Int.cast_one] using
        hcast _ _ hq'
  · intro hp hq
    have hq' : params.q ≡ 1 [ZMOD 6] := by simpa only [neg_neg] using hq.neg
    apply family_of_base params 1 (by decide)
    apply good_of_residues params 6 (by decide)
      ((coprime_twenty_four params.q (Or.inl hq')).of_isCoprime_of_dvd_left (by decide))
    exact residues_six _ _ (Or.inl ⟨hcast _ _ hp, hcast _ _ hq'⟩)
  · intro hp hq
    have hq' : params.q ≡ 1 [ZMOD 6] := by simpa only [neg_neg] using hq.neg
    apply family_of_base params 2 (by decide)
    apply good_of_residues params 12 (by decide)
      ((coprime_twenty_four params.q (Or.inl hq')).of_isCoprime_of_dvd_left (by decide))
    apply residues_twelve
    · simpa only [ZMod.cast_intCast (by decide : 6 ∣ 12), Int.cast_ofNat] using hcast _ _ hp
    · simpa only [ZMod.cast_intCast (by decide : 6 ∣ 12), Int.cast_one] using hcast _ _ hq'
  · intro e he hp _ _ hq
    have h6 : (6 : ℤ) ∣ 2 * 3 ^ (e + 1) := by
      have h3 : (3 : ℤ) ∣ 3 ^ (e + 1) := dvd_pow_self 3 (by omega)
      simpa only [show (6 : ℤ) = 2 * 3 by rfl] using mul_dvd_mul_left 2 h3
    have hq' : params.q ≡ -1 [ZMOD 6] := by
      simpa only [neg_neg] using (hq.of_dvd h6).neg
    apply family_of_base params 1 (by decide)
    apply good_of_residues params 6 (by decide)
      ((coprime_twenty_four params.q (Or.inr hq')).of_isCoprime_of_dvd_left (by decide))
    exact residues_six _ _ (Or.inr ⟨hcast _ _ hp, hcast _ _ hq'⟩)

end

end MetaMathlibExt
