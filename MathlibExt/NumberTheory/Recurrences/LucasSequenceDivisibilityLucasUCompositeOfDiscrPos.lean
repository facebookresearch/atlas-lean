/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.LucasDoublingDivisibility
import MathlibExt.NumberTheory.Recurrences.LucasParityDivisibility
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition
import MathlibExt.NumberTheory.Recurrences.LucasSequenceNegation

/-! # Composite terms of Lucas sequences with positive discriminant

This module proves that terms of Lucas sequences with positive discriminant are composite:
for coprime integer parameters with `P ≠ 0`, `Q ≠ 0` and `P ^ 2 - 4 * Q > 0`, and an odd
`m ≥ 5`, `U_m` is composite whenever `m` is not prime, and `U_{2m} / P` is always composite,
where an integer is composite when its absolute value exceeds one and is not prime. The proof
rests on private positivity and growth lemmas for the Lucas sequences.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Corollary 4.2 (`integers-2025-A107-cor-4-2`).
-/

namespace MetaMathlibExt

/-- **Positivity of the Lucas sequence for positive first parameter.** For Lucas parameters
with `0 < P` and `P ^ 2 - 4 * Q > 0`, `0 < U_{j+1}` for every natural number `j`. -/
private theorem lucasU_pos_of_pos (M : LucasSequenceParams) (hp : 0 < M.p)
    (hd : 0 < M.p ^ 2 - 4 * M.q) : ∀ j : ℕ, 0 < lucasU M (j + 1) := by
  have h₁ : lucasU M 1 = 1 := rfl
  have h₂ : lucasU M 2 = M.p := by simp [lucasU]
  by_cases hq : M.q < 0
  · have step (j : ℕ) (ha : 0 < lucasU M (j + 1)) (hb : 0 < lucasU M (j + 2)) :
        lucasU M (j + 2) < lucasU M (j + 3) := by
      nlinarith only [lucasU_add_two M (j + 1), mul_neg_of_neg_of_pos hq ha,
        mul_nonneg (show 0 ≤ M.p - 1 by omega) hb.le]
    have pos (j : ℕ) : 0 < lucasU M (j + 1) ∧ 0 < lucasU M (j + 2) := by
      induction j with
      | zero => simp [h₁, h₂, hp]
      | succ j ih => exact ⟨ih.2, ih.2.trans (step j ih.1 ih.2)⟩
    exact fun j => (pos j).1
  · have bounds (j : ℕ) : 0 < lucasU M (j + 1) ∧ 0 < lucasU M (j + 2) ∧
        M.p * lucasU M (j + 1) ≤ 2 * lucasU M (j + 2) := by
      induction j with
      | zero => simp [h₁, h₂, hp]
      | succ j ih =>
        have h : M.p * lucasU M (j + 2) < 2 * lucasU M (j + 3) := by
          nlinarith only [lucasU_add_two M (j + 1),
            mul_le_mul_of_nonneg_left ih.2.2 hp.le, mul_pos hd ih.1]
        have hNext : 0 < lucasU M (j + 3) := by
          have hprod : 0 < M.p * lucasU M (j + 2) := mul_pos hp ih.2.1
          omega
        exact ⟨ih.2.1, hNext, h.le⟩
    exact fun j => (bounds j).1

/-- **Positivity and growth of the companion Lucas sequence for positive first parameter.**
For Lucas parameters with `0 < P` and `P ^ 2 - 4 * Q > 0`, `0 < V_j` for every natural
number `j` and `V_{j+1} < V_{j+2}` for every natural number `j`. -/
private theorem lucasV_pos_and_growth (M : LucasSequenceParams) (hp : 0 < M.p)
    (hd : 0 < M.p ^ 2 - 4 * M.q) :
    (∀ j : ℕ, 0 < lucasV M j) ∧ (∀ j : ℕ, lucasV M (j + 1) < lucasV M (j + 2)) := by
  have hV0 : lucasV M 0 = 2 := rfl
  have hV1 : lucasV M 1 = M.p := rfl
  have hVrec : ∀ n : ℕ,
      lucasV M (n + 2) = M.p * lucasV M (n + 1) - M.q * lucasV M n :=
    fun n => rfl
  have hV2 : lucasV M 2 = M.p * M.p - M.q * 2 := by
    simpa [hV0, hV1] using hVrec 0
  by_cases hq : M.q < 0
  · have step (j : ℕ) (ha : 0 < lucasV M j) (hb : 0 < lucasV M (j + 1)) :
        lucasV M (j + 1) < lucasV M (j + 2) := by
      nlinarith only [hVrec j, mul_neg_of_neg_of_pos hq ha,
        mul_nonneg (show 0 ≤ M.p - 1 by omega) hb.le]
    have pos (j : ℕ) : 0 < lucasV M j ∧ 0 < lucasV M (j + 1) := by
      induction j with
      | zero =>
        constructor
        · rw [hV0]; norm_num
        · change 0 < lucasV M 1; rw [hV1]; exact hp
      | succ j ih => exact ⟨ih.2, ih.2.trans (step j ih.1 ih.2)⟩
    exact ⟨fun j => (pos j).1, fun j => step j (pos j).1 (pos j).2⟩
  · have hq' : 0 < M.q := lt_of_le_of_ne (le_of_not_gt hq) M.q_ne_zero.symm
    have hp₃ : 3 ≤ M.p := by
      by_contra! h
      have hcases : M.p = 1 ∨ M.p = 2 := by omega
      rcases hcases with h | h <;> rw [h] at hd <;> norm_num at hd <;> omega
    have bounds (j : ℕ) : 0 < lucasV M (j + 1) ∧ 0 < lucasV M (j + 2) ∧
        M.p * lucasV M (j + 1) ≤ 2 * lucasV M (j + 2) := by
      induction j with
      | zero =>
        change 0 < lucasV M 1 ∧ 0 < lucasV M 2 ∧ M.p * lucasV M 1 ≤ 2 * lucasV M 2
        rw [hV1, hV2]
        refine ⟨hp, ?_, ?_⟩
        · nlinarith only [hd, hq']
        · nlinarith only [hd]
      | succ j ih =>
        have h : M.p * lucasV M (j + 2) < 2 * lucasV M (j + 3) := by
          nlinarith only [hVrec (j + 1), mul_le_mul_of_nonneg_left ih.2.2 hp.le,
            mul_pos hd ih.1]
        have hNext : 0 < lucasV M (j + 3) := by
          have hprod : 0 < M.p * lucasV M (j + 2) := mul_pos hp ih.2.1
          omega
        exact ⟨ih.2.1, hNext, h.le⟩
    have hpos : ∀ j : ℕ, 0 < lucasV M j := by
      intro j
      cases j with
      | zero => rw [hV0]; norm_num
      | succ j => exact (bounds j).1
    have hgrowth : ∀ j : ℕ, lucasV M (j + 1) < lucasV M (j + 2) := by
      intro j
      cases j with
      | zero =>
        change lucasV M 1 < lucasV M 2
        rw [hV1, hV2]
        nlinarith only [hd, hp, mul_nonneg hp.le (show 0 ≤ M.p - 3 by omega)]
      | succ j =>
        change lucasV M (j + 2) < lucasV M (j + 3)
        nlinarith only [(bounds (j + 1)).2.2, (bounds j).2.1,
          mul_nonneg (show 0 ≤ M.p - 3 by omega) (bounds j).2.1.le]
    exact ⟨hpos, hgrowth⟩

/-- **Composite terms of Lucas sequences with positive discriminant, for positive first
parameter.** Let `L` be Lucas parameters with `0 < L.p` and `0 < L.p ^ 2 - 4 * L.q`, and
let `m ≥ 5` be odd. If `m` is not prime then `1 < (lucasU L m).natAbs` and
`(lucasU L m).natAbs` is not prime; and `1 < (lucasU L (2 * m) / L.p).natAbs` and
`(lucasU L (2 * m) / L.p).natAbs` is not prime. -/
private theorem lucasU_composite_of_discr_pos_of_pos (L : LucasSequenceParams)
    (hP0 : 0 < L.p) (hD : 0 < L.p ^ 2 - 4 * L.q) (m : ℕ) (hm5 : 5 ≤ m) (hm : Odd m) :
    (¬ m.Prime → 1 < (lucasU L m).natAbs ∧ ¬ (lucasU L m).natAbs.Prime) ∧
      (1 < (lucasU L (2 * m) / L.p).natAbs ∧ ¬ (lucasU L (2 * m) / L.p).natAbs.Prime) := by
  have hP : L.p ≠ 0 := ne_of_gt hP0
  have hdivU : ∀ a b : ℕ, a ∣ b → lucasU L a ∣ lucasU L b :=
    (lucasU_two_mul_and_lucasU_dvd L).2.2
  have hUpos : ∀ j : ℕ, 0 < lucasU L (j + 1) := lucasU_pos_of_pos L hP0 hD
  have hUne : ∀ k : ℕ, k ≠ 0 → lucasU L k ≠ 0 := by
    intro k hk0
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk0
    exact ne_of_gt (hUpos t)
  have hUgt1 : ∀ k : ℕ, 3 ≤ k → 1 < (lucasU L k).natAbs := by
    intro k hk
    have hndvd := not_lucasU_dvd_lucasU_of_lt L hP hD k hk 1 one_pos (by omega)
    rw [lucasU_one L] at hndvd
    by_contra hle
    push Not at hle
    have h01 : (lucasU L k).natAbs = 0 ∨ (lucasU L k).natAbs = 1 := by omega
    rcases h01 with h0 | h1
    · exact (hUne k (by omega)) (Int.natAbs_eq_zero.mp h0)
    · apply hndvd
      apply Int.natAbs_dvd_natAbs.mp
      rw [h1, show (1 : ℤ).natAbs = 1 from rfl]
  constructor
  · intro hmp
    obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have hple : p ≤ m := Nat.le_of_dvd (by omega) hpdvd
    have hpne : p ≠ m := by
      rintro rfl
      exact hmp hpprime
    have hplt : p < m := lt_of_le_of_ne hple hpne
    have hpodd : Odd p := by
      by_contra hcon
      have hev : Even p := Nat.not_odd_iff_even.mp hcon
      obtain ⟨t, ht⟩ := hm
      have h2 : 2 ∣ m := dvd_trans (even_iff_two_dvd.mp hev) hpdvd
      omega
    have hp3 : 3 ≤ p := by
      have h2le := hpprime.two_le
      have hne2 : p ≠ 2 := by
        rintro rfl
        obtain ⟨t, ht⟩ := hpodd
        omega
      omega
    have hdvd : lucasU L p ∣ lucasU L m := hdivU p m hpdvd
    have hndvd := not_lucasU_dvd_lucasU_of_lt L hP hD m (by omega) p (by omega) hplt
    have hle : (lucasU L p).natAbs ≤ (lucasU L m).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr (hUne m (by omega)))
        (Int.natAbs_dvd_natAbs.mpr hdvd)
    have hlt : (lucasU L p).natAbs < (lucasU L m).natAbs := by
      by_contra hcon
      push Not at hcon
      have heq : (lucasU L p).natAbs = (lucasU L m).natAbs := le_antisymm hle hcon
      apply hndvd
      apply Int.natAbs_dvd_natAbs.mp
      rw [heq]
    have hp1 : 1 < (lucasU L p).natAbs := hUgt1 p hp3
    refine ⟨lt_of_lt_of_le hp1 hle, ?_⟩
    intro hprime
    have hdiv := Int.natAbs_dvd_natAbs.mpr hdvd
    rcases hprime.eq_one_or_self_of_dvd _ hdiv with h1 | hself
    · omega
    · omega
  · have h2m := lucasU_two_mul_eq_lucasU_mul_lucasV L m
    have hPdivV := (p_dvd_lucasU_two_mul_and_lucasV_of_odd L).2 m hm
    have hfactor : lucasU L (2 * m) / L.p = lucasU L m * (lucasV L m / L.p) := by
      rw [h2m]
      exact Int.mul_ediv_assoc _ hPdivV
    have hUm1 : 1 < (lucasU L m).natAbs := hUgt1 m (by omega)
    have hVpg := lucasV_pos_and_growth L hP0 hD
    have hVmono : StrictMono (fun j : ℕ => lucasV L (j + 1)) :=
      strictMono_nat_of_lt_succ hVpg.2
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show m ≠ 0 by omega)
    have hPv : L.p < lucasV L (t + 1) := hVmono (show 0 < t by omega)
    have hVnonneg : 0 ≤ lucasV L (t + 1) := (hVpg.1 _).le
    have hVgt : L.p.natAbs < (lucasV L (t + 1)).natAbs := by
      have hcast : ((L.p.natAbs : ℕ) : ℤ) < (((lucasV L (t + 1)).natAbs : ℕ) : ℤ) := by
        rw [Int.natAbs_of_nonneg hP0.le, Int.natAbs_of_nonneg hVnonneg]
        exact hPv
      exact_mod_cast hcast
    have hmul := Int.mul_ediv_cancel' hPdivV
    have hnat : (lucasV L (t + 1)).natAbs
        = L.p.natAbs * (lucasV L (t + 1) / L.p).natAbs := by
      have hcongr := congrArg Int.natAbs hmul
      rw [Int.natAbs_mul] at hcongr
      exact hcongr.symm
    have hPpos : 0 < L.p.natAbs := Int.natAbs_pos.mpr hP
    have hVP1 : 1 < (lucasV L (t + 1) / L.p).natAbs := by
      by_contra hcon
      push Not at hcon
      have h01 : (lucasV L (t + 1) / L.p).natAbs = 0 ∨
          (lucasV L (t + 1) / L.p).natAbs = 1 := by
        omega
      rcases h01 with h0 | h1
      · rw [h0, mul_zero] at hnat
        omega
      · rw [h1, mul_one] at hnat
        omega
    have hprod : (lucasU L (2 * (t + 1)) / L.p).natAbs =
        (lucasU L (t + 1)).natAbs * (lucasV L (t + 1) / L.p).natAbs := by
      rw [hfactor, Int.natAbs_mul]
    rw [hprod]
    refine ⟨?_, ?_⟩
    · calc (1 : ℕ) = 1 * 1 := (mul_one 1).symm
        _ < (lucasU L (t + 1)).natAbs * (lucasV L (t + 1) / L.p).natAbs :=
          Nat.mul_lt_mul'' hUm1 hVP1
    · rw [Nat.prime_mul_iff]
      rintro (⟨-, hb1⟩ | ⟨-, ha1⟩) <;> omega

/-- **Composite terms of Lucas sequences with positive discriminant.** Let $U = U(P, Q)$ be the
Lucas sequence with integer parameters $P \ne 0$ and $Q \ne 0$ such that $\gcd(P, Q) = 1$ and
$D = P^2 - 4Q > 0$, and let $m \ge 5$ be an odd integer. If $m$ is not prime, then $U_m$ is
composite; and $U_{2m}/P$ is always composite. Here an integer $N$ is composite when $|N| > 1$
and $|N|$ is not prime.

Since $D > 0$, the conditions $P \ne 0$ and $Q \ne 0$ say that $U$ is nondegenerate. The quotient
$U_{2m}/P$ is an integer because $P \mid U_{2m}$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Corollary 4.2 (`integers-2025-A107-cor-4-2`). -/
public theorem lucasU_composite_of_discr_pos
    (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1) (hP : L.p ≠ 0)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (m : ℕ) (hm5 : 5 ≤ m) (hm : Odd m) :
    (¬ m.Prime → 1 < (lucasU L m).natAbs ∧ ¬ (lucasU L m).natAbs.Prime) ∧
      (1 < (lucasU L (2 * m) / L.p).natAbs ∧ ¬ (lucasU L (2 * m) / L.p).natAbs.Prime) := by
  have _ : Int.gcd L.p L.q = 1 := hcop
  by_cases hP0 : 0 < L.p
  · exact lucasU_composite_of_discr_pos_of_pos L hP0 hD m hm5 hm
  · let M : LucasSequenceParams := ⟨-L.p, L.q, L.q_ne_zero⟩
    have hMp : 0 < M.p := by
      change 0 < -L.p
      omega
    have hMD : 0 < M.p ^ 2 - 4 * M.q := by
      change 0 < (-L.p) ^ 2 - 4 * L.q
      simpa only [neg_sq] using hD
    have hM := lucasU_composite_of_discr_pos_of_pos M hMp hMD m hm5 hm
    have habs (j : ℕ) : (lucasU M j).natAbs = (lucasU L j).natAbs := by
      change (lucasU ⟨-L.p, L.q, L.q_ne_zero⟩ j).natAbs = _
      rw [(lucasU_lucasV_neg_p L j).1]
      simp [Int.natAbs_mul]
    have hsign : (-1 : ℤ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    have hUM : lucasU M (2 * m) = -(lucasU L (2 * m)) := by
      change lucasU ⟨-L.p, L.q, L.q_ne_zero⟩ (2 * m) = _
      rw [(lucasU_lucasV_neg_p L (2 * m)).1, hsign, neg_one_mul]
    have hQeq : lucasU M (2 * m) / M.p = lucasU L (2 * m) / L.p := by
      obtain ⟨c, hc⟩ := (p_dvd_lucasU_two_mul_and_lucasV_of_odd L).1 m
      have hL : lucasU L (2 * m) / L.p = c := by
        rw [hc]
        exact Int.mul_ediv_cancel_left _ hP
      have hMp0 : M.p ≠ 0 := by
        change -L.p ≠ 0
        omega
      have hM' : lucasU M (2 * m) / M.p = c := by
        have hUMc : lucasU M (2 * m) = M.p * c := by
          rw [hUM, hc]
          change -(L.p * c) = -L.p * c
          ring
        rw [hUMc]
        exact Int.mul_ediv_cancel_left _ hMp0
      rw [hM', hL]
    refine ⟨fun hmp => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hM.1 hmp
      rw [habs] at h1 h2
      exact ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := hM.2
      rw [hQeq] at h1 h2
      exact ⟨h1, h2⟩

end MetaMathlibExt
