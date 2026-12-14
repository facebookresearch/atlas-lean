/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageThree

/-!
# Odd moduli in the average set when `P ≡ 2` and `Q ≡ 1`

For a nondegenerate Lucas pair with `P - Q - 1 ≠ 0` and an odd positive integer `n` such that
`P ≡ 2` and `Q ≡ 1` modulo every prime dividing `n`, every prime dividing `n` divides
`P ^ 2 - 4 * Q`, `n` is the least multiple of itself in both the period set and the average
set, and every recurrence with parameters `P, Q` has integral average at `n`.

The divisibility of `P ^ 2 - 4 * Q` follows from `P ^ 2 - 4 * Q ≡ 2 ^ 2 - 4 * 1 = 0`.
Modulo an odd prime `p` with `P ≡ 2` and `Q ≡ 1`, the Lucas sequence is `U_k ≡ k`, so `p` lies
in the average set. If `m` lies in the average set and `d ∣ m`, then `d * m` does too: for every
recurrence `w`, the differences `w (k + m) - w k` and the block sums
`w (k + 1) + ⋯ + w (k + m)` are again recurrences with all terms divisible by `m`, so their
increments over `m` steps are divisible by `m ^ 2`. Strong induction on `n`, using closure of the
average set under least common multiples for coprime factors, gives the result. The argument
uses neither nondegeneracy nor `P - Q - 1 ≠ 0`.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.19.
-/

namespace MetaMathlibExt

open Finset

private theorem sum_Icc_one_eq_sum_range (f : ℕ → ℤ) (N : ℕ) :
    ∑ i ∈ Icc 1 N, f i = ∑ i ∈ range N, f (i + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

/-- Members of the period set are periods of every recurrence with the same parameters. -/
private theorem dvd_sub_of_mem_lucasPeriodSet {params : LucasSequenceParams} {m : ℕ}
    (hm : m ∈ lucasPeriodSet params) {w : ℕ → ℤ}
    (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) (k : ℕ) :
    (m : ℤ) ∣ w (k + m) - w k := by
  obtain ⟨hpos, hcop, a, ha⟩ := hm
  have hπ := (lucasUPeriod_isPeriod_of_secondOrder params m hpos hcop w hw).2.2.1
  have key (j k : ℕ) : w (k + lucasUPeriod params m * j) ≡ w k [ZMOD m] := by
    induction j generalizing k with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (hπ _).trans (ih k)
  have h := key a k
  rw [← ha] at h
  exact h.symm.dvd

/-- Members of the average set divide every block sum of every recurrence. -/
private theorem dvd_sum_of_mem_lucasAverageSet {params : LucasSequenceParams} {m : ℕ}
    (hm : m ∈ lucasAverageSet params) {w : ℕ → ℤ}
    (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) (k : ℕ) :
    (m : ℤ) ∣ ∑ i ∈ range m, w (k + i + 1) := by
  have h := (lcm_mem_lucasAverageSet params m m m hm hm dvd_rfl).2.2.1 (fun i => w (k + i))
    (fun i => hw (k + i))
  simpa only [sum_Icc_one_eq_sum_range, Nat.add_assoc] using h

/-- A recurrence whose terms are all divisible by a member `m` of the period set has its
increments over `m` steps divisible by `m ^ 2`. -/
private theorem sq_dvd_sub_of_dvd {params : LucasSequenceParams} {m : ℕ}
    (hm : m ∈ lucasPeriodSet params) {f : ℕ → ℤ}
    (hf : ∀ k, f (k + 2) = params.p * f (k + 1) - params.q * f k)
    (hdvd : ∀ k, (m : ℤ) ∣ f k) (k : ℕ) :
    (m : ℤ) ^ 2 ∣ f (k + m) - f k := by
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.1.ne'
  let g (k : ℕ) : ℤ := f k / m
  have hfg (k : ℕ) : f k = m * g k := (Int.mul_ediv_cancel' (hdvd k)).symm
  have hg (k : ℕ) : g (k + 2) = params.p * g (k + 1) - params.q * g k := by
    apply mul_left_cancel₀ hm0
    rw [← hfg, hf, hfg, hfg]
    ring
  rw [hfg, hfg, ← mul_sub, sq]
  exact mul_dvd_mul_left _ (dvd_sub_of_mem_lucasPeriodSet hm hg k)

/-- Divisibility of the increments over one step of length `m` passes to every multiple. -/
private theorem dvd_sub_add_mul {F : ℕ → ℤ} {c : ℤ} {m : ℕ} (h : ∀ k, c ∣ F (k + m) - F k)
    (j k : ℕ) : c ∣ F (k + j * m) - F k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    simpa using dvd_add (h (k + j * m)) ih

/-- If `m` lies in the average set and `d ∣ m`, then `d * m` lies in the average set. -/
private theorem mul_mem_lucasAverageSet {params : LucasSequenceParams} {m d : ℕ}
    (hm : m ∈ lucasAverageSet params) (hd : d ∣ m) : d * m ∈ lucasAverageSet params := by
  have hper := hm.1
  have hpos := hper.1
  have hcop := hper.2.1
  have hdm : ((d * m : ℕ) : ℤ) ∣ (m : ℤ) ^ 2 := by
    rw [sq]
    exact_mod_cast Nat.mul_dvd_mul_right hd m
  -- Return of every recurrence after `d * m` steps.
  have hret (w : ℕ → ℤ) (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k)
      (k : ℕ) : ((d * m : ℕ) : ℤ) ∣ w (k + d * m) - w k := by
    let D (k : ℕ) : ℤ := w (k + m) - w k
    have hD (k : ℕ) : D (k + 2) = params.p * D (k + 1) - params.q * D k := by
      simp only [D]
      rw [show k + 2 + m = k + m + 2 by omega, show k + 1 + m = k + m + 1 by omega, hw, hw]
      ring
    have hDm (k : ℕ) : (m : ℤ) ∣ D k := dvd_sub_of_mem_lucasPeriodSet hper hw k
    have hD2 := dvd_sub_add_mul (sq_dvd_sub_of_dvd hper hD hDm)
    have hacc (j : ℕ) : (m : ℤ) ^ 2 ∣ w (k + j * m) - w k - j * D k := by
      induction j with
      | zero => simp
      | succ j ih =>
        have h := dvd_add ih (hD2 j k)
        rw [Nat.succ_mul, ← Nat.add_assoc]
        convert h using 1
        simp only [D]
        push_cast
        ring
    have h := dvd_add ((hdm).trans (hacc d))
      (show ((d * m : ℕ) : ℤ) ∣ d * D k by push_cast; exact mul_dvd_mul_left _ (hDm k))
    simpa using h
  -- Block sums over `d * m` consecutive terms.
  have hsum (w : ℕ → ℤ) (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) :
      ((d * m : ℕ) : ℤ) ∣ ∑ i ∈ range (d * m), w (i + 1) := by
    let σ (k : ℕ) : ℤ := ∑ i ∈ range m, w (k + i + 1)
    have hσ (k : ℕ) : σ (k + 2) = params.p * σ (k + 1) - params.q * σ k := by
      simp only [σ, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show k + 2 + i + 1 = k + i + 1 + 2 by omega,
        show k + 1 + i + 1 = k + i + 1 + 1 by omega, hw]
    have hσm (k : ℕ) : (m : ℤ) ∣ σ k := dvd_sum_of_mem_lucasAverageSet hm hw k
    have hσ2 := dvd_sub_add_mul (sq_dvd_sub_of_dvd hper hσ hσm)
    have hacc (j : ℕ) : (m : ℤ) ^ 2 ∣ ∑ i ∈ range (j * m), w (i + 1) - j * σ 0 := by
      induction j with
      | zero => simp
      | succ j ih =>
        have h := dvd_add ih (hσ2 j 0)
        rw [Nat.succ_mul, Finset.sum_range_add]
        convert h using 1
        have hblock : ∑ i ∈ range m, w (j * m + i + 1) = σ (0 + j * m) := by
          simp only [σ, Nat.zero_add]
        rw [hblock]
        push_cast
        ring
    have h := dvd_add ((hdm).trans (hacc d))
      (show ((d * m : ℕ) : ℤ) ∣ d * σ 0 by push_cast; exact mul_dvd_mul_left _ (hσm 0))
    simpa using h
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hpos
  refine (mem_lucasAverageSet_iff_return_and_dvd_sum params (d * m)).mpr
    ⟨Nat.mul_pos hd0 hpos, ?_, ?_, ?_, ?_⟩
  · have hdq : IsCoprime (d : ℤ) params.q :=
      hcop.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr hd)
    push_cast
    exact hdq.mul_left hcop
  · simpa [lucasU_zero] using hret _ (lucasU_add_two params) 0
  · simpa [Nat.add_comm, lucasU_one] using hret _ (lucasU_add_two params) 1
  · rw [sum_Icc_one_eq_sum_range]
    exact hsum _ (lucasU_add_two params)

/-- An odd prime `p` with `P ≡ 2` and `Q ≡ 1` modulo `p` lies in the average set. -/
private theorem prime_mem_lucasAverageSet {params : LucasSequenceParams} {p : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hP : params.p ≡ 2 [ZMOD p])
    (hQ : -params.q ≡ -1 [ZMOD p]) : p ∈ lucasAverageSet params := by
  have hP' : (params.p : ZMod p) = 2 := by
    simpa using (ZMod.intCast_eq_intCast_iff _ _ p).mpr hP
  have hQ' : (params.q : ZMod p) = 1 := by
    simpa using (ZMod.intCast_eq_intCast_iff _ _ p).mpr hQ
  have hU (k : ℕ) : (lucasU params k : ZMod p) = k := by
    induction k using Nat.twoStepInduction with
    | zero => simp [lucasU_zero]
    | one => simp [lucasU_one]
    | more k ih₀ ih₁ =>
      rw [lucasU_add_two]
      push_cast
      rw [ih₀, ih₁, hP', hQ']
      push_cast
      ring
  obtain ⟨t, ht⟩ := hodd
  have hgauss : p ∣ ∑ i ∈ Icc 1 p, i := by
    have h := Finset.sum_range_id_mul_two (p + 1)
    rw [Finset.sum_range_succ', Nat.add_sub_cancel] at h
    have hsum : ∑ i ∈ Icc 1 p, i = ∑ i ∈ range p, (i + 1) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp [Nat.add_comm]
    have h2 : (∑ i ∈ Icc 1 p, i) * 2 = ((t + 1) * p) * 2 := by
      rw [hsum, ← add_zero (∑ i ∈ range p, (i + 1)), h, ht]
      ring
    exact ⟨t + 1, by rw [Nat.eq_of_mul_eq_mul_right two_pos h2, mul_comm]⟩
  refine (mem_lucasAverageSet_iff_return_and_dvd_sum params p).mpr
    ⟨hp.pos, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hQ.dvd
    exact ⟨-c, 1, by linear_combination hc⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [hU, ZMod.natCast_self]
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [hU]
    simp
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    simp only [hU]
    rw [← Nat.cast_sum]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hgauss

/-- Every odd positive `n` with `P ≡ 2` and `Q ≡ 1` modulo each prime factor lies in the average
set. -/
private theorem mem_lucasAverageSet_of_odd (params : LucasSequenceParams) (n : ℕ) (hn : 0 < n)
    (hodd : Odd n)
    (hcong : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → params.p ≡ 2 [ZMOD ℓ] ∧ -params.q ≡ -1 [ZMOD ℓ]) :
    n ∈ lucasAverageSet params := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases h1 : n = 1
  · subst h1
    exact (mem_lucasAverageSet_iff_return_and_dvd_sum params 1).mpr
      ⟨one_pos, by simpa using isCoprime_one_left, by simp, by simp, by simp⟩
  obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd h1
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hmlt : m < p * m := by
    have := hp.two_le
    nlinarith
  obtain ⟨hpodd, hmodd⟩ := Nat.odd_mul.mp hodd
  have hmS := ih m hmlt hm0 hmodd fun ℓ hℓ hℓm => hcong ℓ hℓ (hℓm.trans (dvd_mul_left m p))
  by_cases hpm : p ∣ m
  · exact mul_mem_lucasAverageSet hmS hpm
  · obtain ⟨hP, hQ⟩ := hcong p hp (dvd_mul_right p m)
    have hpS := prime_mem_lucasAverageSet hp hpodd hP hQ
    have h := (lcm_mem_lucasAverageSet params p m p hpS hmS dvd_rfl).2.1
    rwa [((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm).lcm_eq_mul] at h

public section

/-- **Odd moduli in the average set when $P \equiv 2$ and $Q \equiv 1$.** Let $(P, Q)$ be a
nondegenerate Lucas pair with $P - Q - 1 \ne 0$, Lucas sequence $U$, period set $S(U)$ and average
set $S'(U)$. Let $n$ be an odd natural number (so $n \ge 1$), and suppose that $P \equiv 2$ and
$Q \equiv 1 \pmod{\ell}$ for every prime $\ell$ dividing $n$. Then every prime dividing $n$ divides
$P^2 - 4Q$, $n$ is the least element of $S'(U)$ divisible by $n$ and the least element of $S(U)$
divisible by $n$, and $n$ divides $w_1 + \dots + w_n$ for every integer sequence $w$ with
$w_{j+2} = P w_{j+1} - Q w_j$ for all $j$.

In the paper's notation $a = P$ and $b = -Q$: the hypotheses read $a + b - 1 \ne 0$, $a \equiv 2$
and $b \equiv -1 \pmod{\operatorname{rad}(n)}$, and $P^2 - 4Q$ is the discriminant $D = a^2 + 4b$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.19
(`integers-2024-A36-thm-2-19`). -/
public theorem isLeast_lucasAverageSet_of_odd (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (hab : params.p - params.q - 1 ≠
        0) (n : ℕ)
    (hodd : Odd n)
    (hcong : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → params.p ≡ 2 [ZMOD ℓ] ∧ -params.q ≡ -1 [ZMOD ℓ]) :
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → (ℓ : ℤ) ∣ params.p ^ 2 - 4 * params.q) ∧
    IsLeast {x | n ∣ x ∧ x ∈ lucasAverageSet params} n ∧
    IsLeast {x | n ∣ x ∧ x ∈ lucasPeriodSet params} n ∧ lucasAllAveragesIntegral params n := by
  -- The argument does not use nondegeneracy or `P - Q - 1 ≠ 0`; retain them as in the source.
  have _ := And.intro hnd hab
  have hn : 0 < n := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hS := mem_lucasAverageSet_of_odd params n hn hodd hcong
  refine ⟨fun ℓ hℓ hℓn => ?_, ⟨⟨dvd_rfl, hS⟩, fun x hx => Nat.le_of_dvd hx.2.1.1 hx.1⟩,
    ⟨⟨dvd_rfl, hS.1⟩, fun x hx => Nat.le_of_dvd hx.2.1 hx.1⟩,
    (lcm_mem_lucasAverageSet params n n n hS hS dvd_rfl).2.2.1⟩
  obtain ⟨hP, hQ⟩ := hcong ℓ hℓ hℓn
  have hQ1 : params.q ≡ 1 [ZMOD ℓ] := by simpa using hQ.neg
  have h : params.p ^ 2 - 4 * params.q ≡ 2 ^ 2 - 4 * 1 [ZMOD ℓ] :=
    (hP.pow 2).sub (hQ1.mul_left 4)
  simpa using h.symm.dvd

end

end MetaMathlibExt
