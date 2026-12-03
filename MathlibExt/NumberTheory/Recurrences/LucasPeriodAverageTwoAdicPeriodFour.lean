/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
import MathlibExt.NumberTheory.Recurrences.LucasDoublingDivisibility
import MathlibExt.NumberTheory.Recurrences.LucasPeriodPowersOfTwo
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lucas periods and averages for $P \equiv 0$ and $Q \equiv 1$ modulo four

For a nondegenerate Lucas pair with $P \equiv 0 \pmod 4$ and $Q \equiv 1 \pmod 4$,
every positive power of two belongs to the period set and every power of two at least four
belongs to the average set. The least even members are respectively two and four. For $k \ge 2$,
the first $n$ Lucas terms sum to a multiple of $2^k$ whenever $2^k$ divides $n$, and every
recurrence with these parameters has integral average at $n = 2^k$. The proof lifts the
four-step return modulo eight to a return at $2^k$ modulo $2^{k+1}$.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, pp. 1–41,
  Theorem 2.17 (pp. 23–24). We use Lemma 1.1 (pp. 3–4), Theorem 2.14 (p. 22), and
  the sum formula of Theorem 2.2 (p. 9). <https://math.colgate.edu/~integers/y36/y36.pdf>
* Morgan Ward, *The Arithmetical Theory of Linear Recurring Series*, Transactions of the
  American Mathematical Society 35 (1933), pp. 600–628, especially pp. 619–620 and 627–628.
  The source invokes this via Theorem 1.4 (viii); here we lift the return directly using
  the doubling identities in `MathlibExt.NumberTheory.Recurrences.LucasDoublingDivisibility`.
* We reuse `lucasU_sum_odd_of_even_p` from
  `MathlibExt.NumberTheory.Recurrences.LucasPeriodPowersOfTwo` for period-set leastness and
  the odd two-term Lucas sum. Its return argument uses the same doubling identities.
-/

namespace MetaMathlibExt

open MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted in
-- The four-step return is modulo eight; each doubling of the index doubles the modulus.
private theorem lucas_return_mod_two_pow_succ (params : LucasSequenceParams) {a b : ℤ}
    (hp : params.p = 4 * a) (hq : params.q = 4 * b + 1) (j : ℕ) :
    (2 : ℤ) ^ (j + 3) ∣ lucasU params (2 ^ (j + 2)) ∧
      (2 : ℤ) ^ (j + 3) ∣ lucasU params (2 ^ (j + 2) + 1) - 1 := by
  obtain ⟨hd, ho, -⟩ := lucasU_two_mul_and_lucasU_dvd params
  induction j with
  | zero =>
    have hu₂ : lucasU params 2 = params.p := by
      have h : lucasU params 2 = params.p * lucasU params 1 - params.q * lucasU params 0 :=
        lucasU_add_two params 0
      simpa only [lucasU_zero, lucasU_one, mul_one, mul_zero, sub_zero] using h
    have hu₃ : lucasU params 3 = params.p ^ 2 - params.q := by
      have h : lucasU params 3 = params.p * lucasU params 2 - params.q * lucasU params 1 :=
        lucasU_add_two params 1
      simpa only [hu₂, lucasU_one, mul_one, pow_two] using h
    change (8 : ℤ) ∣ lucasU params (2 * 2) ∧ (8 : ℤ) ∣ lucasU params (2 * 2 + 1) - 1
    rw [hd, ho, lucasV_eq_two_mul_lucasU_add_one_sub, hu₂, hu₃, hp, hq]
    exact ⟨⟨a * (8 * a ^ 2 - 4 * b - 1), by ring⟩,
      ⟨32 * a ^ 4 - 6 * (4 * b + 1) * a ^ 2 + 2 * b ^ 2 + b, by ring⟩⟩
  | succ j ih =>
    let r : ℕ := 2 ^ (j + 2)
    change (2 : ℤ) ^ (j + 3 + 1) ∣ lucasU params (2 ^ (j + 2 + 1)) ∧
      (2 : ℤ) ^ (j + 3 + 1) ∣ lucasU params (2 ^ (j + 2 + 1) + 1) - 1
    rw [pow_succ' (2 : ℕ) (j + 2), hd, ho, pow_succ (2 : ℤ) (j + 3)]
    constructor
    · refine mul_dvd_mul ih.1 ?_
      rw [lucasV_eq_two_mul_lucasU_add_one_sub, hp]
      exact ⟨lucasU params (r + 1) - 2 * a * lucasU params r, by dsimp [r]; ring⟩
    · obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := ih
      have hy' : lucasU params (r + 1) = 1 + 2 ^ (j + 3) * y := by
        dsimp [r]
        omega
      change (2 : ℤ) ^ (j + 3) * 2 ∣ -params.q * lucasU params r ^ 2 +
        lucasU params (r + 1) ^ 2 - 1
      refine ⟨y + 2 ^ (j + 2) * (y ^ 2 - params.q * x ^ 2), ?_⟩
      change lucasU params r = _ at hx
      rw [hx, hy', pow_succ' (2 : ℤ) (j + 2)]
      ring

/-- **Powers of two when $P \equiv 0$ and $-Q \equiv -1 \pmod 4$.** Let $P$ and $Q \ne 0$ be
integers forming a nondegenerate Lucas pair with $P \equiv 0 \pmod 4$ and $-Q \equiv -1 \pmod 4$,
and let $U$ be the Lucas sequence given by $U_0 = 0$, $U_1 = 1$ and
$U_{k+2} = P U_{k+1} - Q U_k$. Let $S(U)$ be the set of positive integers $n$ coprime to $Q$ such
that the period $\pi_U(n)$ of $U$ modulo $n$ divides $n$, let $S'(U)$ be the set of $n \in S(U)$
with $n \mid U_1 + \dots + U_n$, and say that a natural number $x$ has integral averages if
$x \mid w_1 + \dots + w_x$ for every integer sequence $(w_k)_{k \ge 0}$ with
$w_{k+2} = P w_{k+1} - Q w_k$ for all $k$. Then $2^i \in S(U)$ for every $i \ge 1$; for every
$k \ge 2$ and every natural number $n$ with $2^k \mid n$ and $2^{k+1} \nmid n$, one has
$2^k \mid U_1 + \dots + U_n$; the least even element of $S'(U)$ is $4$, while the least even
element of $S(U)$ is $2$; and for every $k \ge 2$, $2^k$ is the least multiple of $2^k$ in
$S'(U)$ and in $S(U)$, and $2^k$ has integral averages.

In the paper's notation $a = P$ and $b = -Q$, so the hypotheses are $a \equiv 0$ and
$b \equiv -1 \pmod 4$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.17
(`integers-2024-A36-thm-2-17`). -/
public theorem lucasAverageSet_two_pow_of_p_zero_mod_four (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (hp : params.p ≡ 0 [ZMOD 4]) (hq : -params.q
        ≡ -1 [ZMOD 4]) :
    (∀ i, 1 ≤ i → 2 ^ i ∈ lucasPeriodSet params) ∧
    (∀ n k : ℕ, 2 ≤ k → 2 ^ k ∣ n → ¬ 2 ^ (k + 1) ∣ n →
      ((2 ^ k : ℕ) : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, lucasU params i) ∧
    IsLeast {x | 2 ∣ x ∧ x ∈ lucasAverageSet params} 4 ∧
    IsLeast {x | 2 ∣ x ∧ x ∈ lucasPeriodSet params} 2 ∧
    ∀ k, 2 ≤ k → IsLeast {x | 2 ^ k ∣ x ∧ x ∈ lucasAverageSet params} (2 ^ k) ∧
      IsLeast {x | 2 ^ k ∣ x ∧ x ∈ lucasPeriodSet params} (2 ^ k) ∧
      lucasAllAveragesIntegral params (2 ^ k) := by
  obtain ⟨a, ha⟩ := Int.modEq_zero_iff_dvd.mp hp
  have hq' : (1 : ℤ) ≡ params.q [ZMOD 4] := by simpa using hq.symm.neg
  obtain ⟨b, hb⟩ := Int.modEq_iff_dvd.mp hq'
  have hb' : params.q = 4 * b + 1 := by omega
  have hpEven : Even params.p := ⟨2 * a, by omega⟩
  have hqOdd : Odd params.q := ⟨2 * b, by omega⟩
  obtain ⟨hsum_odd, hperiod_least⟩ := lucasU_sum_odd_of_even_p params hnd hpEven hqOdd
  have hcop (k : ℕ) : IsCoprime ((2 ^ k : ℕ) : ℤ) params.q := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hqOdd.isCoprime_two.symm.pow_left (m := k)
  have hD : params.p ^ 2 - 4 * params.q ≠ 0 := by
    have h : params.p ^ 2 - 4 * params.q = 16 * (a ^ 2 - b) - 4 := by rw [ha, hb']; ring
    omega
  let c : ℤ := 2 * (a - b) - 1
  have hc : params.p - params.q - 1 = 2 * c := by dsimp [c]; omega
  have hcOdd : Odd c := ⟨a - b - 1, by dsimp [c]; ring⟩
  have hcoeff : params.p - params.q - 1 ≠ 0 := by
    obtain ⟨d, hd⟩ := hcOdd
    omega
  have hstrong (k : ℕ) (hk : 2 ≤ k) : lucasUPeriod params (2 ^ (k + 1)) ∣ 2 ^ k := by
    rw [lucasUPeriod_dvd_iff, Nat.cast_pow, Nat.cast_ofNat]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact lucas_return_mod_two_pow_succ params ha hb' j
  have hsum (n k : ℕ) (hk : 2 ≤ k) (hn : 2 ^ k ∣ n) (w : ℕ → ℤ)
      (hw : ∀ i, w (i + 2) = params.p * w (i + 1) - params.q * w i) :
      ((2 ^ k : ℕ) : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, w i := by
    obtain ⟨hformula, hendpoint⟩ := (secondOrder_sum_formula params hD w hw).1 hcoeff
    have hd := hendpoint (2 ^ (k + 1)) n (by positivity) (hcop _) ((hstrong k hk).trans hn)
    rw [← hformula n, hc, Nat.cast_pow, Nat.cast_ofNat, pow_succ', mul_assoc] at hd
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact (hcOdd.isCoprime_two.symm.pow_left (m := k)).dvd_of_dvd_mul_left
      ((mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hd)
  have haverage (k : ℕ) (hk : 2 ≤ k) : 2 ^ k ∈ lucasAverageSet params := by
    obtain ⟨hzero, hone⟩ := (lucasUPeriod_dvd_iff params (2 ^ (k + 1)) (2 ^ k)).mp (hstrong k hk)
    have hcast : ((2 ^ k : ℕ) : ℤ) ∣ ((2 ^ (k + 1) : ℕ) : ℤ) :=
      Int.ofNat_dvd.mpr (pow_dvd_pow 2 (Nat.le_succ k))
    exact (mem_lucasAverageSet_iff_return_and_dvd_sum params (2 ^ k)).mpr
      ⟨by positivity, hcop k, hcast.trans hzero, hcast.trans hone,
        hsum _ k hk dvd_rfl _ (lucasU_add_two params)⟩
  refine ⟨fun i _ => (hperiod_least i).1.2,
    fun n k hk hn _ => hsum n k hk hn _ (lucasU_add_two params), ?_, hperiod_least 1, ?_⟩
  · refine ⟨⟨by decide, haverage 2 (by decide)⟩, ?_⟩
    intro x hx
    have hpos := ((mem_lucasAverageSet_iff_return_and_dvd_sum params x).mp hx.2).1
    have hne : x ≠ 2 := by
      rintro rfl
      exact (hsum_odd 2 rfl).2
        ((mem_lucasAverageSet_iff_return_and_dvd_sum params 2).mp hx.2).2.2.2.2
    have hd : 2 ∣ x := hx.1
    omega
  · intro k hk
    refine ⟨⟨⟨dvd_rfl, haverage k hk⟩, ?_⟩, hperiod_least k, ?_⟩
    · intro x hx
      exact Nat.le_of_dvd ((mem_lucasAverageSet_iff_return_and_dvd_sum params x).mp hx.2).1 hx.1
    · exact hsum _ k hk dvd_rfl

end MetaMathlibExt
