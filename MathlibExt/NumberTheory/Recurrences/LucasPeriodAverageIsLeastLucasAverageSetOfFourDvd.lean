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
# Periods and integral averages for multiples of four

Let `(P, Q)` be a nondegenerate Lucas pair, let `k ≥ 2`, let `n₁` be odd and put
`n = 2 ^ k * n₁`. If `P ≡ 0` and `Q ≡ 1` modulo `4` and modulo every prime dividing `n₁`, then
`n` is the least multiple of itself in both the average set and the period set, and every
recurrence with parameters `P, Q` has integral average at `n`
(`isLeast_lucasAverageSet_of_four_dvd`).

The proof follows a recurrence `w` through the state `(w j, w (j + 1), w 1 + ⋯ + w j)`, on
which one step acts by an integer matrix `T`. With `g = gcd(P, Q - 1)`, the matrix `T ^ 4 - 1`
has all entries divisible by `g`, because `T` reduces modulo `g` to a matrix of order four.
Every prime dividing `n / 4` divides `g`, so lifting through these primes shows that
`g * (n / 4)`, a multiple of `n` because `4 ∣ g`, divides every entry of `T ^ n - 1`. Hence
every state returns modulo `n` after `n` steps.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.23.
-/

namespace MetaMathlibExt

open Finset Matrix

/-- If `m` divides `a - 1` and `p ∣ m`, then `m * p` divides `a ^ p - 1`. -/
private theorem natCast_mul_dvd_pow_sub_one {R : Type*} [Ring R] {a : R} {m p : ℕ}
    (ha : (m : R) ∣ a - 1) (hpm : p ∣ m) : (m : R) * p ∣ a ^ p - 1 := by
  obtain ⟨c, hc⟩ := ha
  -- Every `a ^ i - 1` is a left multiple of `a - 1`, so the geometric sum is `p` modulo `m`.
  have hG : (m : R) ∣ ∑ i ∈ range p, a ^ i - p := by
    have h : ∑ i ∈ range p, a ^ i - p = ∑ i ∈ range p, (a ^ i - 1) := by
      rw [sum_sub_distrib]
      simp
    rw [h]
    refine dvd_sum fun i _ => ?_
    rw [← mul_geom_sum, hc, mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨d, hd⟩ := hG
  have hsum : ∑ i ∈ range p, a ^ i = p + m * d := by
    rw [← hd]
    abel
  have hmm : (m : R) * p ∣ (m : R) * m := by
    exact_mod_cast Nat.cast_dvd_cast (α := R) (mul_dvd_mul_left m hpm)
  have key : a ^ p - 1 = (m : R) * p * c + (m : R) * m * (c * d) := by
    rw [← mul_geom_sum, hc, hsum, mul_add, mul_assoc, ← Nat.cast_comm p c, ← mul_assoc,
      mul_assoc (m : R) c, ← mul_assoc c, ← Nat.cast_comm m c, mul_assoc, mul_assoc,
      ← mul_assoc (m : R) (m : R)]
  rw [key]
  exact dvd_add (dvd_mul_right _ _) (hmm.mul_right _)

/-- If `m` divides `a - 1` and every prime dividing `c` divides `m`, then `m * c` divides
`a ^ c - 1`. -/
private theorem natCast_mul_dvd_pow_sub_one_of_prime_dvd {R : Type*} [Ring R] {a : R} {m : ℕ}
    (ha : (m : R) ∣ a - 1) (c : ℕ) (hc : ∀ p : ℕ, p.Prime → p ∣ c → p ∣ m) :
    (m : R) * c ∣ a ^ c - 1 := by
  induction c using induction_on_primes with
  | zero => simp
  | one => simpa using ha
  | prime_mul p c hp ih =>
    have ih' : ((m * c : ℕ) : R) ∣ a ^ c - 1 := by
      rw [Nat.cast_mul]
      exact ih fun q hq hqc => hc q hq (dvd_mul_of_dvd_right hqc p)
    have h := natCast_mul_dvd_pow_sub_one ih'
      (dvd_mul_of_dvd_left (hc p hp (dvd_mul_right p c)) c)
    rw [← pow_mul', ← Nat.cast_mul, show m * c * p = m * (p * c) by ring, Nat.cast_mul] at h
    exact h

/-- Divisibility of an integer matrix by a natural number is divisibility of every entry. -/
private theorem natCast_dvd_matrix_iff {m : ℕ} {X : Matrix (Fin 3) (Fin 3) ℤ} :
    (m : Matrix (Fin 3) (Fin 3) ℤ) ∣ X ↔ ∀ i j, (m : ℤ) ∣ X i j := by
  constructor
  · rintro ⟨Y, rfl⟩ i j
    rw [← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul]
    exact dvd_mul_right _ _
  · intro h
    refine ⟨of fun i j => X i j / m, ?_⟩
    rw [← nsmul_eq_mul]
    ext i j
    rw [Matrix.smul_apply, of_apply, nsmul_eq_mul, Int.mul_ediv_cancel' (h i j)]

private theorem dvd_of_modEq {d P Q : ℤ} (hP : P ≡ 0 [ZMOD d]) (hQ : -Q ≡ -1 [ZMOD d]) :
    d ∣ P ∧ d ∣ Q - 1 := by
  refine ⟨Int.modEq_zero_iff_dvd.mp hP, ?_⟩
  have h := hQ.dvd
  rwa [show -1 - -Q = Q - 1 by ring] at h

public section

/-- **Multiples of $4$ in the average set when $P \equiv 0$ and $Q \equiv 1$.** Let $(P, Q)$ be a
nondegenerate Lucas pair with Lucas sequence $U$, period set $S(U)$ and average set $S'(U)$. Let
$k \ge 2$, let $n_1$ be odd and put $n = 2^k n_1$. Suppose that $P \equiv 0$ and
$Q \equiv 1 \pmod 4$, and that $P \equiv 0$ and $Q \equiv 1 \pmod{\ell}$ for every prime $\ell$
dividing $n_1$. Then $n$ is the least element of $S'(U)$ divisible by $n$ and the least element
of $S(U)$ divisible by $n$, and $n$ divides $w_1 + \dots + w_n$ for every integer sequence $w$
with $w_{j+2} = P w_{j+1} - Q w_j$ for all $j$.

In the paper's notation $a = P$ and $b = -Q$, and the hypotheses read $a \equiv 0$ and
$b \equiv -1 \pmod{4 \operatorname{rad}(n_1)}$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.23
(`integers-2024-A36-thm-2-23`). -/
theorem isLeast_lucasAverageSet_of_four_dvd (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (k n₁ : ℕ) (hk : 2 ≤ k) (hodd : Odd n₁)
    (hp4 : params.p ≡ 0 [ZMOD 4]) (hq4 : -params.q ≡ -1 [ZMOD 4])
    (hcong : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n₁ → params.p ≡ 0 [ZMOD ℓ] ∧ -params.q ≡ -1 [ZMOD ℓ]) :
    IsLeast {x | 2 ^ k * n₁ ∣ x ∧ x ∈ lucasAverageSet params} (2 ^ k * n₁) ∧
    IsLeast {x | 2 ^ k * n₁ ∣ x ∧ x ∈ lucasPeriodSet params} (2 ^ k * n₁) ∧
    lucasAllAveragesIntegral params (2 ^ k * n₁) := by
  -- Nondegeneracy is not needed for the matrix argument; retain it as in the source.
  have _ := hnd
  set n := 2 ^ k * n₁ with hn_def
  set g := Int.gcd params.p (params.q - 1) with hg_def
  have hgP : (g : ℤ) ∣ params.p := Int.gcd_dvd_left _ _
  have hgQ : (g : ℤ) ∣ params.q - 1 := Int.gcd_dvd_right _ _
  have h4g : 4 ∣ g := by
    obtain ⟨hP, hQ⟩ := dvd_of_modEq hp4 hq4
    exact Int.dvd_gcd hP hQ
  -- Every prime dividing `n` divides `g`.
  have hprime (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) : p ∣ g := by
    rcases (Nat.Prime.dvd_mul hp).mp hpn with h2 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)]
      exact (show 2 ∣ 4 by norm_num).trans h4g
    · obtain ⟨hP, hQ⟩ := dvd_of_modEq (hcong p hp h1).1 (hcong p hp h1).2
      exact Int.dvd_gcd hP hQ
  have hcop : IsCoprime (n : ℤ) params.q := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    change n.Coprime params.q.natAbs
    apply Nat.coprime_of_dvd
    intro p hp hpn hpq
    have h1 : (p : ℤ) ∣ params.q - 1 :=
      (Int.natCast_dvd_natCast.mpr (hprime p hp hpn)).trans hgQ
    have h2 : (p : ℤ) ∣ params.q := Int.natCast_dvd.mpr hpq
    have h3 : (p : ℤ) ∣ 1 := by simpa using dvd_sub h2 h1
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h3)
  have hnpos : 0 < n := Nat.mul_pos (Nat.two_pow_pos k) hodd.pos
  -- The step matrix acting on `(w j, w (j + 1), w 1 + ⋯ + w j)`.
  let T : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; -params.q, params.p, 0; 0, 1, 1]
  -- Modulo `g`, the matrix `T` has order dividing four.
  have hbase : (g : Matrix (Fin 3) (Fin 3) ℤ) ∣ T ^ 4 - 1 := by
    have hP : ((params.p : ℤ) : ZMod g) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mpr hgP
    have hQ : ((params.q : ℤ) : ZMod g) = 1 := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mpr hgQ
      push_cast at h
      exact sub_eq_zero.mp h
    have hT : (Int.castRingHom (ZMod g)).mapMatrix T = !![0, 1, 0; -1, 0, 0; 0, 1, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [T, hP, hQ]
    have hmat : (Int.castRingHom (ZMod g)).mapMatrix (T ^ 4 - 1) = 0 := by
      rw [map_sub, map_pow, map_one, hT, sub_eq_zero]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
    rw [natCast_dvd_matrix_iff]
    intro i j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mp
    simpa using congrFun (congrFun hmat i) j
  -- Lifting through the primes of `n / 4`, the matrix `T ^ n - 1` is divisible by `n`.
  have hTn : (n : Matrix (Fin 3) (Fin 3) ℤ) ∣ T ^ n - 1 := by
    set c := 2 ^ (k - 2) * n₁ with hc_def
    have hnc : n = 4 * c := by
      have h2k : 2 ^ k = 4 * 2 ^ (k - 2) := by
        rw [show 4 = 2 ^ 2 by norm_num, ← pow_add, show 2 + (k - 2) = k by omega]
      rw [hn_def, hc_def, h2k, mul_assoc]
    have hlift := natCast_mul_dvd_pow_sub_one_of_prime_dvd hbase c fun p hp hpc =>
      hprime p hp (hpc.trans (hnc ▸ dvd_mul_left c 4))
    rw [← pow_mul, ← hnc, ← Nat.cast_mul] at hlift
    exact (Nat.cast_dvd_cast (hnc ▸ mul_dvd_mul_right h4g c)).trans hlift
  obtain ⟨Y, hY⟩ := hTn
  -- Every recurrence returns modulo `n` after `n` steps, together with its running sum.
  have hreturn (w : ℕ → ℤ) (hw : ∀ j, w (j + 2) = params.p * w (j + 1) - params.q * w j) :
      (n : ℤ) ∣ w n - w 0 ∧ (n : ℤ) ∣ w (n + 1) - w 1 ∧ (n : ℤ) ∣ ∑ i ∈ Icc 1 n, w i := by
    let state (j : ℕ) : Fin 3 → ℤ := ![w j, w (j + 1), ∑ i ∈ Icc 1 j, w i]
    have hstate (j : ℕ) : T *ᵥ state j = state (j + 1) := by
      funext i
      fin_cases i <;>
        simp [T, state, hw j, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          sum_Icc_succ_top (Nat.le_add_left 1 j)] <;> ring
    have horbit (j : ℕ) : T ^ j *ᵥ state 0 = state j := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hstate]
    have hdiff : state n - state 0 = (n : ℕ) • (Y *ᵥ state 0) := by
      calc state n - state 0 = (T ^ n - 1) *ᵥ state 0 := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, horbit]
        _ = (n : ℕ) • (Y *ᵥ state 0) := by rw [hY, ← nsmul_eq_mul, Matrix.smul_mulVec]
    have hcomp (i : Fin 3) : (n : ℤ) ∣ state n i - state 0 i := by
      have h := congrFun hdiff i
      rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul] at h
      rw [h]
      exact dvd_mul_right _ _
    refine ⟨by simpa [state] using hcomp 0, by simpa [state] using hcomp 1, ?_⟩
    simpa [state] using hcomp 2
  have hsum : lucasAllAveragesIntegral params n := fun w hw => (hreturn w hw).2.2
  have hperiod : lucasUPeriod params n ∣ n := by
    obtain ⟨h0, h1, -⟩ := hreturn _ (lucasU_add_two params)
    refine (lucasUPeriod_dvd_iff params n n).mpr ⟨?_, ?_⟩
    · simpa [lucasU_zero] using h0
    · simpa [lucasU_one] using h1
  have hper : n ∈ lucasPeriodSet params := ⟨hnpos, hcop, hperiod⟩
  have havg : n ∈ lucasAverageSet params := ⟨hper, hsum _ (lucasU_add_two params)⟩
  exact ⟨⟨⟨dvd_rfl, havg⟩, fun _ hx => Nat.le_of_dvd hx.2.1.1 hx.1⟩,
    ⟨⟨dvd_rfl, hper⟩, fun _ hx => Nat.le_of_dvd hx.2.1 hx.1⟩, hsum⟩

end

end MetaMathlibExt
