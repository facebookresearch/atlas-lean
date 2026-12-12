/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Least multiples in the Lucas period set

This module proves `exists_lucasPeriodSet_multiple`, the least-multiple statement for
nondegenerate Lucas pairs. Finite-field companion matrices and prime-power lifting give
multiples with controlled prime factors; gcd closure transfers this control to a least
multiple. The average clauses use the existing sum theorem for whole periods.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.11.
-/

namespace MetaMathlibExt

open Matrix Finset

private theorem one_mem (params : LucasSequenceParams) : 1 ∈ lucasPeriodSet params := by
  refine ⟨by decide, isCoprime_one_left, ?_⟩
  exact (lucasUPeriod_dvd_iff params 1 1).mpr ⟨by simp, by simp⟩

private theorem averages_of_coprime (params : LucasSequenceParams) (c : ℕ)
    (hc : c ∈ lucasPeriodSet params) (hcop : IsCoprime (c : ℤ) (params.p - params.q - 1)) :
    lucasAllAveragesIntegral params c := by
  by_cases hA : params.p - params.q - 1 = 0
  · have hc1 : c = 1 := by simpa [hA, Int.isCoprime_iff_gcd_eq_one] using hcop
    subst c
    intro w _
    simp
  · exact (secondOrder_sum_dvd_of_period_dvd params hA c hc.1
      (hc.2.1.mul_right hcop)).2 c hc.2.2

private theorem least_dvd_member (params : LucasSequenceParams) (n c x : ℕ)
    (hc : IsLeast {y | n ∣ y ∧ y ∈ lucasPeriodSet params} c)
    (hx : n ∣ x ∧ x ∈ lucasPeriodSet params) : c ∣ x := by
  have hd : Nat.gcd c x ∈ lucasPeriodSet params := by
    refine ⟨Nat.gcd_pos_of_pos_left x hc.1.2.1,
      hc.1.2.2.1.of_isCoprime_of_dvd_left
        (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left c x)), ?_⟩
    apply Nat.dvd_gcd
    · apply (lucasUPeriod_dvd_iff params (Nat.gcd c x) c).mpr
      obtain ⟨h0, h1⟩ := (lucasUPeriod_dvd_iff params c c).mp hc.1.2.2.2
      exact ⟨(Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left c x)).trans h0,
        (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left c x)).trans h1⟩
    · apply (lucasUPeriod_dvd_iff params (Nat.gcd c x) x).mpr
      obtain ⟨h0, h1⟩ := (lucasUPeriod_dvd_iff params x x).mp hx.2.2.2
      exact ⟨(Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right c x)).trans h0,
        (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right c x)).trans h1⟩
  have heq : Nat.gcd c x = c := le_antisymm (Nat.gcd_le_left x hc.1.2.1)
    (hc.2 ⟨Nat.dvd_gcd hc.1.1 hx.1, hd⟩)
  exact heq ▸ Nat.gcd_dvd_right c x

private def transition (params : LucasSequenceParams) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; -params.q, params.p]

private abbrev reduce (m : ℕ) :
    Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) (ZMod m) :=
  (Int.castRingHom (ZMod m)).mapMatrix

private theorem transition_pair (params : LucasSequenceParams) (r : ℕ) :
    (transition params ^ r) *ᵥ ![0, 1] = ![lucasU params r, lucasU params (r + 1)] := by
  induction r with
  | zero => simp [lucasU]
  | succ r ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    ext i
    fin_cases i <;> simp [transition, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      lucasU_add_two, Nat.succ_eq_add_one]
    ring

private theorem period_dvd_of_matrix_return (params : LucasSequenceParams) (m r : ℕ)
    (h : reduce m (transition params ^ r) = 1) : lucasUPeriod params m ∣ r := by
  apply (lucasUPeriod_dvd_iff params m r).mpr
  have hv := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod m) => M *ᵥ ![0, 1]) h
  have hpair := congrArg (fun v : Fin 2 → ℤ => fun i => (v i : ZMod m))
    (transition_pair params r)
  have hpair' : reduce m (transition params ^ r) *ᵥ ![0, 1] =
      ![(lucasU params r : ZMod m), (lucasU params (r + 1) : ZMod m)] := by
    ext i
    fin_cases i
    · simpa [reduce, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hpair (0 : Fin 2)
    · simpa [reduce, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hpair (1 : Fin 2)
  rw [hpair', Matrix.one_mulVec] at hv
  have h0 : (lucasU params r : ZMod m) = 0 := congrFun hv 0
  have h1 : (lucasU params (r + 1) : ZMod m) = 1 := congrFun hv 1
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp h0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp (by simpa using sub_eq_zero.mpr h1)⟩

private def primeCofactor (p : ℕ) : ℕ := (p - 1) ^ 2 * (p + 1)

private theorem prime_return (params : LucasSequenceParams) (p : ℕ) (hp : p.Prime)
    (hq : ¬ (p : ℤ) ∣ params.q) :
    reduce p (transition params ^ (p * primeCofactor p)) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hdet : IsUnit (reduce p (transition params)).det := by
    have hq0 : (params.q : ZMod p) ≠ 0 := by
      simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hq
    simpa [reduce, transition, Matrix.det_fin_two] using isUnit_iff_ne_zero.mpr hq0
  let g := Matrix.GeneralLinearGroup.mk'' (reduce p (transition params)) hdet
  have hcard : Nat.card (GL (Fin 2) (ZMod p)) = p * primeCofactor p := by
    rw [Matrix.card_GL_field]
    simp only [ZMod.card, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    have h₁ : 1 ≤ p := hp.one_lt.le
    have h₂ : 1 ≤ p ^ 2 := one_le_pow₀ h₁
    have h₃ : p ≤ p ^ 2 := by nlinarith [hp.two_le]
    dsimp [primeCofactor]
    zify [h₁, h₂, h₃]
    ring
  have hg : g ^ (p * primeCofactor p) = 1 := hcard ▸ pow_card_eq_one'
  have hval := congrArg (fun u : GL (Fin 2) (ZMod p) => (u : Matrix (Fin 2) (Fin 2) (ZMod p))) hg
  simpa [g, map_pow] using hval

private theorem lifted_return (p : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : reduce p A = 1) (k : ℕ) : reduce (p ^ (k + 1)) (A ^ (p ^ k)) = 1 := by
  induction k with
  | zero =>
    rw [Nat.zero_add, pow_one, pow_zero, pow_one]
    exact hA
  | succ k ih =>
    let m := p ^ (k + 1)
    let B := A ^ (p ^ k)
    have hBm (i j : Fin 2) : (m : ℤ) ∣ (B - 1) i j := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod m) => M i j) ih
      simpa [reduce, B, m, Matrix.one_apply] using sub_eq_zero.mpr h
    have hBp : reduce p B = 1 := by
      ext i j
      apply sub_eq_zero.mp
      have hd := (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (Nat.succ_ne_zero k))).trans
        (hBm i j)
      simpa [reduce, Matrix.one_apply] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    let G := ∑ j ∈ range p, B ^ j
    have hG : reduce p G = 0 := by
      simp only [G, map_sum, map_pow, hBp, one_pow, sum_const, card_range]
      ext i j
      simp [nsmul_eq_mul]
    have hGp (i j : Fin 2) : (p : ℤ) ∣ G i j := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      simpa [reduce, Matrix.one_apply] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M i j) hG
    have hd (i j : Fin 2) : ((m * p : ℕ) : ℤ) ∣ (B ^ p - 1) i j := by
      rw [← mul_geom_sum, Nat.cast_mul, Matrix.mul_apply]
      exact Finset.dvd_sum fun t _ => mul_dvd_mul (hBm i t) (hGp t j)
    change reduce (p ^ (k + 1 + 1)) (A ^ (p ^ (k + 1))) = 1
    have he : p ^ (k + 1 + 1) = m * p := pow_succ p (k + 1)
    have he' : A ^ (p ^ (k + 1)) = B ^ p := by rw [pow_succ, pow_mul]
    rw [he, he']
    ext i j
    apply sub_eq_zero.mp
    simpa [reduce, m, B, Matrix.one_apply] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (m * p)).mpr (hd i j)

private def smoothMultiple (n B : ℕ) : ℕ := n * ∏ p ∈ Nat.primesBelow (B + 1), primeCofactor p

private theorem cofactor_support (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hd : q ∣ primeCofactor p) : q ≤ max 3 p := by
  rcases hq.dvd_mul.mp hd with hd | hd
  · have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hq.dvd_of_dvd_pow hd)
    omega
  · have hle := Nat.le_of_dvd (by omega : 0 < p + 1) hd
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · rcases hq.eq_two_or_odd with rfl | hqodd <;> omega

private theorem cofactor_coprime (p : ℕ) (hp : p.Prime) : (primeCofactor p).Coprime p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hp2 := hp.two_le
  rcases hp.dvd_mul.mp hd with hd | hd
  · have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hp.dvd_of_dvd_pow hd)
    omega
  · have h1 : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_refl p)).mpr hd
    exact hp.not_dvd_one h1

private theorem smooth_support (n B : ℕ) (hB : 3 ≤ B)
    (hn : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ B) :
    ∀ p : ℕ, p.Prime → p ∣ smoothMultiple n B → p ≤ B := by
  have hprod (s : Finset ℕ) (hs : s ⊆ Nat.primesBelow (B + 1)) :
      ∀ p : ℕ, p.Prime → p ∣ ∏ q ∈ s, primeCofactor q → p ≤ B := by
    induction s using Finset.induction_on with
    | empty =>
      intro p hp hd
      simp only [prod_empty] at hd
      exact False.elim (hp.not_dvd_one hd)
    | @insert q s hqs ih =>
      intro p hp hd
      rw [prod_insert hqs] at hd
      rcases hp.dvd_mul.mp hd with hd | hd
      · have hq := Nat.mem_primesBelow.mp (hs (mem_insert_self q s))
        have hle := cofactor_support q p hq.2 hp hd
        have hqB := hq.1
        omega
      · exact ih (fun _ ht => hs (mem_insert_of_mem ht)) p hp hd
  intro p hp hd
  rcases hp.dvd_mul.mp hd with hd | hd
  · exact hn p hp hd
  · exact hprod (Nat.primesBelow (B + 1)) (fun _ h => h) p hp hd

private theorem smooth_exists (params : LucasSequenceParams) (n B : ℕ) (hn : 0 < n)
    (hB : 3 ≤ B) (hnB : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ B)
    (hQ : ∀ p : ℕ, p.Prime → p ≤ B → ¬ (p : ℤ) ∣ params.q) :
    ∃ x, n ∣ x ∧ x ∈ lucasPeriodSet params ∧
      ∀ p : ℕ, p.Prime → p ∣ x → p ≤ B := by
  let x := smoothMultiple n B
  have hxpos : 0 < x := by
    apply Nat.mul_pos hn
    apply Finset.prod_pos
    intro p hp
    have hp' := (Nat.mem_primesBelow.mp hp).2
    exact Nat.mul_pos (pow_pos (Nat.sub_pos_of_lt hp'.one_lt) _)
      (by omega)
  have hsupport := smooth_support n B hB hnB
  have hcop : IsCoprime (x : ℤ) params.q := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    change x.Coprime params.q.natAbs
    apply Nat.coprime_of_dvd
    intro p hp hpx hpq
    exact hQ p hp (hsupport p hp hpx) (Int.natCast_dvd.mpr hpq)
  refine ⟨x, dvd_mul_right n _, ⟨hxpos, hcop, ?_⟩, hsupport⟩
  apply period_dvd_of_matrix_return
  ext i j
  apply sub_eq_zero.mp
  have hd : (x : ℤ) ∣ (transition params ^ x - 1) i j := by
    apply Int.natCast_dvd.mpr
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hpk
    cases k with
    | zero => simp
    | succ k =>
      have hpx : p ∣ x := (dvd_pow_self p (Nat.succ_ne_zero k)).trans hpk
      have hpB := hsupport p hp hpx
      have hpMem : p ∈ Nat.primesBelow (B + 1) := Nat.mem_primesBelow.mpr ⟨by omega, hp⟩
      have hcof : primeCofactor p ∣ x :=
        (dvd_prod_of_mem _ hpMem).trans (dvd_mul_left _ n)
      have hexp : (p * primeCofactor p) * p ^ k ∣ x := by
        have h := ((cofactor_coprime p hp).pow_right (k + 1)).mul_dvd_of_dvd_of_dvd hcof hpk
        simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using h
      have hr := lifted_return p (transition params ^ (p * primeCofactor p))
        (prime_return params p hp (hQ p hp hpB)) k
      obtain ⟨t, ht⟩ := hexp
      have hxreturn : reduce (p ^ (k + 1)) (transition params ^ x) = 1 := by
        rw [ht, pow_mul, map_pow, pow_mul, hr, one_pow]
      apply Int.natCast_dvd.mp
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (k + 1))).mp
      simpa [reduce, Matrix.one_apply] using
        sub_eq_zero.mpr (congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1))) => M i j)
          hxreturn)
  simpa [reduce, Matrix.one_apply] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ x).mpr hd

private theorem separated_multiple (params : LucasSequenceParams) (n : ℕ) (a : ℤ)
    (ha : a.natAbs ≠ 1)
    (ha5 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → 5 ≤ p) (hQa : params.q ∣ a)
    (hn : 0 < n)
    (hsep : ∀ p q : ℕ, p.Prime → q.Prime → p ∣ n → (q : ℤ) ∣ a → p < q) :
    ∃ x, n ∣ x ∧ x ∈ lucasPeriodSet params ∧ IsCoprime (x : ℤ) a := by
  let L := a.natAbs.minFac
  have hL : L.Prime := Nat.minFac_prime ha
  have hLd : (L : ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.minFac_dvd _)
  have hL5 := ha5 L hL hLd
  have hnB (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) : p ≤ L - 1 := by
    have h := hsep p L hp hL hpn hLd
    omega
  have hQ (p : ℕ) (hp : p.Prime) (hpB : p ≤ L - 1) : ¬ (p : ℤ) ∣ params.q := by
    intro hd
    have hle : L ≤ p := Nat.minFac_le_of_dvd hp.two_le (Int.natCast_dvd.mp (hd.trans hQa))
    omega
  obtain ⟨x, hnx, hx, hs⟩ := smooth_exists params n (L - 1) hn (by omega) hnB hQ
  refine ⟨x, hnx, hx, ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  change x.Coprime a.natAbs
  apply Nat.coprime_of_dvd
  intro p hp hpx hpa
  have hle : L ≤ p := Nat.minFac_le_of_dvd hp.two_le hpa
  have h := hs p hp hpx
  omega

set_option linter.unusedVariables false in
/-- **Least multiples in $S(U)$ for nondegenerate $U(P, Q)$.** Let $P$ and $Q \ne 0$ be integers
forming a nondegenerate Lucas pair, and let $U$ be the Lucas sequence given by $U_0 = 0$,
$U_1 = 1$ and $U_{k+2} = P U_{k+1} - Q U_k$. Let $S(U)$ be the set of positive integers $n$
coprime to $Q$ such that the period $\pi_U(n)$ of $U$ modulo $n$ divides $n$, and say that a
natural number $x$ has integral averages if $x \mid w_1 + \dots + w_x$ for every integer sequence
$(w_k)_{k \ge 0}$ with $w_{k+2} = P w_{k+1} - Q w_k$ for all $k$. Then $1$ is the least element
of $S(U)$ divisible by $1$, that is, the least element of $S(U)$. If $Q \ne \pm 1$ and every prime
factor of $Q$ is at least $5$, then: every $n \ge 2$ whose prime factors are all smaller than
every prime factor of $Q$ divides some element of $S(U)$; for every $n > 0$ whose prime factors
are all smaller than every prime factor of $Q$, if $c$ is the least element of $S(U)$ divisible
by $n$ and $\gcd(c, P - Q - 1) = 1$, then $c$ has integral averages; and if moreover
$P - Q - 1 \notin \{-1, 0, 1\}$ and every prime factor of $P - Q - 1$ is at least $5$, then for
every $n > 0$ whose prime factors are all smaller than every prime factor of $Q (P - Q - 1)$, the
least element of $S(U)$ divisible by $n$, if it exists, has integral averages. If $Q = \pm 1$,
then every $n > 0$ divides some element of $S(U)$. If $(P, Q)$ is $(1, -1)$, $(-1, -1)$ or
$(3, 1)$, then for every $n > 0$ the least element of $S(U)$ divisible by $n$, if it exists, has
integral averages.

In the paper's notation $a = P$ and $b = -Q$, so $P - Q - 1 = a + b - 1$. The claims for
$b = \pm 1$ are stated without the hypothesis that the least prime factor of $b$ is at least $5$,
which they would contradict under the paper's convention that the least prime factor of $\pm 1$
is $1$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.11
(`integers-2024-A36-thm-2-11`). -/
public theorem exists_lucasPeriodSet_multiple (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) :
    IsLeast {x | 1 ∣ x ∧ x ∈ lucasPeriodSet params} 1 ∧
    ((params.q ≠ 1 ∧ params.q ≠ -1 ∧ ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ params.q → 5 ≤ ℓ) →
      (∀ n : ℕ, 2 ≤ n →
        (∀ ℓ ℓ' : ℕ, ℓ.Prime → ℓ'.Prime → ℓ ∣ n → (ℓ' : ℤ) ∣ params.q → ℓ < ℓ') →
        ∃ x, n ∣ x ∧ x ∈ lucasPeriodSet params) ∧
      (∀ n c : ℕ, 0 < n →
        (∀ ℓ ℓ' : ℕ, ℓ.Prime → ℓ'.Prime → ℓ ∣ n → (ℓ' : ℤ) ∣ params.q → ℓ < ℓ') →
        IsLeast {x | n ∣ x ∧ x ∈ lucasPeriodSet params} c →
        IsCoprime (c : ℤ) (params.p - params.q - 1) → lucasAllAveragesIntegral params c) ∧
      (params.p - params.q - 1 ≠ 1 → params.p - params.q - 1 ≠ -1 →
        params.p - params.q - 1 ≠ 0 →
        (∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ params.p - params.q - 1 → 5 ≤ ℓ) →
        ∀ n c : ℕ, 0 < n →
          (∀ ℓ ℓ' : ℕ, ℓ.Prime → ℓ'.Prime → ℓ ∣ n →
            (ℓ' : ℤ) ∣ params.q * (params.p - params.q - 1) → ℓ < ℓ') →
          IsLeast {x | n ∣ x ∧ x ∈ lucasPeriodSet params} c →
          lucasAllAveragesIntegral params c)) ∧
    ((params.q = 1 ∨ params.q = -1) → ∀ n : ℕ, 0 < n → ∃ x, n ∣ x ∧ x ∈ lucasPeriodSet params) ∧
    ((params.p = 1 ∧ params.q = -1 ∨ params.p = -1 ∧ params.q = -1 ∨
        params.p = 3 ∧ params.q = 1) →
      ∀ n c : ℕ, 0 < n → IsLeast {x | n ∣ x ∧ x ∈ lucasPeriodSet params} c →
        lucasAllAveragesIntegral params c)
    := by
  refine ⟨⟨⟨one_dvd _, one_mem params⟩, fun x hx => hx.2.1⟩, ?_, ?_, ?_⟩
  · rintro ⟨hq1, hqneg1, hq5⟩
    have hqAbs : params.q.natAbs ≠ 1 := by
      intro h
      rcases Int.natAbs_eq_iff.mp h with h | h
      · exact hq1 (by simpa using h)
      · exact hqneg1 (by simpa using h)
    refine ⟨?_, ?_, ?_⟩
    · intro n hn hsep
      obtain ⟨x, hnx, hx, _⟩ := separated_multiple params n params.q hqAbs hq5
        (dvd_refl _) (by omega) hsep
      exact ⟨x, hnx, hx⟩
    · intro n c _ _ hc hcop
      exact averages_of_coprime params c hc.1.2 hcop
    · intro _ _ _ hA5 n c hn hsep hc
      have hqaAbs : (params.q * (params.p - params.q - 1)).natAbs ≠ 1 := by
        rw [Int.natAbs_mul]
        intro h
        exact hqAbs (Nat.eq_one_of_mul_eq_one_right h)
      have hqa5 (p : ℕ) (hp : p.Prime)
          (hd : (p : ℤ) ∣ params.q * (params.p - params.q - 1)) : 5 ≤ p := by
        have hd' := Int.natCast_dvd.mp hd
        rw [Int.natAbs_mul] at hd'
        rcases hp.dvd_mul.mp hd' with hd' | hd'
        · exact hq5 p hp (Int.natCast_dvd.mpr hd')
        · exact hA5 p hp (Int.natCast_dvd.mpr hd')
      obtain ⟨x, hnx, hx, hcop⟩ := separated_multiple params n
        (params.q * (params.p - params.q - 1)) hqaAbs hqa5 (dvd_mul_right _ _) hn hsep
      have hcx := least_dvd_member params n c x hc ⟨hnx, hx⟩
      exact averages_of_coprime params c hc.1.2
        (hcop.of_mul_right_right.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr hcx))
  · intro hq n hn
    obtain ⟨x, hnx, hx, _⟩ := smooth_exists params n (max n 3) hn (le_max_right _ _)
      (fun p _ hpn => (Nat.le_of_dvd hn hpn).trans (le_max_left _ _)) (by
        intro p hp _ hd
        rcases hq with hq | hq
        · rw [hq] at hd
          exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd)
        · rw [hq] at hd
          have hd' : (p : ℤ) ∣ 1 := by simpa only [dvd_neg] using hd
          exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd'))
    exact ⟨x, hnx, hx⟩
  · intro hparams n c _ hc
    apply averages_of_coprime params c hc.1.2
    rcases hparams with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
      rw [hp, hq] <;> norm_num [Int.isCoprime_iff_gcd_eq_one]

end MetaMathlibExt
