/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageDegenerateSecondOrderSums
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageTwoAdicSums
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Periods and integral averages for multiples of three

For a nondegenerate Lucas pair and a positive multiple `n` of three, if `P ≡ -1` and `Q ≡ 1`
modulo every prime dividing `n`, then `n` is the least multiple of itself in both the period set
and the average set, and every recurrence with parameters `P, Q` has integral average at `n`.
We track the running sum alongside the consecutive terms and lift the return of this augmented
state from primes to prime powers.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, pp. 1–41,
  Theorem 2.22, pp. 27–28. <https://math.colgate.edu/~integers/y36/y36.pdf>
-/

namespace MetaMathlibExt

open Finset Matrix

private def sumTransition (params : LucasSequenceParams) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 1, 0; -params.q, params.p, 0; 0, 1, 1]

private abbrev reduceMatrix (m : ℕ) :
    Matrix (Fin 3) (Fin 3) ℤ →+* Matrix (Fin 3) (Fin 3) (ZMod m) :=
  (Int.castRingHom (ZMod m)).mapMatrix

private theorem reduceMatrix_sumTransition (params : LucasSequenceParams) (n : ℕ) :
    reduceMatrix n (sumTransition params) =
      !![0, 1, 0; -(params.q : ZMod n), params.p, 0; 0, 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reduceMatrix, sumTransition]

private theorem reduceMatrix_eq_iff {m : ℕ} {A B : Matrix (Fin 3) (Fin 3) ℤ} :
    reduceMatrix m A = reduceMatrix m B ↔ ∀ i j, (m : ℤ) ∣ (A - B) i j := by
  constructor
  · intro h i j
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp
      (congrArg (fun C : Matrix (Fin 3) (Fin 3) (ZMod m) => C i j) h.symm)
  · intro h
    ext i j
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mpr (h i j)).symm

-- Factor the difference of powers. Modulo `p` every term of the geometric sum is the identity.
private theorem reduceMatrix_pow_eq_one_lift {m p : ℕ} (hpm : p ∣ m)
    {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : reduceMatrix m A = 1) :
    reduceMatrix (m * p) (A ^ p) = 1 := by
  have hAm : ∀ i j, (m : ℤ) ∣ (A - 1) i j :=
    reduceMatrix_eq_iff.mp (hA.trans (map_one _).symm)
  have hAp : reduceMatrix p A = 1 := by
    rw [← map_one (reduceMatrix p), reduceMatrix_eq_iff]
    exact fun i j => (Int.natCast_dvd_natCast.mpr hpm).trans (hAm i j)
  let G := ∑ k ∈ range p, A ^ k
  have hG : reduceMatrix p G = 0 := by
    simp only [G, map_sum, map_pow, hAp, one_pow, sum_const, card_range]
    ext i j
    change p • (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) i j = 0
    simp [nsmul_eq_mul]
  have hGp : ∀ i j, (p : ℤ) ∣ G i j := by
    simpa only [map_zero, sub_zero] using
      reduceMatrix_eq_iff.mp (hG.trans (map_zero _).symm)
  rw [← map_one (reduceMatrix (m * p)), reduceMatrix_eq_iff]
  intro i j
  rw [← mul_geom_sum, Nat.cast_mul, Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => mul_dvd_mul (hAm i k) (hGp k j)

private theorem reduceMatrix_eq_one_of_prime_powers {n : ℕ} {A : Matrix (Fin 3) (Fin 3) ℤ}
    (h : ∀ p k : ℕ, p.Prime → p ^ k ∣ n → reduceMatrix (p ^ k) A = 1) :
    reduceMatrix n A = 1 := by
  rw [← map_one (reduceMatrix n), reduceMatrix_eq_iff]
  intro i j
  apply Int.dvd_natAbs.mp
  apply Int.natCast_dvd_natCast.mpr
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hpk
  apply Int.natCast_dvd_natCast.mp
  apply Int.dvd_natAbs.mpr
  exact reduceMatrix_eq_iff.mp ((h p k hp hpk).trans (map_one _).symm) i j

private theorem sumTransition_pow_eq_one (params : LucasSequenceParams) (n : ℕ)
    (h3 : 3 ∣ n) (hcoeff : ∀ p : ℕ, p.Prime → p ∣ n →
      (params.p : ZMod p) = -1 ∧ (-params.q : ZMod p) = -1) :
    (reduceMatrix n (sumTransition params)) ^ n = 1 := by
  rw [← map_pow]
  apply reduceMatrix_eq_one_of_prime_powers
  intro p k hp hpk
  cases k with
  | zero =>
    rw [pow_zero]
    exact Subsingleton.elim _ _
  | succ k =>
    have hpdiv : p ∣ n := (dvd_pow_self p k.succ_ne_zero).trans hpk
    obtain ⟨hP, hQ⟩ := hcoeff p hp hpdiv
    have hbase : reduceMatrix p (sumTransition params ^ 3) = 1 := by
      rw [map_pow, reduceMatrix_sumTransition, hP, hQ, pow_succ, pow_two]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three]
    have hlift (r : ℕ) : reduceMatrix (p ^ (r + 1)) (sumTransition params ^ (3 * p ^ r)) = 1 := by
      induction r with
      | zero =>
        change reduceMatrix (p ^ 1) (sumTransition params ^ (3 * p ^ 0)) = 1
        rw [pow_one, pow_zero, mul_one]
        exact hbase
      | succ r ih =>
        rw [pow_succ p (r + 1), pow_succ p r, ← Nat.mul_assoc, pow_mul]
        exact reduceMatrix_pow_eq_one_lift (dvd_pow_self p (Nat.succ_ne_zero r)) ih
    have hexp : 3 * p ^ k ∣ n := by
      by_cases hp3 : p = 3
      · subst p
        simpa only [pow_succ', Nat.succ_eq_add_one] using hpk
      · have hcop : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr fun h =>
          hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
        exact (hcop.pow_right k).mul_dvd_of_dvd_of_dvd h3
          ((pow_dvd_pow p (Nat.le_succ k)).trans hpk)
    obtain ⟨t, ht⟩ := hexp
    rw [ht, pow_mul, map_pow, hlift k, one_pow]

public section

/-- **Multiples of $3$ in the average set when $P \equiv -1$ and $Q \equiv 1$.** Let $(P, Q)$ be a
nondegenerate Lucas pair with Lucas sequence $U$, period set $S(U)$ and average set $S'(U)$. Let
$n \ge 1$ be divisible by $3$, and suppose that $P \equiv -1$ and $Q \equiv 1 \pmod{\ell}$ for
every prime $\ell$ dividing $n$. Then $n$ is the least element of $S'(U)$ divisible by $n$ and the
least element of $S(U)$ divisible by $n$, and $n$ divides $w_1 + \dots + w_n$ for every integer
sequence $w$ with $w_{j+2} = P w_{j+1} - Q w_j$ for all $j$.

In the paper's notation $a = P$ and $b = -Q$, and the hypotheses read $a \equiv -1$ and
$b \equiv -1 \pmod{\operatorname{rad}(n)}$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.22
(`integers-2024-A36-thm-2-22`). -/
theorem isLeast_lucasAverageSet_of_three_dvd (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (n : ℕ) (hn : 0 < n) (h3 : 3 ∣ n)
    (hcong : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → params.p ≡ -1 [ZMOD ℓ] ∧ -params.q ≡ -1 [ZMOD ℓ]) :
    IsLeast {x | n ∣ x ∧ x ∈ lucasAverageSet params} n ∧
    IsLeast {x | n ∣ x ∧ x ∈ lucasPeriodSet params} n ∧ lucasAllAveragesIntegral params n := by
  -- Nondegeneracy is not needed for the matrix argument; retain it as in the source.
  have _ := hnd
  have hcoeff (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) :
      (params.p : ZMod p) = -1 ∧ -(params.q : ZMod p) = -1 := by
    obtain ⟨hP, hQ⟩ := hcong p hp hpn
    exact ⟨by simpa using (ZMod.intCast_eq_intCast_iff _ _ p).mpr hP,
      by simpa using (ZMod.intCast_eq_intCast_iff _ _ p).mpr hQ⟩
  have hcop : IsCoprime (n : ℤ) params.q := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    change n.Coprime params.q.natAbs
    apply Nat.coprime_of_dvd
    intro p hp hpn hpq
    let : Fact p.Prime := ⟨hp⟩
    have hzero : (params.q : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
        (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpq))
    have hq := (hcoeff p hp hpn).2
    rw [hzero, neg_zero, eq_comm, neg_eq_zero] at hq
    exact one_ne_zero hq
  let T := reduceMatrix n (sumTransition params)
  have hT : T ^ n = 1 := sumTransition_pow_eq_one params n h3 hcoeff
  let f : (Fin 3 → ZMod n) → (Fin 3 → ZMod n) := T.mulVec
  have hstep (v : Fin 3 → ZMod n) :
      f v = ![v 1, (params.p : ZMod n) * v 1 - (params.q : ZMod n) * v 0, v 2 + v 1] := by
    change (reduceMatrix n (sumTransition params)).mulVec v = _
    rw [reduceMatrix_sumTransition]
    funext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg, add_comm, neg_mul]
  have hiterate (k : ℕ) (v : Fin 3 → ZMod n) : f^[k] v = T ^ k *ᵥ v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ']
      exact Matrix.mulVec_mulVec _ _ _
  have hreturn (v : Fin 3 → ZMod n) : f^[n] v = v := by
    rw [hiterate, hT, Matrix.one_mulVec]
  have hperiod : lucasUPeriod params n ∣ n := by
    let step (x : ZMod n × ZMod n) := (x.2, (params.p : ZMod n) * x.2 - params.q * x.1)
    have hproj : Function.Semiconj (fun v => (v 0, v 1)) f step := by
      intro v
      simp [hstep, step]
    have heq := hproj.iterate_right n (![0, 1, 0] : Fin 3 → ZMod n)
    rw [hreturn] at heq
    apply Function.IsPeriodicPt.minimalPeriod_dvd (f := step) (x := (0, 1))
    change step^[n] (0, 1) = (0, 1)
    simpa using heq.symm
  have hsum : lucasAllAveragesIntegral params n := by
    intro w hw
    let state (j : ℕ) : Fin 3 → ZMod n := ![w j, w (j + 1), ↑(∑ i ∈ Icc 1 j, w i)]
    have hstate (j : ℕ) : f (state j) = state (j + 1) := by
      rw [hstep]
      funext i
      fin_cases i <;>
        simp [state, hw j, Finset.sum_Icc_succ_top (Nat.le_add_left 1 j)]
    have horbit (j : ℕ) : f^[j] (state 0) = state j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, hstate]
    have hsumZero := congrFun ((horbit n).symm.trans (hreturn (state 0))) (2 : Fin 3)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
    simpa [state] using hsumZero
  have hper : n ∈ lucasPeriodSet params := ⟨hn, hcop, hperiod⟩
  have havg : n ∈ lucasAverageSet params := ⟨hper, hsum _ (lucasU_add_two params)⟩
  exact ⟨⟨⟨dvd_rfl, havg⟩, fun _ hx => Nat.le_of_dvd hx.2.1.1 hx.1⟩,
    ⟨⟨dvd_rfl, hper⟩, fun _ hx => Nat.le_of_dvd hx.2.1 hx.1⟩, hsum⟩

end

end MetaMathlibExt
