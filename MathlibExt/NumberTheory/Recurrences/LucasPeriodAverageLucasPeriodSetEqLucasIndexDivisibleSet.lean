/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasAverageSetOfPEqNegQSubOne
import Mathlib.Tactic.NormNum

/-!
# Equality of the Lucas period and index-divisible sets

For a nondegenerate Lucas pair with `P = Q + 1`, the period set equals the
index-divisible set. The proof uses the first-order recurrence and the criterion for
period divisibility from `LucasPeriodAverage`.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 4.2.
-/

namespace MetaMathlibExt

@[expose] public section

private theorem q_ne_one (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (hp : params.p = params.q + 1) :
    params.q ≠ 1 := by
  intro hq
  have h := hnd.2 1 1 (by rw [hp, hq]; norm_num) (by rw [hq]; norm_num)
  exact h (by simp)

private theorem q_ne_neg_one (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (hp : params.p = params.q + 1) :
    params.q ≠ -1 := by
  intro hq
  have h := hnd.2 (-1) 1 (by rw [hp, hq]; norm_num) (by rw [hq]; norm_num)
  apply h
  apply isOfFinOrder_iff_pow_eq_one.mpr
  exact ⟨2, by decide, by norm_num⟩

/-- **Period set equals index-divisible set for nondegenerate $U(P, Q)$ with $P = Q + 1$.** Let
$U = U(P, Q)$ be a nondegenerate Lucas sequence with integer parameters $P$ and $Q \ne 0$ and
$P = Q + 1$ (in the paper's notation $U(a, b)$ with $a = P$ and $b = -Q$, this is $a = -b + 1$).
Then $S(U) = T(U)$, where $S(U)$ is the set of positive integers $n$ with $\gcd(n, Q) = 1$ and
$\pi_U(n) \mid n$, $\pi_U(n)$ being the period of $U$ modulo $n$, and $T(U)$ is the set of
positive integers $n$ with $\gcd(n, Q) = 1$ and $n \mid U_n$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 4.2
(`integers-2024-A36-thm-4-2`). -/
public theorem lucasPeriodSet_eq_lucasIndexDivisibleSet (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (hp : params.p = params.q + 1) :
    lucasPeriodSet params = lucasIndexDivisibleSet params := by
  have hstep := (lucasUPeriod_eq_restricted_of_p_eq_q_add_one params hp
    (q_ne_one params hnd hp) (q_ne_neg_one params hnd hp) hnd).2.2.1
  ext n
  constructor
  · rintro ⟨hpos, hcop, hperiod⟩
    exact ⟨hpos, hcop, ((lucasUPeriod_dvd_iff params n n).mp hperiod).1⟩
  · rintro ⟨hpos, hcop, hdiv⟩
    refine ⟨hpos, hcop, (lucasUPeriod_dvd_iff params n n).mpr ⟨hdiv, ?_⟩⟩
    rw [hstep, add_sub_cancel_right]
    exact dvd_mul_of_dvd_right hdiv _

end

end MetaMathlibExt
