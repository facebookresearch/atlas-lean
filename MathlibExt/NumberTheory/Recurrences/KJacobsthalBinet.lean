/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.KJacobsthal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import MathlibExt.NumberTheory.Recurrences.LucasCompanionSquare
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition

/-!
# Binet-type identities for k-Jacobsthal numbers

For every natural parameter `k` and index `n`, we express the sum and difference of the
companion Lucas term and the discriminant square root times the Lucas term in terms of the
characteristic roots. The square identity holds over the integers. Unlike the source's
restriction to positive `k`, these formulas also hold at `k = 0`: the roots remain distinct
and the positive root remains nonzero.

For natural numbers `k`, `m`, and `n`, we also give the two addition formulas at `m + n` over
`ℤ`, including `k = 0`. The first specializes Lucas sequence addition; for the companion
formula, adding the two root-product identities cancels the mixed terms.

## References

* Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
  k-Jacobsthal–Lucas Numbers*, INTEGERS 25 (2025), Article A74, pp. 1–15, Lemmas 1 and 2 and
  equations (4) and (5) (p. 3). <https://math.colgate.edu/~integers/z74/z74.pdf>
* D. Jhala, K. Sisodiya and G. P. S. Rathore, *On some identities for k-Jacobsthal numbers*,
  International Journal of Mathematical Analysis 7 (2013), no. 9–12, pp. 551–556,
  Proposition 2.1 (the Binet formula for $J_{k,n}$). <https://doi.org/10.12988/ijma.2013.13052>
* H. Campos, P. Catarino, A. P. Aires, P. Vasco and A. Borges, *On Some Identities of
  k-Jacobsthal-Lucas Numbers*, International Journal of Mathematical Analysis 8 (2014), no. 10,
  pp. 489–494, Proposition 2.1 (the Binet formula for $j_{k,n}$).
  <https://doi.org/10.12988/ijma.2014.4249>
* Ş. Uygun, *On the k-Jacobsthal Lucas Numbers of Arithmetic Indexes*, International Journal of
  Contemporary Mathematical Sciences 11 (2016), no. 4, pp. 173–183, equations (2.5) and (2.9)
  (the first addition formula and the square identity, credited in Remark 1 of Nilsrakoo and
  Nilsrakoo).
  <https://doi.org/10.12988/ijcms.2016.51263>
* Benjamin Earp-Lynch, Simon Earp-Lynch, Omar Kihel and Puntani Pongsumpun, *Extension of the
  Equation $\sum_{j=1}^k j F_j^p = F_n^q$ to a Family of Lucas Sequences*, The Fibonacci
  Quarterly 62 (2024), no. 3, pp. 241–257, Lemma 2.1 (vi) (the general Lucas square identity).
  <https://www.mathstat.dal.ca/FQ/Papers/62-3/earplynch07182024.pdf>
* The Lean root setup follows `companionKJacobsthal_mul_eq_integral` in
  `MathlibExt.NumberTheory.Recurrences.KJacobsthalIntegralCompanionKJacobsthalMulEqIntegral`,
  which follows `tendsto_lucasU_kJacobsthal_ratio` in
  `MathlibExt.NumberTheory.Recurrences.KJacobsthal` and uses `lucas_binet_formulas_of_field`
  from `MathlibExt.NumberTheory.Recurrences.LucasBinetFormula`. For the square identity we
  specialize `lucasV_sq_eq` from `MathlibExt.NumberTheory.Recurrences.LucasCompanionSquare`.
* For the first addition formula, we specialize `two_mul_lucasU_add` from
  `MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition`.
-/

namespace MetaMathlibExt

local notation "J[" k ", " n "]" => (lucasU (kJacobsthalParams k) n : ℝ)
local notation "jL[" k ", " n "]" => (lucasV (kJacobsthalParams k) n : ℝ)
local notation "Δ[" k "]" => Real.sqrt ((k : ℝ) ^ 2 + 8)

/-- **Binet-type identities for k-Jacobsthal numbers.** Let $k$ and $n$ be natural numbers, let
$J_{k,n} = U_n(k, -2)$ and $j_{k,n} = V_n(k, -2)$ be the $k$-Jacobsthal and
$k$-Jacobsthal–Lucas numbers, and let $\Delta_k = \sqrt{k^2 + 8}$ and $\sigma_k = (k + \Delta_k)/2$.
Then, in $\mathbb{R}$, $j_{k,n} + \Delta_k J_{k,n} = 2\sigma_k^n$ and
$j_{k,n} - \Delta_k J_{k,n} = 2(-2)^n / \sigma_k^n$, and, in $\mathbb{Z}$,
$j_{k,n}^2 - (k^2 + 8) J_{k,n}^2 = (-2)^{n+2}$.

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Lemma 1 (`integers-2025-A74-lem-1`). -/
public theorem kJacobsthal_binet_identities (k n : ℕ) :
    jL[k, n] + Δ[k] * J[k, n] = 2 * ((k + Δ[k]) / 2) ^ n ∧
      jL[k, n] - Δ[k] * J[k, n] = 2 * (-2) ^ n / ((k + Δ[k]) / 2) ^ n ∧
      lucasV (kJacobsthalParams k) n ^ 2 - ((k : ℤ) ^ 2 + 8) * lucasU (kJacobsthalParams k) n ^ 2 =
        (-2) ^ (n + 2) := by
  let α := ((k : ℝ) + Δ[k]) / 2
  let β := ((k : ℝ) - Δ[k]) / 2
  have hΔ : 0 < Δ[k] := Real.sqrt_pos.2 (by positivity)
  have hα : 0 < α := by dsimp [α]; positivity
  have hsub : α - β = Δ[k] := by dsimp [α, β]; ring
  have hne : α ≠ β := sub_ne_zero.mp (hsub ▸ hΔ.ne')
  have hsum : α + β = ((kJacobsthalParams k).p : ℝ) := by
    simp [α, β, kJacobsthalParams]
    ring
  have hprod : α * β = (-2 : ℝ) := by
    have hsq : Δ[k] ^ 2 = (k : ℝ) ^ 2 + 8 := Real.sq_sqrt (by positivity)
    dsimp [α, β]
    nlinarith
  obtain ⟨hU, hV⟩ := (lucas_binet_formulas_of_field (kJacobsthalParams k) α β hsum
    (by simpa [kJacobsthalParams] using hprod)).1 hne n
  have hU' : Δ[k] * J[k, n] = α ^ n - β ^ n := by
    rw [hsub] at hU
    simpa only [mul_comm] using (eq_div_iff hΔ.ne').mp hU
  refine ⟨?_, ?_, ?_⟩
  · rw [hV, hU']
    change α ^ n + β ^ n + (α ^ n - β ^ n) = 2 * α ^ n
    ring
  · have hβ : β = -2 / α := (eq_div_iff hα.ne').mpr (by rwa [mul_comm])
    calc
      _ = 2 * β ^ n := by rw [hV, hU']; ring
      _ = _ := by
        change 2 * β ^ n = 2 * (-2 : ℝ) ^ n / α ^ n
        rw [hβ, div_pow, mul_div_assoc]
  · have hp : (kJacobsthalParams k).p = (k : ℤ) := rfl
    have hq : (kJacobsthalParams k).q = -2 := rfl
    have hnorm := lucasV_sq_eq (kJacobsthalParams k) n
    rw [hp, hq] at hnorm
    rw [hnorm, pow_add]
    ring

/-- **Addition formulas for k-Jacobsthal numbers.** Let $k$, $m$ and $n$ be natural numbers and
let $J_{k,n} = U_n(k, -2)$ and $j_{k,n} = V_n(k, -2)$ be the $k$-Jacobsthal and
$k$-Jacobsthal–Lucas numbers. Then $2J_{k,m+n} = J_{k,m} j_{k,n} + J_{k,n} j_{k,m}$ and
$2j_{k,m+n} = j_{k,m} j_{k,n} + (k^2 + 8) J_{k,m} J_{k,n}$.

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Lemma 2 (`integers-2025-A74-lem-2`). -/
public theorem kJacobsthal_add_formulas (k m n : ℕ) :
    2 * lucasU (kJacobsthalParams k) (m + n) =
        lucasU (kJacobsthalParams k) m * lucasV (kJacobsthalParams k) n +
          lucasU (kJacobsthalParams k) n * lucasV (kJacobsthalParams k) m ∧
      2 * lucasV (kJacobsthalParams k) (m + n) =
        lucasV (kJacobsthalParams k) m * lucasV (kJacobsthalParams k) n +
          ((k : ℤ) ^ 2 + 8) * lucasU (kJacobsthalParams k) m * lucasU (kJacobsthalParams k) n := by
  constructor
  · have h :=
      MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted.two_mul_lucasU_add
        (kJacobsthalParams k) m n
    simpa only [mul_comm (lucasV (kJacobsthalParams k) m)] using h
  · let σ := ((k : ℝ) + Δ[k]) / 2
    have hplus (i : ℕ) : jL[k, i] + Δ[k] * J[k, i] = 2 * σ ^ i :=
      (kJacobsthal_binet_identities k i).1
    have hminus (i : ℕ) : jL[k, i] - Δ[k] * J[k, i] = 2 * ((-2 : ℝ) / σ) ^ i := by
      rw [(kJacobsthal_binet_identities k i).2.1, div_pow (-2 : ℝ) σ, mul_div_assoc]
    have haddPlus : 2 * (jL[k, m + n] + Δ[k] * J[k, m + n]) =
        (jL[k, m] + Δ[k] * J[k, m]) * (jL[k, n] + Δ[k] * J[k, n]) := by
      simp only [hplus, pow_add]
      ring
    have haddMinus : 2 * (jL[k, m + n] - Δ[k] * J[k, m + n]) =
        (jL[k, m] - Δ[k] * J[k, m]) * (jL[k, n] - Δ[k] * J[k, n]) := by
      simp only [hminus, pow_add]
      ring
    have hsq : Δ[k] ^ 2 = (k : ℝ) ^ 2 + 8 := Real.sq_sqrt (by positivity)
    have h : 2 * jL[k, m + n] = jL[k, m] * jL[k, n] + ((k : ℝ) ^ 2 + 8) * J[k, m] * J[k, n] := by
      rw [← hsq]
      linear_combination (haddPlus + haddMinus) / 2
    exact_mod_cast h

end MetaMathlibExt
