/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# The binary switch model of threshold-dependent growth

Fadai and Simpson's continuum model of a population on a hexagonal lattice whose individuals
proliferate into empty neighbouring sites and die at rates that depend on the number `n` of
occupied neighbours. In the mean-field limit the density `C(t) ∈ [0, 1]` has the per-capita
growth rate (1) of the source,
`(1 - C) ∑_{n=0}^{5} γ_n C(5, n) C^n (1 - C)^(5 - n) - γ_6 C^6`, with `γ_n = p_n - 6 d_n / (6 - n)`
for `n ≤ 5` and `γ_6 = d_6`. A *binary switch* at a threshold `M ∈ {0, …, 5}` takes the
proliferation and death rates `r` and `r α` for individuals with at most `M` occupied
neighbours, and `R` and `R β` above the threshold (3); the per-capita growth rate then becomes
the binary switch model (4), a five-parameter family in place of the thirteen rates of (1).

## Main definitions

* `perCapitaRate r R α β M C`: the per-capita growth rate `(1 / C) dC/dt` of the binary switch
  model, equation (4) of the source.

## Main results

* `meanField_eq_perCapitaRate`: the mean-field per-capita growth rate (1) with the switching
  rates (3) is the per-capita growth rate (4).
* `perCapitaRate_no_switch`: without a switch (`r = R`, `α = β`) the per-capita growth rate is
  `r (1 - α - C)` for every threshold, so that `dC/dt = r C (1 - α - C)`: logistic growth with
  growth rate `r (1 - α)` and carrying capacity `1 - α` when `α ≠ 1`, `dC/dt = -r C²` when
  `α = 1`, and no growth when `r = 0`.
* `exists_polynomial_perCapitaRate`: the per-capita growth rate is a polynomial in `C` of degree
  at most six.

## Implementation notes

* The threshold is an element of `Fin 6`, the source's `M ∈ {0, …, 5}`. The rates, the death
  fractions and the density are arbitrary real numbers: the source takes `r, R ≥ 0`,
  `α, β ∈ [0, 1]` and `C ∈ [0, 1]`, and nothing here needs these bounds.
* The indicator `1(M ≤ 4)` of (4) is kept, although for `M = 5` the sum it multiplies is empty.
* The mean-field rate (1) is written out in the statement of `meanField_eq_perCapitaRate`, with
  proliferation and death rates `p n` and `d n` for `n = 0, …, 6`, rather than defined.
* Without a switch the model is the logistic equation `x' = ρ x (1 - x / K)` of
  `MathlibExt.Biology.Dynamics.Logistic`, with `ρ = r (1 - α)` and `K = 1 - α`, whose explicit
  solution `MathlibExt.Biology.Dynamics.Logistic.logistic` then applies.
* Not proved here: the source's analysis of the equilibria in `(0, 1]` (Section 2, Cases 1–3):
  that, except for the parameters for which the per-capita growth rate vanishes identically,
  there are at most three of them, and that the switch gives rise to logistic growth, the weak
  Allee effect, extinction, the strong Allee effect and the hyper-Allee effect. Nor that the rate
  vanishes identically exactly when `r = R = 0`, when `r = 0`, `M = 5` and `β = 0`, or when
  `R = 0`, `M = 0` and `α = 1`, which follows as its coefficients in the basis
  `C^j (1 - C)^(6 - j)`, `j = 0, …, 6`, of the polynomials of degree at most six are those of (4);
  the tests check that it vanishes for these three families.

## References

* N. T. Fadai and M. J. Simpson, *Population dynamics with threshold effects give rise to a
  diverse family of Allee effects*, Bulletin of Mathematical Biology 82(6) (2020), 74,
  https://doi.org/10.1007/s11538-020-00756-5, read in its copy on PubMed Central (PMC7292819):
  Section 2, equations (1)–(5) and the remark before equation (4).
-/

@[expose] public section

namespace Domains.Biology.Ecology.BinarySwitchAllee

open Finset

/-- **Binary switch model.** Let $r$, $R$, $\alpha$, $\beta$ and $C$ be real numbers and
$M \in \{0, \dots, 5\}$ a threshold (in the model, proliferation rates $r, R \ge 0$, death
fractions $\alpha, \beta \in [0, 1]$ and density $C \in [0, 1]$). The per-capita growth rate of
the binary switch model with threshold $M$, proliferation rates $r$ and $R$ and death fractions
$\alpha$ and $\beta$ at $C$, which is $\frac{1}{C}\frac{dC}{dt}$ in the model, is

$$r \sum_{j=0}^{M} \binom{5}{j} C^j (1 - C)^{6-j} \Bigl[1 - \frac{6\alpha}{6-j}\Bigr] +
\mathbf 1(M \le 4)\, R \sum_{j=M+1}^{5} \binom{5}{j} C^j (1 - C)^{6-j}
\Bigl[1 - \frac{6\beta}{6-j}\Bigr] - R \beta C^6,$$

where $\mathbf 1(M \le 4)$ is $1$ for $M \le 4$ and $0$ for $M = 5$.

Source: introduced here, for the binary switch model of N. T. Fadai and M. J. Simpson,
"Population dynamics with threshold effects give rise to a diverse family of Allee effects",
Bulletin of Mathematical Biology 82(6) (2020), 74, https://doi.org/10.1007/s11538-020-00756-5,
Section 2, equations (4) and (5), which is stated there for rates $r, R \ge 0$, death fractions
$\alpha, \beta \in [0, 1]$ and densities $C \in [0, 1]$. -/
noncomputable def perCapitaRate (r R α β : ℝ) (M : Fin 6) (C : ℝ) : ℝ :=
  r * ∑ j ∈ range ((M : ℕ) + 1),
      (Nat.choose 5 j : ℝ) * C ^ j * (1 - C) ^ (6 - j) * (1 - 6 * α / (6 - j)) +
    (if (M : ℕ) ≤ 4 then 1 else 0) * R * ∑ j ∈ Icc ((M : ℕ) + 1) 5,
      (Nat.choose 5 j : ℝ) * C ^ j * (1 - C) ^ (6 - j) * (1 - 6 * β / (6 - j)) -
    R * β * C ^ 6

-- The second sum of `perCapitaRate` over a range starting at `0`, for computation.
private theorem perCapitaRate_eq_range (r R α β : ℝ) (M : Fin 6) (C : ℝ) :
    perCapitaRate r R α β M C =
      r * ∑ j ∈ range ((M : ℕ) + 1),
        (Nat.choose 5 j : ℝ) * C ^ j * (1 - C) ^ (6 - j) * (1 - 6 * α / (6 - j)) +
      (if (M : ℕ) ≤ 4 then 1 else 0) * R * ∑ k ∈ range (5 + 1 - ((M : ℕ) + 1)),
        (Nat.choose 5 ((M : ℕ) + 1 + k) : ℝ) * C ^ ((M : ℕ) + 1 + k) *
          (1 - C) ^ (6 - ((M : ℕ) + 1 + k)) *
            (1 - 6 * β / (6 - (((M : ℕ) + 1 + k : ℕ) : ℝ))) -
      R * β * C ^ 6 := by
  rw [perCapitaRate, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]

/-- **Binary switch model as a mean-field lattice model.** Let $r$, $R$, $\alpha$, $\beta$ and
$C$ be real numbers, $M \in \{0, \dots, 5\}$ a threshold, and $p_n$ and $d_n$ real numbers for
$n = 0, \dots, 6$ (in the model, the proliferation and death rates of individuals with $n$
occupied neighbours). Let the mean-field per-capita growth rate at $C$ be
$(1 - C) \sum_{n=0}^{5} \gamma_n \binom{5}{n} C^n (1 - C)^{5-n} - \gamma_6 C^6$, where
$\gamma_n = p_n - \frac{6 d_n}{6 - n}$ for $n \le 5$ and $\gamma_6 = d_6$. If $p_n = r$ and
$d_n = r\alpha$ for $n \le M$, and $p_n = R$ and $d_n = R\beta$ for $M < n \le 6$, then this
rate is the per-capita growth rate of the binary switch model with threshold $M$, proliferation
rates $r$ and $R$ and death fractions $\alpha$ and $\beta$ at $C$.

Source: N. T. Fadai and M. J. Simpson, "Population dynamics with threshold effects give rise to a
diverse family of Allee effects", Bulletin of Mathematical Biology 82(6) (2020), 74,
https://doi.org/10.1007/s11538-020-00756-5, Section 2, equations (1)–(4), which obtain (4) by
substituting (3) into (1). -/
theorem meanField_eq_perCapitaRate (r R α β : ℝ) (M : Fin 6) (C : ℝ) (p d : ℕ → ℝ)
    (hp : ∀ n ≤ 6, p n = if n ≤ (M : ℕ) then r else R)
    (hd : ∀ n ≤ 6, d n = if n ≤ (M : ℕ) then r * α else R * β) :
    (1 - C) * ∑ n ∈ range 6,
        (p n - 6 * d n / (6 - n)) * (Nat.choose 5 n : ℝ) * C ^ n * (1 - C) ^ (5 - n) -
      d 6 * C ^ 6 = perCapitaRate r R α β M C := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [hp 0 (by norm_num), hp 1 (by norm_num), hp 2 (by norm_num), hp 3 (by norm_num),
    hp 4 (by norm_num), hp 5 (by norm_num), hd 0 (by norm_num), hd 1 (by norm_num),
    hd 2 (by norm_num), hd 3 (by norm_num), hd 4 (by norm_num), hd 5 (by norm_num),
    hd 6 (by norm_num), perCapitaRate_eq_range]
  fin_cases M <;>
    simp [Finset.sum_range_succ, Nat.choose] <;>
    ring

/-- **Logistic growth without a switch.** For all real numbers $r$, $\alpha$ and $C$ and every
threshold $M$, the per-capita growth rate of the binary switch model with proliferation rates
$r = R$ and death fractions $\alpha = \beta$ at $C$ is $r(1 - \alpha - C)$, so that $C$ times
it, which is $\frac{dC}{dt}$ in the model, is $rC(1 - \alpha - C)$. For $\alpha \ne 1$ this is
$r(1 - \alpha)\, C \bigl(1 - \frac{C}{1 - \alpha}\bigr)$, the right-hand side of the logistic
equation with growth rate $r(1 - \alpha)$ and carrying capacity $1 - \alpha$; for $\alpha = 1$
it is $-rC^2$; and for $r = 0$ the per-capita growth rate is $0$.

Source: N. T. Fadai and M. J. Simpson, "Population dynamics with threshold effects give rise to a
diverse family of Allee effects", Bulletin of Mathematical Biology 82(6) (2020), 74,
https://doi.org/10.1007/s11538-020-00756-5, Section 2, before equation (4).

Source's version: the source states that the model relaxes to the classical logistic growth
model for any choice of $M$ by setting $r = R$ and $\alpha = \beta$; the formula, and its forms
for $\alpha \ne 1$, for $\alpha = 1$ and for $r = 0$, are derived here. -/
theorem perCapitaRate_no_switch (r α : ℝ) (M : Fin 6) (C : ℝ) :
    perCapitaRate r r α α M C = r * (1 - α - C) ∧
      C * perCapitaRate r r α α M C = r * C * (1 - α - C) ∧
      (α ≠ 1 → C * perCapitaRate r r α α M C = r * (1 - α) * C * (1 - C / (1 - α))) ∧
      (α = 1 → C * perCapitaRate r r α α M C = -r * C ^ 2) ∧
      (r = 0 → perCapitaRate r r α α M C = 0) := by
  have h : perCapitaRate r r α α M C = r * (1 - α - C) := by
    rw [perCapitaRate_eq_range]
    fin_cases M <;>
      simp [Finset.sum_range_succ, Nat.choose] <;>
      ring
  refine ⟨h, by rw [h]; ring, fun hα => ?_, fun hα => by rw [h, hα]; ring,
    fun hr => by rw [h, hr]; ring⟩
  have : (1 - α) ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  rw [h]
  field_simp

/-- **Polynomial per-capita growth rate.** For all real numbers $r$, $R$, $\alpha$ and $\beta$
and every threshold $M$, the per-capita growth rate of the binary switch model with threshold $M$,
proliferation rates $r$ and $R$ and death fractions $\alpha$ and $\beta$ is, as a function of the
real number $C$, a polynomial of degree at most six.

Source: N. T. Fadai and M. J. Simpson, "Population dynamics with threshold effects give rise to a
diverse family of Allee effects", Bulletin of Mathematical Biology 82(6) (2020), 74,
https://doi.org/10.1007/s11538-020-00756-5, Section 2, before Case 1.

Source's version: the source calls the right-hand side of (4) a sixth-degree polynomial; the
degree is bounded by six, as it is lower for some parameters. -/
theorem exists_polynomial_perCapitaRate (r R α β : ℝ) (M : Fin 6) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ 6 ∧ ∀ C, perCapitaRate r R α β M C = q.eval C := by
  open Polynomial in
  let t : ℝ → ℕ → Polynomial ℝ := fun c j => C c * X ^ j * (1 - X) ^ (6 - j)
  have ht : ∀ (c : ℝ) (j : ℕ), j ≤ 6 → (t c j).natDegree ≤ 6 := by
    intro c j hj
    have h1 : ((1 : Polynomial ℝ) - X).natDegree ≤ 1 := by compute_degree
    calc (t c j).natDegree ≤ (C c * X ^ j).natDegree +
          (((1 : Polynomial ℝ) - X) ^ (6 - j)).natDegree :=
          natDegree_mul_le
      _ ≤ j + (6 - j) * 1 := by
          gcongr
          · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
          · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ h1)
      _ = 6 := by omega
  refine ⟨C r * ∑ j ∈ range ((M : ℕ) + 1), t ((Nat.choose 5 j : ℝ) * (1 - 6 * α / (6 - j))) j +
      C ((if (M : ℕ) ≤ 4 then 1 else 0) * R) *
        ∑ j ∈ Icc ((M : ℕ) + 1) 5, t ((Nat.choose 5 j : ℝ) * (1 - 6 * β / (6 - j))) j -
      C (R * β) * X ^ 6, ?_, ?_⟩
  · have hM : (M : ℕ) ≤ 5 := Nat.lt_succ_iff.mp M.isLt
    refine (natDegree_sub_le _ _).trans
      (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun j hj => ?_)
      exact ht _ _ (by simp at hj; omega)
    · refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun j hj => ?_)
      exact ht _ _ (by simp at hj; omega)
    · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  · intro x
    simp only [perCapitaRate, t, eval_sub, eval_add, eval_mul, eval_C, eval_finsetSum, eval_pow,
      eval_X, eval_one]
    have h1 : ∀ (a : ℝ) (j : ℕ), (Nat.choose 5 j : ℝ) * x ^ j * (1 - x) ^ (6 - j) *
        (1 - 6 * a / (6 - j)) = (Nat.choose 5 j : ℝ) * (1 - 6 * a / (6 - j)) * x ^ j *
          (1 - x) ^ (6 - j) := by intros; ring
    simp only [h1]

end Domains.Biology.Ecology.BinarySwitchAllee
