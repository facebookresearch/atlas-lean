/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import MathlibExt.Analysis.Numerical.LinearMultistepData
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Linear multistep methods

For $k \ge 1$, the two real coefficient lists of a linear $k$-step method give the recurrence
on an equally spaced mesh, the explicit/implicit classification, and the two characteristic
polynomials. The newest iterate can be isolated by division in the explicit case; in the implicit
case the recurrence is a relation, not an assertion of existence or uniqueness.

## References

* Endre Süli, *Numerical Solution of Ordinary Differential Equations*, Mathematical Institute,
  University of Oxford, lecture notes, 2 March 2022, §3, equation (37) and Example 3,
  and §3.2 (characteristic polynomials). <https://people.maths.ox.ac.uk/suli/nsodes.pdf>
-/

@[expose] public section

namespace MathlibExt.Analysis.Numerical

open scoped BigOperators

/-- **Linear multistep method.** Let $k \ge 1$ and let $\alpha_j,\beta_j \in \mathbb R$
for $0 \le j \le k$, with $\alpha_k \ne 0$ and $\alpha_0,\beta_0$ not both zero.
The method is explicit if $\beta_k = 0$ and implicit otherwise. Its first and second characteristic
polynomials are $\rho(z)=\sum_{j=0}^k\alpha_j z^j$ and $\sigma(z)=\sum_{j=0}^k\beta_j z^j$.

For the scalar equation $y'=f(x,y)$, the trace predicate on $[x_0,X]$ requires $x_0 \le X$,
$h>0$, agreement with all $k$ prescribed starting values (including the initial value at $x_0$),
and $\sum_{j=0}^k \alpha_j y_{n+j} = h\sum_{j=0}^k \beta_j f(x_{n+j}, y_{n+j})$ at every
window with $x_{n+k} \le X$, using $x_i = x_0+ih$. If no full window fits, only the interval,
step-size and starting-value conditions remain. No equation is imposed beyond the cutoff, and
neither smoothness of $f$ nor solvability of the implicit equation is assumed.

For $k=1$ and $\alpha=(-1,1)$, the lists $\beta=(1,0)$, $(0,1)$ and $(1/2,1/2)$ give explicit
Euler, implicit Euler and trapezium, respectively. See Endre Süli, *Numerical Solution of Ordinary
Differential Equations*, 2 March 2022, §3, equation (37) and Example 3(a–b), and §3.2. -/
noncomputable def linearMultistepMethod (k : ℕ) (_hk : 0 < k) (α β : Fin (k + 1) → ℝ)
    (_hα : α (Fin.last k) ≠ 0) (_h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0) : LinearMultistepData k where
  IsExplicit := β (Fin.last k) = 0
  rho := Polynomial.ofFn (k + 1) α
  sigma := Polynomial.ofFn (k + 1) β
  IsTrace f x₀ X h start y := x₀ ≤ X ∧ 0 < h ∧ (∀ i : Fin k, y i.val = start i) ∧
    ∀ n : ℕ, x₀ + ((n + k : ℕ) : ℝ) * h ≤ X →
      (∑ j, α j * y (n + j.val)) = h * ∑ j, β j * f (x₀ + ((n + j.val : ℕ) : ℝ) * h) (y (n + j.val))

namespace LinearMultistepData

variable {k : ℕ} {hk : 0 < k} {α β : Fin (k + 1) → ℝ}
  {hα : α (Fin.last k) ≠ 0} {h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0}

/-- **Explicitness criterion.** The linear multistep method from admissible coefficients is
explicit exactly when the last right-hand coefficient $\beta_k$ vanishes. -/
theorem isExplicit_iff : (linearMultistepMethod k hk α β hα h₀).IsExplicit ↔
    β (Fin.last k) = 0 := Iff.rfl

/-- **First characteristic coefficients.** The coefficient at index $i$ is $\alpha_i$ for
$i \le k$, and zero above $k$. -/
theorem coeff_rho (i : ℕ) : (linearMultistepMethod k hk α β hα h₀).rho.coeff i =
    if hi : i < k + 1 then α ⟨i, hi⟩ else 0 := by
  change (Polynomial.ofFn (k + 1) α).coeff i = _
  split_ifs with hi
  · exact Polynomial.ofFn_coeff_eq_val_of_lt α hi
  · exact Polynomial.ofFn_coeff_eq_zero_of_ge α (Nat.le_of_not_gt hi)

/-- **Second characteristic coefficients.** The coefficient at index $i$ is $\beta_i$ for
$i \le k$, and zero above $k$. -/
theorem coeff_sigma (i : ℕ) : (linearMultistepMethod k hk α β hα h₀).sigma.coeff i =
    if hi : i < k + 1 then β ⟨i, hi⟩ else 0 := by
  change (Polynomial.ofFn (k + 1) β).coeff i = _
  split_ifs with hi
  · exact Polynomial.ofFn_coeff_eq_val_of_lt β hi
  · exact Polynomial.ofFn_coeff_eq_zero_of_ge β (Nat.le_of_not_gt hi)

/-- The second characteristic polynomial of the method, evaluated at `1`, equals
 the sum of its right-hand coefficients. This is the normalizing weight sum for its
 one-leg twin. -/
theorem sigma_eval_one : (linearMultistepMethod k hk α β hα h₀).sigma.eval 1 = ∑ j, β j := by
  change (Polynomial.ofFn (k + 1) β).eval 1 = _
  rw [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial, one_pow, mul_one]

variable {f : ℝ → ℝ → ℝ} {x₀ X h : ℝ} {start : Fin k → ℝ} {y : ℕ → ℝ}

/-- **Trace with the newest terms separated.** A trace has a nonempty interval, positive
step size and the prescribed starting values. In each window ending at a point at or before $X$,
$\alpha_k y_{n+k}$ equals $h$ times the right-hand sum (with its last summand separated),
minus the left-hand sum over the $k$ earlier entries. -/
theorem isTrace_iff : (linearMultistepMethod k hk α β hα h₀).IsTrace f x₀ X h start y ↔
    x₀ ≤ X ∧ 0 < h ∧ (∀ i : Fin k, y i.val = start i) ∧
      ∀ n : ℕ, x₀ + ((n + k : ℕ) : ℝ) * h ≤ X →
        α (Fin.last k) * y (n + k) =
          h * ((∑ j : Fin k, β j.castSucc * f (x₀ + ((n + j.val : ℕ) : ℝ) * h) (y (n + j.val))) +
            β (Fin.last k) * f (x₀ + ((n + k : ℕ) : ℝ) * h) (y (n + k))) -
          ∑ j : Fin k, α j.castSucc * y (n + j.val) := by
  unfold linearMultistepMethod
  simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, eq_sub_iff_add_eq']

/-- **Explicit update.** If a trace uses a method with $\beta_k=0$, then for each window whose
last point is at or before $X$, its newest value is obtained by subtracting the earlier left-hand
sum from $h$ times the earlier right-hand sum and dividing by $\alpha_k$. -/
theorem explicit_update (hy : (linearMultistepMethod k hk α β hα h₀).IsTrace f x₀ X h start y)
    (hex : (linearMultistepMethod k hk α β hα h₀).IsExplicit)
    (n : ℕ) (hn : x₀ + ((n + k : ℕ) : ℝ) * h ≤ X) :
    y (n + k) =
      (h * (∑ j : Fin k, β j.castSucc * f (x₀ + ((n + j.val : ℕ) : ℝ) * h) (y (n + j.val))) -
        ∑ j : Fin k, α j.castSucc * y (n + j.val)) / α (Fin.last k) := by
  apply (eq_div_iff hα).2
  rw [mul_comm (y (n + k))]
  simpa only [isExplicit_iff.mp hex, zero_mul, add_zero] using (isTrace_iff.mp hy).2.2.2 n hn

end LinearMultistepData
end MathlibExt.Analysis.Numerical
