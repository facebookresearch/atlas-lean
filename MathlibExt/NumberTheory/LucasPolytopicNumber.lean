/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Lucas-polytopic numbers

This file formalizes the definitions in Orozco López,
*Simplicial d-Polytopic Numbers Defined on Lucas Sequences*:
<https://cs.uwaterloo.ca/journals/JIS/VOL28/Orozco/oroz2.tex>.

## References

* Ronald Orozco López, *Simplicial d-Polytopic Numbers Defined on Lucas Sequences*,
  Journal of Integer Sequences 28 (2025), Article 25.5.6, pp. 1–19, §2 (Lucas factorials).
* The factorial successor law was previously `factorial_succ` in
  `MathlibExt.NumberTheory.LucasnomialSum` and `MathlibExt.NumberTheory.LucasTetrahedralRecurrence`.
* The column-two formula was previously `lucasnomial_succ_two` in
  `MathlibExt.NumberTheory.LucasnomialSum`.
-/

@[expose] public section

open scoped BigOperators

namespace MetaMathlibExt

/-- **Lucas brackets for arbitrary real parameters.** For real numbers $s$ and $t$, this is the
sequence of real numbers $a_0, a_1, a_2, \dots$ defined by $a_0 = 0$, $a_1 = 1$ and
$a_{n+2} = s a_{n+1} + t a_n$ for every natural number $n$.

No condition is imposed on $s$ and $t$. -/
def lucasBracketAux (s t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => s * lucasBracketAux s t (n + 1) + t * lucasBracketAux s t n

/-- **Initial values and recurrence of the auxiliary Lucas brackets.** For arbitrary real
parameters $s$ and $t$, the sequence starts at $0,1$ and each next term is $s$ times the
preceding term plus $t$ times the term before it. -/
theorem lucasBracketAux_recurrence (s t : ℝ) :
    lucasBracketAux s t 0 = 0 ∧ lucasBracketAux s t 1 = 1 ∧
      ∀ n : ℕ, lucasBracketAux s t (n + 2) =
        s * lucasBracketAux s t (n + 1) + t * lucasBracketAux s t n :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- **Nondegenerate Lucas parameters.** For real numbers $s$ and $t$, let $\{n\}_{s,t}$ be the
sequence of real numbers with $\{0\}_{s,t} = 0$, $\{1\}_{s,t} = 1$ and
$\{n+2\}_{s,t} = s\{n+1\}_{s,t} + t\{n\}_{s,t}$ for every natural number $n$. Nondegenerate
Lucas parameters are a pair of real numbers $(s, t)$ with $s \ne 0$, $t \ne 0$ and
$\{n\}_{s,t} \ne 0$ for every natural number $n \ne 0$.

The last condition ensures that the $s,t$-factorials are nonzero, so quotients of them never
divide by zero. -/
structure LucasParameters where
  /-- The coefficient of `{n + 1}ₛₜ` in the Lucas bracket recurrence. -/
  s : ℝ
  /-- The coefficient of `{n}ₛₜ` in the Lucas bracket recurrence. -/
  t : ℝ
  s_ne_zero : s ≠ 0
  t_ne_zero : t ≠ 0
  bracket_ne_zero : ∀ n, n ≠ 0 → lucasBracketAux s t n ≠ 0

/-- **Lucas brackets.** For nondegenerate Lucas parameters $(s, t)$, the Lucas brackets are the
real numbers $\{n\}_{s,t}$, for natural numbers $n$, defined by $\{0\}_{s,t} = 0$,
$\{1\}_{s,t} = 1$ and $\{n+2\}_{s,t} = s\{n+1\}_{s,t} + t\{n\}_{s,t}$ for every natural
number $n$. -/
def lucasBracket (P : LucasParameters) : ℕ → ℝ
  | n => lucasBracketAux P.s P.t n

/-- **Initial Lucas brackets.** For nondegenerate Lucas parameters, the brackets at indices
$0$ and $1$ are $0$ and $1$, respectively. -/
theorem lucasBracket_zero_one (P : LucasParameters) :
    lucasBracket P 0 = 0 ∧ lucasBracket P 1 = 1 :=
  ⟨(lucasBracketAux_recurrence P.s P.t).1, (lucasBracketAux_recurrence P.s P.t).2.1⟩

/-- **Lucas bracket recurrence.** For nondegenerate Lucas parameters $(s,t)$ and every natural
number $n$, $\{n+2\}_{s,t}=s\{n+1\}_{s,t}+t\{n\}_{s,t}$. -/
theorem lucasBracket_add_two (P : LucasParameters) (n : ℕ) :
    lucasBracket P (n + 2) = P.s * lucasBracket P (n + 1) + P.t * lucasBracket P n := rfl

theorem lucasBracket_ne_zero (P : LucasParameters) {n : ℕ} (hn : n ≠ 0) :
    lucasBracket P n ≠ 0 :=
  P.bracket_ne_zero n hn

/-- **Factorial of Lucas brackets.** For nondegenerate Lucas parameters $(s, t)$, write
$\{k\}_{s,t}$ for the $k$-th Lucas bracket. For a natural number $n$, the $s,t$-factorial is the
real number $\{n\}_{s,t}! = \prod_{k=1}^{n} \{k\}_{s,t}$, the product of
$\{1\}_{s,t}, \dots, \{n\}_{s,t}$; for $n = 0$ it is the empty product $1$. -/
def lucasFactorial (P : LucasParameters) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, lucasBracket P (k + 1)

/-- **Lucas factorial at zero.** For nondegenerate Lucas parameters $(s,t)$,
$\{0\}_{s,t}! = 1$. -/
@[simp]
theorem lucasFactorial_zero (P : LucasParameters) : lucasFactorial P 0 = 1 :=
  Finset.prod_empty

/-- **Lucas factorial at a successor.** For nondegenerate Lucas parameters $(s,t)$ and every
natural number $n$, $\{n+1\}_{s,t}! = \{n\}_{s,t}!\,\{n+1\}_{s,t}$. -/
theorem lucasFactorial_succ (P : LucasParameters) (n : ℕ) :
    lucasFactorial P (n + 1) = lucasFactorial P n * lucasBracket P (n + 1) :=
  Finset.prod_range_succ _ _

theorem lucasFactorial_ne_zero (P : LucasParameters) (n : ℕ) :
    lucasFactorial P n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  exact lucasBracket_ne_zero P (Nat.succ_ne_zero k)

/-- **Lucasnomial coefficients.** Let $(s, t)$ be nondegenerate Lucas parameters and write
$\{m\}_{s,t}!$ for the $s,t$-factorial of a natural number $m$. For natural numbers $n$ and
$k$, the Lucasnomial coefficient is the real number
$$\binom{n}{k}_{s,t} = \frac{\{n\}_{s,t}!}{\{k\}_{s,t}! \{n-k\}_{s,t}!}$$
when $k \le n$, and $\binom{n}{k}_{s,t} = 0$ when $k > n$. -/
noncomputable def lucasnomial (P : LucasParameters) (n k : ℕ) : ℝ :=
  if k ≤ n then lucasFactorial P n / (lucasFactorial P k * lucasFactorial P (n - k)) else 0

/-- **Lucasnomial quotient in range.** For nondegenerate Lucas parameters and $k\le n$, the
Lucasnomial coefficient is the $n$-th Lucas factorial divided by the product of the $k$-th
and $(n-k)$-th Lucas factorials. -/
theorem lucasnomial_of_le (P : LucasParameters) {n k : ℕ} (h : k ≤ n) :
    lucasnomial P n k = lucasFactorial P n / (lucasFactorial P k * lucasFactorial P (n - k)) :=
  ite_eq_left h

@[simp]
theorem lucasnomial_eq_zero_of_lt (P : LucasParameters) {n k : ℕ} (h : n < k) :
    lucasnomial P n k = 0 := by
  simp [lucasnomial, Nat.not_le.mpr h]

/-- **Lucasnomial coefficients in column two.** For nondegenerate Lucas parameters
$(s,t)$ and every natural number $n$, the coefficient $\binom{n+1}{2}_{s,t}$ is
$\{n+1\}_{s,t}\{n\}_{s,t}/\{2\}_{s,t}$. -/
theorem lucasnomial_succ_two (P : LucasParameters) (n : ℕ) :
    lucasnomial P (n + 1) 2 = lucasBracket P (n + 1) * lucasBracket P n / lucasBracket P 2 := by
  cases n with
  | zero =>
    rw [lucasnomial_eq_zero_of_lt P (by decide : 1 < 2), (lucasBracket_zero_one P).1,
      mul_zero, zero_div]
  | succ n =>
    have hf : lucasFactorial P 2 = lucasBracket P 2 := by
      rw [lucasFactorial_succ P 1, lucasFactorial_succ P 0, lucasFactorial_zero,
        (lucasBracket_zero_one P).2, mul_one, one_mul]
    rw [lucasnomial_of_le P (by omega : 2 ≤ n + 1 + 1), show n + 1 + 1 - 2 = n by omega,
      lucasFactorial_succ P (n + 1), lucasFactorial_succ P n, hf]
    field_simp [lucasFactorial_ne_zero P n, lucasBracket_ne_zero P (by decide : 2 ≠ 0)]

/-- **Simplicial Lucas-polytopic numbers.** For nondegenerate Lucas parameters $(s, t)$ and
natural numbers $n$ and $d$, the $n$-th simplicial $d$-Lucas-polytopic number is the
Lucasnomial coefficient $\binom{n+d-1}{d}_{s,t}$, where $n + d - 1$ is read as $0$ when
$n = d = 0$. -/
noncomputable def lucasPolytopicNumber (P : LucasParameters) (n d : ℕ) : ℝ :=
  lucasnomial P (n + d - 1) d

/-- **Successor index for Lucas-polytopic numbers.** For nondegenerate Lucas parameters, the
$(n+1)$-st simplicial $d$-Lucas-polytopic number is the Lucasnomial coefficient at $(n+d,d)$. -/
theorem lucasPolytopicNumber_succ (P : LucasParameters) (n d : ℕ) :
    lucasPolytopicNumber P (n + 1) d = lucasnomial P (n + d) d := by
  rw [lucasPolytopicNumber, show n + 1 + d - 1 = n + d by omega]

/-- **Lucas triangular numbers.** For nondegenerate Lucas parameters $(s, t)$ and a natural
number $n$, the $n$-th Lucas triangular number is the Lucasnomial coefficient
$\binom{n+1}{2}_{s,t}$. -/
noncomputable def lucasTriangularNumber (P : LucasParameters) (n : ℕ) : ℝ :=
  lucasnomial P (n + 1) 2

/-- **Lucas tetrahedral numbers.** For nondegenerate Lucas parameters $(s, t)$ and a natural
number $n$, the $n$-th Lucas tetrahedral number is the Lucasnomial coefficient
$\binom{n+2}{3}_{s,t}$. -/
noncomputable def lucasTetrahedralNumber (P : LucasParameters) (n : ℕ) : ℝ :=
  lucasnomial P (n + 2) 3

/-- **Lucas pentachoron numbers.** For nondegenerate Lucas parameters $(s, t)$ and a natural
number $n$, the $n$-th Lucas pentachoron number is the Lucasnomial coefficient
$\binom{n+3}{4}_{s,t}$. -/
noncomputable def lucasPentachoronNumber (P : LucasParameters) (n : ℕ) : ℝ :=
  lucasnomial P (n + 3) 4

/-- **Lucas hexateron numbers.** For nondegenerate Lucas parameters $(s, t)$ and a natural
number $n$, the $n$-th Lucas hexateron number is the Lucasnomial coefficient
$\binom{n+4}{5}_{s,t}$. -/
noncomputable def lucasHexateronNumber (P : LucasParameters) (n : ℕ) : ℝ :=
  lucasnomial P (n + 4) 5

end MetaMathlibExt
