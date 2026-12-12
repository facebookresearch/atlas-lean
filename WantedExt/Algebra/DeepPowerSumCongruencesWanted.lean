/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.DividedPowers.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import MathlibExt.Algebra.DeepPowerSumCongruences
public import MathlibExt.Algebra.DeepPowerSumCongruences.ArtinHasse
public import MathlibExt.Algebra.DeepPowerSumCongruences.DividedPowerIdeal
public import MathlibExt.Algebra.DeepPowerSumCongruences.DividedPowerSpan
public import MathlibExt.Algebra.DeepPowerSumCongruences.DVRMaximalIdeal
public import MathlibExt.Algebra.DeepPowerSumCongruences.DVRMaximalIdealPow
public import MathlibExt.Algebra.DeepPowerSumCongruences.Moebius
public import MathlibExt.Algebra.DeepPowerSumCongruences.PadicInt
public import MathlibExt.Algebra.DeepPowerSumCongruences.PEquivClass
public import MathlibExt.Algebra.DeepPowerSumCongruences.PEquivClassDisjointProduct
public import MathlibExt.Algebra.DeepPowerSumCongruences.PartitionIntegrality
public import MathlibExt.Algebra.DeepPowerSumCongruences.PartitionProduct
public import MathlibExt.Algebra.DeepPowerSumCongruences.PowerSumExp

/-!
# Elementary symmetric functions and deep power-sum congruences

Statements from Samuele Anni, Alexandru Ghitza and Anna Medvedovsky, *Elementary Symmetric
Functions and Deep Power-Sum Congruences*, INTEGERS 24 (2024), Article A46 (arXiv `2207.07108`,
TeX source read).

Conventions. A torsion-free `ℤ_(p)`-algebra `A` is a commutative ring with `IsAddTorsionFree A` in
which every natural number prime to `p` is a unit. An ideal `𝔞` is a *divided-power ideal* when
`a ^ k / k! ∈ 𝔞` for every `a ∈ 𝔞` and `k ≥ 1`; stated division-free as `IsDividedPowerIdeal`.
"`x ≡ y mod n𝔞`" is `∃ c ∈ 𝔞, x - y = n * c`. For a monic `P ∈ A[X]`, `polyElemSymm P n` is the
paper's `e_n(P)` and `polyPowerSum P n` its `p_n(P)`, defined through Newton's identities with
`p_0(P) = deg P`, as in the paper's Notation of Section 3.2. Symmetric functions are taken in
finitely many variables (`MvPolynomial σ ℚ`, `σ` finite), which loses nothing for identities
between them.

Proposition 3, `pow_mem_prime_pow_padicValNat_factorial_iff`, Kummer's theorem for multinomial
coefficients, `padicValNat_multinomial_eq_sum_carries`, and Corollary 24,
`padicValNat_sum_le_add_padicValNat_multinomial`, are proved in
`MathlibExt.Algebra.DeepPowerSumCongruences`.

The $p$-splitting relation `IsPSplitting`, the $p$-equivalence classes `pEquivClass` and their class
sums `pEquivClassSum` used below are defined in
`MathlibExt.Algebra.DeepPowerSumCongruences.PEquivClass`, which also proves that the signs in a
class sum are constant for odd $p$ (`pEquivClassSum_eq_neg_one_pow_smul`).
-/

open Polynomial

namespace MetaMathlibExt

@[expose] public section

/-- **The zero ideal is a divided-power ideal.** In every commutative ring, the zero ideal is a
divided-power ideal.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 2.2 (the definition). -/
theorem isDividedPowerIdeal_bot {A : Type*} [CommRing A] : IsDividedPowerIdeal (⊥ : Ideal A) := by
  intro a ha k hk
  rw [Ideal.mem_bot] at ha
  refine ⟨0, Ideal.zero_mem _, ?_⟩
  rw [ha, zero_pow (Nat.one_le_iff_ne_zero.mp hk), mul_zero]

/-- **Ideals with divided powers are divided-power ideals.** Let $I$ be an ideal of a commutative
ring $A$. If $I$ carries a divided-power structure $(\gamma_k)_{k \ge 0}$ in the usual sense, then
$I$ is a divided-power ideal: for every $a \in I$ and every $k \ge 1$ there is $c \in I$ with
$a^k = k!\, c$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 2.2 (the maps `γ_k(a) = a ^ k / k!`). -/
theorem DividedPowers.isDividedPowerIdeal {A : Type*} [CommRing A] {I : Ideal A}
    (hI : DividedPowers I) : IsDividedPowerIdeal I := by
  intro a ha k hk
  exact ⟨hI.dpow k a, hI.dpow_mem (Nat.one_le_iff_ne_zero.mp hk) ha,
    (hI.factorial_mul_dpow_eq_pow ha).symm⟩

/-- **Elementary symmetric functions of a polynomial.** Let $P$ be a polynomial of degree $d$ over
a commutative ring, with $d = 0$ for $P = 0$. For a natural number $n$, $e_n(P)$ is $(-1)^n$ times
the coefficient of $X^{d - n}$ in $P$ if $n \le d$, and $0$ if $n > d$. In particular
$e_0(P) = 1$ when $P$ is monic.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 3.2, Notation. -/
noncomputable def polyElemSymm {A : Type*} [CommRing A] (P : A[X]) (n : ℕ) : A :=
  if n ≤ P.natDegree then (-1) ^ n * P.coeff (P.natDegree - n) else 0

/-- **The zeroth elementary symmetric function of a monic polynomial.** For every monic
polynomial $P$ over a commutative ring, $e_0(P) = 1$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 3.2, Notation. -/
theorem polyElemSymm_zero {A : Type*} [CommRing A] {P : A[X]} (hP : P.Monic) :
    polyElemSymm P 0 = 1 := by
  simp [polyElemSymm, hP.coeff_natDegree]

/-- **Elementary symmetric functions vanish above the degree.** Let $P$ be a polynomial of degree
$d$ over a commutative ring, with $d = 0$ for $P = 0$. Then $e_n(P) = 0$ for every $n > d$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 3.2, Notation. -/
theorem polyElemSymm_of_natDegree_lt {A : Type*} [CommRing A] {P : A[X]} {n : ℕ}
    (h : P.natDegree < n) : polyElemSymm P n = 0 := by
  simp [polyElemSymm, Nat.not_le.mpr h]

-- The list `[p_0, …, p_n]` of the first power sums of a polynomial, built by Newton's identities
-- from the list for `n - 1`; `polyPowerSum` reads its last entry.
noncomputable def polyPowerSumList {A : Type*} [CommRing A] (P : A[X]) : ℕ → List A
  | 0 => [(P.natDegree : A)]
  | n + 1 => polyPowerSumList P n ++
      [(-1) ^ n * ((n + 1 : ℕ) : A) * polyElemSymm P (n + 1) +
        ∑ i : Fin n, (-1) ^ (i : ℕ) * polyElemSymm P (i + 1) *
          (polyPowerSumList P n).getD (n - i) 0]

/-- **Power sums of a polynomial.** For a polynomial $P$ over a commutative ring $A$, with
elementary symmetric functions $e_i = e_i(P)$, the power sums $p_n = p_n(P) \in A$ are defined
recursively: $p_0$ is the degree of $P$ as a natural number ($0$ for $P = 0$), and for
$n \ge 1$ Newton's identity holds:

$$p_n = \sum_{i=1}^{n-1} (-1)^{i-1} e_i\, p_{n-i} + (-1)^{n-1} n\, e_n.$$

If $P$ is monic and $P = (X - \alpha_1) \cdots (X - \alpha_d)$, then
$p_n = \alpha_1^n + \cdots + \alpha_d^n$ for every $n$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Sections 2.1 and 3.2 (Newton's identities,
Macdonald I.2.11'). -/
noncomputable def polyPowerSum {A : Type*} [CommRing A] (P : A[X]) (n : ℕ) : A :=
  (polyPowerSumList P n).getD n 0

-- The list of power sums `[p_0, …, p_n]` has `n + 1` entries.
theorem polyPowerSumList_length {A : Type*} [CommRing A] (P : A[X]) (n : ℕ) :
    (polyPowerSumList P n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [polyPowerSumList, List.length_append, ih]
    rfl

-- Extending the list of power sums keeps its earlier entries.
theorem polyPowerSumList_getD_succ {A : Type*} [CommRing A] (P : A[X]) (n k : ℕ) (hk : k ≤ n) :
    (polyPowerSumList P (n + 1)).getD k 0 = (polyPowerSumList P n).getD k 0 := by
  rw [polyPowerSumList]
  exact List.getD_append _ _ _ _ ((polyPowerSumList_length P n).symm ▸ Nat.lt_succ_of_le hk)

-- Each entry of the list of power sums is the corresponding power sum.
theorem polyPowerSumList_getD {A : Type*} [CommRing A] (P : A[X]) (n : ℕ) :
    ∀ k, k ≤ n → (polyPowerSumList P n).getD k 0 = polyPowerSum P k := by
  induction n with
  | zero =>
    intro k hk
    rw [Nat.le_zero.mp hk]
    rfl
  | succ n ih =>
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with h | h
    · rw [polyPowerSumList_getD_succ P n k (Nat.lt_succ_iff.mp h)]
      exact ih k (Nat.lt_succ_iff.mp h)
    · rw [h]
      rfl

/-- **The zeroth power sum of a polynomial is its degree.** For every polynomial $P$ over a
commutative ring $A$, the power sum $p_0(P)$ equals the degree of $P$ as a natural number
(taken to be $0$ for $P = 0$), viewed as an element of $A$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 3.2, Notation. -/
theorem polyPowerSum_zero {A : Type*} [CommRing A] (P : A[X]) :
    polyPowerSum P 0 = P.natDegree :=
  rfl

/-- **Newton's recurrence for the power sums of a polynomial.** For every polynomial $P$ over a
commutative ring and every $n \ge 0$, writing $e_i = e_i(P)$ and $p_i = p_i(P)$ for the
elementary symmetric functions and power sums of $P$,

$$p_{n+1} = (-1)^n (n+1)\, e_{n+1} + \sum_{i=0}^{n-1} (-1)^i e_{i+1}\, p_{n-i}.$$

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 3.2 (Newton's identities). -/
theorem polyPowerSum_succ {A : Type*} [CommRing A] (P : A[X]) (n : ℕ) :
    polyPowerSum P (n + 1) = (-1) ^ n * ((n + 1 : ℕ) : A) * polyElemSymm P (n + 1) +
      ∑ i : Fin n, (-1) ^ (i : ℕ) * polyElemSymm P (i + 1) * polyPowerSum P (n - i) := by
  have hlen : (polyPowerSumList P n).length ≤ n + 1 := (polyPowerSumList_length P n).le
  rw [polyPowerSum, polyPowerSumList, List.getD_append_right _ _ _ _ hlen,
    polyPowerSumList_length P n, Nat.sub_self]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [polyPowerSumList_getD P n (n - i) (Nat.sub_le n i)]

/-- **The first power sum is the first elementary symmetric function.** For every polynomial $P$
over a commutative ring, $p_1(P) = e_1(P)$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 3.2 (Newton's identities). -/
theorem polyPowerSum_one {A : Type*} [CommRing A] (P : A[X]) :
    polyPowerSum P 1 = polyElemSymm P 1 := by
  rw [polyPowerSum_succ]
  simp

/-- **Congruent elementary symmetric functions give deep power-sum congruences.** Let $p$ be a
prime and let $A$ be a commutative ring without additive torsion in which every natural number
not divisible by $p$ is a unit (a torsion-free $\mathbb{Z}_{(p)}$-algebra). Let
$\mathfrak{a}$ be a divided-power ideal of $A$, let $P, Q \in A[X]$ be monic and let $N \ge 1$;
write $e_n$ and $p_n$ for the elementary symmetric functions and power sums of a polynomial.
If $e_n(P) - e_n(Q) \in \mathfrak{a}$ for every $n$ with $1 \le n \le N$, then there is
$c \in \mathfrak{a}$ with $p_N(P) - p_N(Q) = N c$, that is,
$p_N(P) \equiv p_N(Q) \pmod{N \mathfrak{a}}$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Proposition 12 (`integers-2024-A46-prop-12`). -/
public theorem_wanted polyPowerSum_sub_mem_of_polyElemSymm_sub_mem {p : ℕ} [Fact p.Prime]
    {A : Type*} [CommRing A] [IsAddTorsionFree A] (hA : ∀ n : ℕ, ¬ p ∣ n → IsUnit (n : A))
    {I : Ideal A} (hI : IsDividedPowerIdeal I) {P Q : A[X]} (hP : P.Monic) (hQ : Q.Monic)
    {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ n, 1 ≤ n → n ≤ N → polyElemSymm P n - polyElemSymm Q n ∈ I) :
    ∃ c ∈ I, polyPowerSum P N - polyPowerSum Q N = (N : A) * c

/-- **Power-sum congruences imply elementary symmetric congruences.** Let $p$ be a prime and $A$ a
torsion-free commutative ring in which every natural number not divisible by $p$ is a unit (a
torsion-free $\mathbb{Z}_{(p)}$-algebra). Let $\mathfrak{a}$ be a divided-power ideal of $A$, let
$P, Q \in A[X]$ be monic and let $N$ be a natural number. Suppose that for every $n$ with
$1 \le n \le N$ there is $c \in \mathfrak{a}$ with $p_n(P) - p_n(Q) = n c$, that is,
$p_n(P) \equiv p_n(Q) \pmod{n \mathfrak{a}}$. Then $e_n(P) - e_n(Q) \in \mathfrak{a}$ for every $n$
with $1 \le n \le N$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Proposition 13 (`integers-2024-A46-prop-13`). -/
public theorem_wanted polyElemSymm_sub_mem_of_polyPowerSum_sub_mem {p : ℕ} [Fact p.Prime]
    {A : Type*} [CommRing A] [IsAddTorsionFree A] (hA : ∀ n : ℕ, ¬ p ∣ n → IsUnit (n : A))
    {I : Ideal A} (hI : IsDividedPowerIdeal I) {P Q : A[X]} (hP : P.Monic) (hQ : Q.Monic)
    {N : ℕ}
    (h : ∀ n, 1 ≤ n → n ≤ N → ∃ c ∈ I, polyPowerSum P n - polyPowerSum Q n = (n : A) * c) :
    ∀ n, 1 ≤ n → n ≤ N → polyElemSymm P n - polyElemSymm Q n ∈ I

/-- **The Artin–Hasse exponential has $p$-integral coefficients.** Let $p$ be a prime and let
$F(z) = \exp\big(\sum_{j \ge 0} z^{p^j} / p^j\big) \in \mathbb{Q}[[z]]$ be the Artin–Hasse
exponential. For every $n \ge 0$, the coefficient of $z^n$ in $F$, written in lowest terms, has a
denominator not divisible by $p$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Corollary 29 (`integers-2024-A46-cor-29`). -/
public theorem_wanted artinHasse_coeff_den_not_dvd (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ¬ p ∣ (PowerSeries.coeff n (PowerSeries.subst
      (PowerSeries.mk fun m : ℕ => if p ^ Nat.log p m = m then (m : ℚ)⁻¹ else 0)
      (PowerSeries.exp ℚ) : PowerSeries ℚ)).den

end

end MetaMathlibExt
