/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.StrehlFranel

/-!
# Fried's alternating binomial identity and diagonal coefficient

For integers `a` and `b` let `C a b` be the binomial coefficient `a.toNat.choose b.toNat` when
`0 ≤ a` and `0 ≤ b`, and `0` otherwise. For natural numbers `n`, `r`, `s` with `r ≤ n` and
`s ≤ 2 * r`, with all arguments computed in `ℤ`,
`∑ k ∈ Finset.range (n + 1), (-1) ^ k * C n k * C (2n - 2r) (n - k) * C (n - k) (n - 2r + s) *
C (2r - k - s) (n - s) = (-1) ^ n * C n (2r - n) * C (2n - 2r) (n - s)`
(`MetaMathlibExt.fried_alternating_binomial_identity`).

For every natural number `n`, the coefficient of $x^n y^n z^n$ in
$(1+x+y-z)^n(1+x-y+z)^n(1-x+y+z)^n$ is the signed Franel number
$(-1)^n\sum_{k=0}^n \binom{n}{k}^3$ (`coeff_diag_trinomial_product_eq_franel`).

## Proof outline

At most one term of the sum is nonzero, the one with `k = 2r - n`. If `k < 2r - n`, then
`n - k > 2n - 2r`, so `C (2n - 2r) (n - k) = 0`; if `k > 2r - n`, then `n - s > 2r - k - s`, so
`C (2r - k - s) (n - s) = 0`. When `2r < n` every term vanishes, and so does `C n (2r - n)`.
Otherwise `k = 2r - n` lies in the range of summation, its sign `(-1) ^ (2r - n)` is `(-1) ^ n`,
its factor `C (2n - 2r) (2n - 2r)` is `1`, and its remaining factors
`C (2n - 2r) (n - 2r + s) * C (n - s) (n - s)` equal `C (2n - 2r) (n - s)`: by the symmetry
`C a b = C a (a - b)` when `s ≤ n`, and because both sides vanish when `s > n`.

For the diagonal coefficient, pair the first two factors to obtain
$((1+x)^2-(y-z)^2)^n$. Extract the coefficients of $x^n$, $y^n$ and $z^n$ in
order. The alternating binomial identity removes the inner sum. The remaining
convolution is evaluated over the integers after clearing a positive binomial
factor, and the Strehl–Franel identity finishes the calculation.

## Implementation notes

`fried_alternating_binomial_identity` keeps the full name, the statement and the docstring it had
as a wanted theorem in `WantedExt.Combinatorics.Enumerative.TenOeisConjecturesWanted`. Neither
hypothesis is needed for the identity: the proof does not use `s ≤ 2 * r`, and when `r > n` both
sides vanish because `2n - 2r < 0`. Both are kept so that the statement stays the one of its
source, and the unused-variables linter is turned off for this declaration because of
`s ≤ 2 * r`.

## References

* Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences
  29 (2026), Article 26.1.8, §2.1: Lemma 1 (p. 3) and Theorem 2 (pp. 3–4).
* H. W. Gould, *Combinatorial Identities: A Standardized Set of Tables Listing 500
  Binomial Coefficient Summations* (1972), identity (3.58), cited by Fried as Eq. (2).
* Volker Strehl, *Binomial identities—combinatorial and algorithmic aspects*, Discrete
  Mathematics 136 (1994), 309–346, Eq. (29), cited by Fried as Eq. (1) and used via
  `strehl_franel_binomial_identity` in `MathlibExt.Combinatorics.StrehlFranel`.
-/

namespace MetaMathlibExt

@[expose] public section

private def signedChoose (a b : ℤ) : ℤ :=
  if 0 ≤ a ∧ 0 ≤ b then (a.toNat.choose b.toNat : ℤ) else 0

private theorem signedChoose_eq_zero (a b : ℤ) (h : a < b ∨ b < 0) :
    signedChoose a b = 0 := by
  unfold signedChoose
  split_ifs with hab
  · have hlt : a.toNat < b.toNat := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  · rfl

set_option linter.unusedVariables false in
/-- **Fried's alternating binomial identity.** For integers $a$ and $b$ let $\binom{a}{b}$ be the
binomial coefficient when $a, b \ge 0$ (so $0$ when $b > a$), and $0$ when $a < 0$ or $b < 0$.
For natural numbers $n$, $r$, $s$ with $r \le n$ and $s \le 2r$, with all arguments computed in
the integers,
$$\sum_{k=0}^{n} (-1)^k \binom{n}{k} \binom{2n-2r}{n-k} \binom{n-k}{n-2r+s}
\binom{2r-k-s}{n-s} = (-1)^n \binom{n}{2r-n} \binom{2n-2r}{n-s}.$$

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Lemma 1 (`jis-2026-26.1.8-lem-1`). -/
theorem fried_alternating_binomial_identity (n r s : ℕ) (hr : r ≤ n)
    (hs : s ≤ 2 * r) :
    let C : ℤ → ℤ → ℤ := fun a b => if 0 ≤ a ∧ 0 ≤ b then (a.toNat.choose b.toNat : ℤ) else 0
    ∑ k ∈ Finset.range (n + 1),
        (-1) ^ k * C n k * C (2 * n - 2 * r) (n - k) * C (n - k) (n - 2 * r + s) *
          C (2 * r - k - s) (n - s) =
      (-1) ^ n * C n (2 * r - n) * C (2 * n - 2 * r) (n - s) := by
  intro C
  -- `C a b` vanishes when `a < b` or `b < 0`; together these cover `a < 0`.
  have hC0 : ∀ a b : ℤ, a < b ∨ b < 0 → C a b = 0 := signedChoose_eq_zero
  have hCself : ∀ a : ℤ, 0 ≤ a → C a a = 1 := by
    intro a ha
    simp [C, ha]
  -- The symmetry `C a b = C a (a - b)` holds for `0 ≤ a`, including the vanishing cases.
  have hCsymm : ∀ a b : ℤ, 0 ≤ a → C a b = C a (a - b) := by
    intro a b ha
    by_cases hb : 0 ≤ b ∧ b ≤ a
    · have hab : 0 ≤ a - b := by omega
      have hsub : (a - b).toNat = a.toNat - b.toNat := by omega
      simp only [C, ha, hb.1, hab, and_self, ↓reduceIte, hsub]
      rw [Nat.choose_symm (by omega)]
    · rw [hC0 a b (by omega), hC0 a (a - b) (by omega)]
  -- Every term with `k ≠ 2r - n` vanishes.
  have hterm : ∀ k : ℕ, (k : ℤ) ≠ 2 * r - n →
      (-1) ^ k * C n k * C (2 * n - 2 * r) (n - k) * C (n - k) (n - 2 * r + s) *
        C (2 * r - k - s) (n - s) = 0 := by
    intro k hk
    rcases lt_or_gt_of_ne hk with hk | hk
    · rw [hC0 (2 * n - 2 * r) (n - k) (Or.inl (by omega))]
      simp
    · rw [hC0 (2 * r - k - s) (n - s) (by omega)]
      simp
  rcases lt_or_ge (2 * r) n with h2r | h2r
  · -- No term survives, and `C n (2r - n) = 0`.
    rw [Finset.sum_eq_zero (fun k _ => hterm k (by omega)),
      hC0 n (2 * r - n) (Or.inr (by omega))]
    simp
  · -- Only the term `k = 2r - n` survives.
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = 2 * r - n := ⟨2 * r - n, by omega⟩
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 (by omega))
      (fun k _ hk => hterm k (by omega))]
    have hsign : (-1 : ℤ) ^ j = (-1) ^ n := by
      rw [show n = j + 2 * (n - r) by omega, pow_add,
        Even.neg_one_pow (α := ℤ) (even_two_mul (n - r)), mul_one]
    rw [hsign, ← hj, show (n : ℤ) - j = 2 * n - 2 * r by omega,
      show 2 * (r : ℤ) - j - s = n - s by omega, hCself _ (by omega), mul_one]
    rcases le_or_gt s n with hsn | hsn
    · rw [hCself _ (by omega), mul_one, hCsymm (2 * n - 2 * r) (n - 2 * r + s) (by omega),
        show 2 * (n : ℤ) - 2 * r - (n - 2 * r + s) = n - s by omega]
    · rw [hC0 (n - s) (n - s) (Or.inr (by omega)),
        hC0 (2 * n - 2 * r) (n - s) (Or.inr (by omega))]
      simp

open MvPolynomial

private theorem signedChoose_natCast (a b : ℕ) : signedChoose a b = a.choose b := by
  simp [signedChoose]

private theorem signedChoose_natCast_sub (a u d : ℕ) (h : d ≤ u) :
    signedChoose a ((u : ℤ) - d) = a.choose (u - d) := by
  rw [← Int.natCast_sub h, signedChoose_natCast]

private theorem degreeOf_mul_of_zero {σ : Type*} (i : σ) {p q : MvPolynomial σ ℤ}
    (hp : p.degreeOf i = 0) (hq : q.degreeOf i = 0) : (p * q).degreeOf i = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa only [hp, hq, add_zero] using degreeOf_mul_le i p q

private theorem degreeOf_pow_of_zero {σ : Type*} (i : σ) {p : MvPolynomial σ ℤ}
    (hp : p.degreeOf i = 0) (m : ℕ) : (p ^ m).degreeOf i = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa only [hp, mul_zero, zero_mul] using degreeOf_pow_le i p m

private theorem coeff_monomial_mul_of_degreeOf_zero {σ : Type*} (i : σ)
    {p : MvPolynomial σ ℤ} (hp : p.degreeOf i = 0) (u : σ →₀ ℕ) (d : ℕ) (c : ℤ) :
    (monomial (Finsupp.single i d) c * p).coeff u =
      if d = u i then c * p.coeff (u.erase i) else 0 := by
  classical
  rw [coeff_monomial_mul']
  simp only [Finsupp.single_le_iff]
  by_cases he : d = u i
  · simp only [he, le_refl, ↓reduceIte]
    congr 2
    ext j
    by_cases hj : j = i
    · subst j
      simp [Finsupp.tsub_apply, Finsupp.erase_same]
    · simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj, Finsupp.erase_ne hj]
  · simp only [he, ↓reduceIte]
    split_ifs with hle
    · have hz : p.coeff (u - Finsupp.single i d) = 0 := by
        by_contra hn
        have ht := (degreeOf_le_iff.mp hp.le) _ (mem_support_iff.mpr hn)
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at ht
        omega
      rw [hz, mul_zero]
    · rfl

-- Extract a single variable before proceeding to the remaining variables.
private theorem coeff_shift_add_pow {σ : Type*} (i : σ) {p q : MvPolynomial σ ℤ}
    (hp : p.degreeOf i = 0) (hq : q.degreeOf i = 0) (u : σ →₀ ℕ) (d m : ℕ) :
    (X i ^ d * (X i + q) ^ m * p).coeff u =
      signedChoose m ((u i : ℤ) - d) * (q ^ (m - (u i - d)) * p).coeff (u.erase i) := by
  classical
  rw [add_pow, Finset.mul_sum, Finset.sum_mul, coeff_sum]
  have hterm (j : ℕ) :
      (X i ^ d * (X i ^ j * q ^ (m - j) * (m.choose j : MvPolynomial σ ℤ)) * p).coeff u =
        if d + j = u i then (m.choose j : ℤ) * (q ^ (m - j) * p).coeff (u.erase i) else 0 := by
    have he : X i ^ d * (X i ^ j * q ^ (m - j) * (m.choose j : MvPolynomial σ ℤ)) * p =
        monomial (Finsupp.single i (d + j)) (m.choose j : ℤ) * (q ^ (m - j) * p) := by
      rw [← C_mul_X_pow_eq_monomial, pow_add, map_natCast]
      ring
    rw [he, coeff_monomial_mul_of_degreeOf_zero i
      (degreeOf_mul_of_zero i (degreeOf_pow_of_zero i hq _) hp)]
  simp_rw [hterm]
  by_cases hd : d ≤ u i
  · rw [signedChoose_natCast_sub _ _ _ hd]
    rw [Finset.sum_eq_single (u i - d)]
    · rw [ite_eq_left (by omega)]
    · intro j _ hj
      exact ite_eq_right (by omega)
    · intro hj
      simp only [Finset.mem_range, not_lt] at hj
      simp [Nat.choose_eq_zero_of_lt (show m < u i - d by omega)]
  · rw [signedChoose_eq_zero _ _ (Or.inr (by omega)), zero_mul]
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)

private theorem degreeOf_add_of_zero {σ : Type*} (i : σ) {p q : MvPolynomial σ ℤ}
    (hp : p.degreeOf i = 0) (hq : q.degreeOf i = 0) : (p + q).degreeOf i = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa only [hp, hq, max_self] using degreeOf_add_le i p q

local notation "P₃" => MvPolynomial (Fin 3) ℤ
local notation "x₀" => (X 0 : P₃)
local notation "x₁" => (X 1 : P₃)
local notation "x₂" => (X 2 : P₃)
local notation "D[" n "]" => (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 ↦ (n : ℕ))

private theorem coeff_diagonal_term (n a b k s : ℕ) (hk : k ≤ n) (hs : s ≤ a) :
    (x₀ ^ k * (x₀ + 1) ^ b * (x₁ ^ (a - s) * (x₁ + (x₂ + 1)) ^ (n - k) * x₂ ^ s)).coeff D[n] =
      signedChoose b ((n : ℤ) - k) * signedChoose ((n : ℤ) - k) (n - a + s) *
        signedChoose ((a : ℤ) - k - s) (n - s) := by
  have hx₁ : degreeOf 0 x₁ = 0 := degreeOf_X_of_ne (by decide)
  have hx₂ : degreeOf 0 x₂ = 0 := degreeOf_X_of_ne (by decide)
  have hy₂ : degreeOf 1 x₂ = 0 := degreeOf_X_of_ne (by decide)
  have h₀ : degreeOf 0 (x₁ ^ (a - s) * (x₁ + (x₂ + 1)) ^ (n - k) * x₂ ^ s) = 0 :=
    degreeOf_mul_of_zero 0 (degreeOf_mul_of_zero 0 (degreeOf_pow_of_zero 0 hx₁ _)
      (degreeOf_pow_of_zero 0 (degreeOf_add_of_zero 0 hx₁
        (degreeOf_add_of_zero 0 hx₂ (degreeOf_one 0))) _)) (degreeOf_pow_of_zero 0 hx₂ _)
  rw [coeff_shift_add_pow 0 h₀ (degreeOf_one 0), one_pow, one_mul,
    coeff_shift_add_pow 1 (degreeOf_pow_of_zero 1 hy₂ _)
      (degreeOf_add_of_zero 1 hy₂ (degreeOf_one 1))]
  have h₁ : (D[n].erase 0) 1 = n := by
    simp [Finsupp.erase_ne (show (1 : Fin 3) ≠ 0 by decide)]
  have h₀n : D[n] 0 = n := rfl
  rw [h₀n, h₁, show (n : ℤ) - ↑(a - s) = n - a + s by omega]
  simp only [← Int.natCast_sub hk]
  by_cases hmin : a - s ≤ n
  · by_cases hmax : n - (a - s) ≤ n - k
    · have htop : (↑(n - k - (n - (a - s))) : ℤ) = a - k - s := by omega
      have hv : ((D[n].erase 0).erase 1) 2 = n := by
        simp [Finsupp.erase_ne (show (2 : Fin 3) ≠ 1 by decide),
          Finsupp.erase_ne (show (2 : Fin 3) ≠ 0 by decide)]
      have hz : ((D[n].erase 0).erase 1).erase 2 = 0 := by
        ext i
        fin_cases i <;> simp
      rw [mul_comm ((x₂ + 1) ^ (n - k - (n - (a - s))))]
      -- Reading the last coordinate leaves the constant coefficient of `1`.
      rw [← mul_one (x₂ ^ s * (x₂ + 1) ^ (n - k - (n - (a - s)))),
        coeff_shift_add_pow 2 (degreeOf_one 2) (degreeOf_one 2), hv, htop, hz]
      simp [mul_assoc]
    · rw [signedChoose_eq_zero (↑(n - k)) (n - a + s) (Or.inl (by omega))]
      simp
  · rw [signedChoose_eq_zero (↑(n - k)) (n - a + s) (Or.inr (by omega))]
    simp

private theorem signed_binomial_expansion {σ : Type*} (p q : MvPolynomial σ ℤ) (n : ℕ) :
    (-p + q) ^ n = ∑ k ∈ Finset.range (n + 1),
      C ((-1 : ℤ) ^ k * (n.choose k : ℤ)) * (p ^ k * q ^ (n - k)) := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, map_pow, map_neg, map_one, map_natCast, neg_pow]
  ring

-- Eq. (8): apply the binomial theorem to the paired factors, then to the third
-- factor and to `(y - z) ^ (2 * r)`, and read off the three coordinates in turn.
private theorem fried_diagonal_expansion (n : ℕ) :
    ((1 + x₀ + x₁ - x₂) ^ n * (1 + x₀ - x₁ + x₂) ^ n *
      (1 - x₀ + x₁ + x₂) ^ n).coeff D[n] =
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (2 * r + 1),
        ((-1 : ℤ) ^ r * (n.choose r : ℤ) * ((-1 : ℤ) ^ s * ((2 * r).choose s : ℤ))) *
          ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * signedChoose n k *
            signedChoose (2 * n - 2 * r) (n - k) * signedChoose (n - k) (n - 2 * r + s) *
            signedChoose (2 * r - k - s) (n - s) := by
  have hpair : (1 + x₀ + x₁ - x₂) * (1 + x₀ - x₁ + x₂) =
      -((x₁ - x₂) ^ 2) + (x₀ + 1) ^ 2 := by ring
  have hthird : 1 - x₀ + x₁ + x₂ = -x₀ + (x₁ + (x₂ + 1)) := by ring
  rw [← mul_pow, hpair, hthird, signed_binomial_expansion, signed_binomial_expansion]
  simp only [Finset.sum_mul, Finset.mul_sum, coeff_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  have hr' : r ≤ n := by simpa using Finset.mem_range.mp hr
  have hbase : ((x₁ - x₂) ^ 2) ^ r =
      ∑ s ∈ Finset.range (2 * r + 1),
        C ((-1 : ℤ) ^ s * ((2 * r).choose s : ℤ)) * (x₂ ^ s * x₁ ^ (2 * r - s)) := by
    rw [← pow_mul, show x₁ - x₂ = -x₂ + x₁ by ring, signed_binomial_expansion]
  simp only [hbase, Finset.sum_mul, Finset.mul_sum, coeff_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro k hk
  have hs' : s ≤ 2 * r := by simpa using Finset.mem_range.mp hs
  have hk' : k ≤ n := by simpa using Finset.mem_range.mp hk
  have hpoly :
      C ((-1 : ℤ) ^ r * (n.choose r : ℤ)) *
        (C ((-1 : ℤ) ^ s * ((2 * r).choose s : ℤ)) * (x₂ ^ s * x₁ ^ (2 * r - s)) *
          ((x₀ + 1) ^ 2) ^ (n - r)) *
        (C ((-1 : ℤ) ^ k * (n.choose k : ℤ)) * (x₀ ^ k * (x₁ + (x₂ + 1)) ^ (n - k))) =
      C ((-1 : ℤ) ^ r * (n.choose r : ℤ)) *
        (C ((-1 : ℤ) ^ s * ((2 * r).choose s : ℤ)) *
          (C ((-1 : ℤ) ^ k * (n.choose k : ℤ)) *
            (x₀ ^ k * (x₀ + 1) ^ (2 * n - 2 * r) *
              (x₁ ^ (2 * r - s) * (x₁ + (x₂ + 1)) ^ (n - k) * x₂ ^ s)))) := by
    rw [← pow_mul, Nat.mul_sub]
    ring
  rw [hpoly]
  simp only [coeff_C_mul, coeff_diagonal_term n (2 * r) (2 * n - 2 * r) k s hk' hs',
    signedChoose_natCast, Nat.cast_sub (show 2 * r ≤ 2 * n by omega), Nat.cast_mul, Nat.cast_ofNat]
  ring

-- The coefficient at a multiple of `d` in `(1 - X^d)^n`; used at `d = 1, 2`.
private theorem coeff_one_sub_X_pow_pow (n d j : ℕ) (hd : 0 < d) :
    (((1 : Polynomial ℤ) - Polynomial.X ^ d) ^ n).coeff (d * j) =
      (-1 : ℤ) ^ j * (n.choose j : ℤ) := by
  have hexp : (((1 : Polynomial ℤ) - Polynomial.X ^ d) ^ n) =
      ∑ b ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : ℤ) ^ b * (n.choose b : ℤ)) * Polynomial.X ^ (d * b) := by
    rw [show (1 : Polynomial ℤ) - Polynomial.X ^ d = -(Polynomial.X ^ d) + 1 by ring, add_pow]
    apply Finset.sum_congr rfl
    intro b _
    rw [one_pow, mul_one, neg_pow, pow_mul, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [hexp, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro b _ hb
    have hne : d * j ≠ d * b := by
      intro h
      exact hb (Nat.eq_of_mul_eq_mul_left hd h).symm
    simp [hne]
  · intro hj
    simp only [Finset.mem_range, not_lt] at hj
    simp [Nat.choose_eq_zero_of_lt (show n < j by omega)]

private theorem alternating_choose_convolution (n r : ℕ) :
    ∑ s ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ s * (n.choose s : ℤ) * n.choose (2 * r - s) =
      (-1 : ℤ) ^ r * (n.choose r : ℤ) := by
  let X : Polynomial ℤ := Polynomial.X
  have hpoly : (1 - X) ^ n * (1 + X) ^ n = (1 - X ^ 2) ^ n := by
    rw [← mul_pow, show (1 - X) * (1 + X) = 1 - X ^ 2 by ring]
  calc
    _ = ((1 - X) ^ n * (1 + X) ^ n).coeff (2 * r) := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ ((1 - X) ^ n).coeff i * ((1 + X) ^ n).coeff j)]
      apply Finset.sum_congr rfl
      intro s _
      rw [Polynomial.coeff_one_add_X_pow]
      rw [show ((1 - X) ^ n).coeff s = (-1 : ℤ) ^ s * (n.choose s : ℤ) by
        simpa [X] using coeff_one_sub_X_pow_pow n 1 s (by decide)]
    _ = _ := by rw [hpoly]; exact coeff_one_sub_X_pow_pow n 2 r (by decide)

-- Count the ways to choose `a` and `n` elements from `2 * n` with intersection size `s`,
-- in either order. The second factor on either side supplies the same zero convention.
private theorem choose_intersection_weight (n a s : ℕ) (ha : a ≤ 2 * n) (hs : s ≤ a)
    (hsn : s ≤ n) :
    (2 * n).choose a * a.choose s * (2 * n - a).choose (n - s) =
      (2 * n).choose n * n.choose s * n.choose (a - s) := by
  by_cases h : a - s ≤ n
  · rw [Nat.choose_mul hs, Nat.choose_mul hsn]
    rw [Nat.choose_symm_of_eq_add (show 2 * n - s = (a - s) + (2 * n - a) by omega),
      mul_assoc, Nat.choose_mul (show n - s ≤ 2 * n - a by omega),
      show 2 * n - s - (n - s) = n by omega, show 2 * n - a - (n - s) = n - (a - s) by omega,
      Nat.choose_symm h, ← mul_assoc]
  · rw [Nat.choose_eq_zero_of_lt (show 2 * n - a < n - s by omega),
      Nat.choose_eq_zero_of_lt (show n < a - s by omega), mul_zero, mul_zero]

-- Gould's convolution after clearing its positive binomial denominator. Multiplying by
-- `choose (2*n) (2*r)` converts each weight to one in the ordinary alternating convolution.
private theorem fried_outer_weight (n r : ℕ) (hr : r ≤ n) :
    (-1 : ℤ) ^ r * signedChoose n (2 * r - n) *
        (∑ s ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ s * signedChoose (2 * r) s *
          signedChoose (2 * n - 2 * r) (n - s)) =
      (n.choose r : ℤ) * ((2 * r).choose n : ℤ) := by
  by_cases hnr : n ≤ 2 * r
  · let a := 2 * r
    have ha : a ≤ 2 * n := by dsimp [a]; omega
    have hpos : ((2 * n).choose a : ℤ) ≠ 0 := by exact_mod_cast (Nat.choose_pos ha).ne'
    have hnra : n ≤ a := hnr
    change (-1 : ℤ) ^ r * signedChoose n (a - n) *
        (∑ s ∈ Finset.range (a + 1), (-1 : ℤ) ^ s * signedChoose a s *
          signedChoose (2 * n - a) (n - s)) = _
    have hweight (s : ℕ) (hs : s ≤ a) :
        ((2 * n).choose a : ℤ) * signedChoose a s * signedChoose (2 * n - a) (n - s) =
          ((2 * n).choose n : ℤ) * (n.choose s : ℤ) * (n.choose (a - s) : ℤ) := by
      by_cases hsn : s ≤ n
      · have ht : (↑(2 * n - a) : ℤ) = 2 * (n : ℤ) - a := by omega
        simp only [← ht, ← Int.natCast_sub hsn, signedChoose_natCast]
        exact_mod_cast choose_intersection_weight n a s ha hs hsn
      · rw [signedChoose_eq_zero (2 * n - a) (n - s) (Or.inr (by omega)),
          Nat.choose_eq_zero_of_lt (by omega : n < s)]
        simp
    have hsum : ((2 * n).choose a : ℤ) *
          (∑ s ∈ Finset.range (a + 1), (-1 : ℤ) ^ s * signedChoose a s *
            signedChoose (2 * n - a) (n - s)) =
        ((2 * n).choose n : ℤ) * ((-1 : ℤ) ^ r * (n.choose r : ℤ)) := by
      rw [Finset.mul_sum, ← alternating_choose_convolution n r, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      calc
        _ = (-1 : ℤ) ^ s * (((2 * n).choose a : ℤ) * signedChoose a s *
            signedChoose (2 * n - a) (n - s)) := by ring
        _ = _ := by rw [hweight s (by simpa using Finset.mem_range.mp hs)]; ring
    have hlast : signedChoose n (a - n) * ((2 * n).choose n : ℤ) =
        ((2 * n).choose a : ℤ) * (a.choose n : ℤ) := by
      rw [← Int.natCast_sub hnra, signedChoose_natCast, mul_comm]
      have hh := Nat.choose_mul (n := 2 * n) hnra
      rw [show 2 * n - n = n by omega] at hh
      exact_mod_cast hh.symm
    apply mul_left_cancel₀ hpos
    calc
      _ = (-1 : ℤ) ^ r * signedChoose n (a - n) *
          (((2 * n).choose a : ℤ) * ∑ s ∈ Finset.range (a + 1), (-1 : ℤ) ^ s *
            signedChoose a s * signedChoose (2 * n - a) (n - s)) := by ring
      _ = _ := by
        rw [hsum]
        have hsign : (-1 : ℤ) ^ r * (-1 : ℤ) ^ r = 1 := by
          rw [← pow_add]
          exact (show Even (r + r) from ⟨r, rfl⟩).neg_one_pow
        linear_combination (n.choose r : ℤ) * (-1 : ℤ) ^ r * (-1 : ℤ) ^ r * hlast +
          (n.choose r : ℤ) * ((2 * n).choose a : ℤ) * (a.choose n : ℤ) * hsign
  · rw [signedChoose_eq_zero n (2 * r - n) (Or.inr (by omega)),
      Nat.choose_eq_zero_of_lt (by omega : 2 * r < n)]
    simp

/-- **A diagonal coefficient equal to a signed Franel number.** For every $n \ge 0$, the
coefficient of $x^n y^n z^n$ in the integer polynomial
$(1 + x + y - z)^n (1 + x - y + z)^n (1 - x + y + z)^n$ equals
$(-1)^n \sum_{k=0}^{n} \binom{n}{k}^3$ (A000172).

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Theorem 2 (`jis-2026-26.1.8-thm-2`). -/
public theorem coeff_diag_trinomial_product_eq_franel (n : ℕ) :
    (((1 + X 0 + X 1 - X 2 : MvPolynomial (Fin 3) ℤ) ^ n * (1 + X 0 - X 1 + X 2) ^ n *
        (1 - X 0 + X 1 + X 2) ^ n).coeff (Finsupp.equivFunOnFinite.symm fun _ => n)) =
      (-1) ^ n * ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℤ)) ^ 3 := by
  rw [fried_diagonal_expansion]
  have hreduce :
      (∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (2 * r + 1),
        ((-1 : ℤ) ^ r * (n.choose r : ℤ) * ((-1 : ℤ) ^ s * ((2 * r).choose s : ℤ))) *
          ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * signedChoose n k *
            signedChoose (2 * n - 2 * r) (n - k) * signedChoose (n - k) (n - 2 * r + s) *
            signedChoose (2 * r - k - s) (n - s)) =
        (-1 : ℤ) ^ n *
          ∑ r ∈ Finset.range (n + 1), (n.choose r : ℤ) ^ 2 * ((2 * r).choose n : ℤ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hr' : r ≤ n := by simpa using Finset.mem_range.mp hr
    calc
      _ = ((-1 : ℤ) ^ n * (n.choose r : ℤ)) *
          ((-1 : ℤ) ^ r * signedChoose n (2 * r - n) *
           (∑ s ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ s * signedChoose (2 * r) s *
              signedChoose (2 * n - 2 * r) (n - s))) := by
        conv_rhs => simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        have hs' : s ≤ 2 * r := by simpa using Finset.mem_range.mp hs
        have h := fried_alternating_binomial_identity n r s hr' hs'
        change (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * signedChoose n k *
            signedChoose (2 * n - 2 * r) (n - k) * signedChoose (n - k) (n - 2 * r + s) *
            signedChoose (2 * r - k - s) (n - s)) = _ at h
        change _ = (-1 : ℤ) ^ n * signedChoose n (2 * r - n) *
          signedChoose (2 * n - 2 * r) (n - s) at h
        rw [h, show signedChoose (2 * r) s = ((2 * r).choose s : ℤ) by
          exact_mod_cast signedChoose_natCast (2 * r) s]
        ring
      _ = _ := by rw [fried_outer_weight n r hr']; ring
  rw [hreduce]
  congr 1
  exact_mod_cast strehl_franel_binomial_identity n


end

end MetaMathlibExt
