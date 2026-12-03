/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Rat.IntegralAtPrimes
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Push

/-!
# Sums of rings of rationals integral at sets of primes

For sets $\Delta_1, \Delta_2$ of primes, the pointwise sum of
$\bigcap_{\ell \in \Delta_1} \mathbb{Z}_{(\ell)}$ and
$\bigcap_{\ell \in \Delta_2} \mathbb{Z}_{(\ell)}$
is $\bigcap_{\ell \in \Delta_1 \cap \Delta_2} \mathbb{Z}_{(\ell)}$
(`Rat.integralAtPrimes_add_integralAtPrimes`). This is the finite-place case of the second equality
of Remark 8(a) in J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016),
73–93, extended to arbitrary sets of rational primes; the real place of the source's ramification
sets is not modelled.

The inclusion $\subseteq$ is the ultrametric inequality. For $\supseteq$, the source uses
approximation; here a rational $n/d$ on the right is split by induction on $d$ through its
coprime factorizations: a prime power $\ell^k$ with $\ell \notin \Delta_1$
(or $\ell \notin \Delta_2$) gives $n/\ell^k$ in the first (or second) ring, and for coprime
$a, b$ Bézout's identity $aA + bB = 1$ gives $n/(ab) = nA/b + nB/a$.
No finiteness of $\Delta_1$ or $\Delta_2$ is needed.
-/

set_option autoImplicit false

@[expose] public section

open scoped Pointwise

namespace Rat

/-- The pointwise sum of `integralAtPrimes Δ₁` and `integralAtPrimes Δ₂` is closed under
addition. -/
private theorem add_mem_add {Δ₁ Δ₂ : Set Nat.Primes} {x y : ℚ}
    (hx : x ∈ integralAtPrimes Δ₁ + integralAtPrimes Δ₂)
    (hy : y ∈ integralAtPrimes Δ₁ + integralAtPrimes Δ₂) :
    x + y ∈ integralAtPrimes Δ₁ + integralAtPrimes Δ₂ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 hx
  obtain ⟨c, hc, e, he, rfl⟩ := Set.mem_add.1 hy
  exact Set.mem_add.2 ⟨a + c, (integralAtPrimesSubring Δ₁).add_mem ha hc, b + e,
    (integralAtPrimesSubring Δ₂).add_mem hb he, by ring⟩

/-- `n / ℓ ^ k` is integral at every prime of `Δ` when `ℓ ∉ Δ`. -/
private theorem intCast_div_pow_mem {Δ : Set Nat.Primes} {ℓ : Nat.Primes} (hℓ : ℓ ∉ Δ) (n : ℤ)
    (k : ℕ) : (n : ℚ) / ((ℓ : ℕ) : ℚ) ^ k ∈ integralAtPrimes Δ := by
  intro q hq
  have : Fact (q : ℕ).Prime := ⟨q.prop⟩
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.prop⟩
  have hne : (q : ℕ) ≠ (ℓ : ℕ) := fun h => hℓ (Subtype.ext h ▸ hq)
  have hpow : ∀ j : ℕ, padicNorm (q : ℕ) (((ℓ : ℕ) : ℚ) ^ j) = 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_of_prime_of_ne hne, one_mul]
  rw [padicNorm.div, hpow, div_one]
  exact padicNorm.of_int n

/-- The induction on the denominator: if no prime factor of `d > 0` lies in both `Δ₁` and `Δ₂`,
then `n / d` is in the sum. -/
private theorem intCast_div_mem_add (Δ₁ Δ₂ : Set Nat.Primes) (d : ℕ) :
    (∀ ℓ : Nat.Primes, (ℓ : ℕ) ∣ d → ℓ ∉ Δ₁ ∨ ℓ ∉ Δ₂) → 0 < d →
      ∀ n : ℤ, (n : ℚ) / d ∈ integralAtPrimes Δ₁ + integralAtPrimes Δ₂ := by
  induction d using Nat.recOnPrimeCoprime with
  | zero => intro _ h; omega
  | prime_pow ℓ k hℓ =>
    intro hd _ n
    rcases k with _ | k
    · refine Set.mem_add.2 ⟨n, by simpa using intCast_mem_integralAtPrimes Δ₁ n, 0,
        (integralAtPrimesSubring Δ₂).zero_mem, by simp⟩
    · rcases hd ⟨ℓ, hℓ⟩ (dvd_pow_self ℓ (Nat.succ_ne_zero k)) with h | h
      · exact Set.mem_add.2 ⟨_, intCast_div_pow_mem h n (k + 1), 0,
          (integralAtPrimesSubring Δ₂).zero_mem, by push_cast; ring⟩
      · exact Set.mem_add.2 ⟨0, (integralAtPrimesSubring Δ₁).zero_mem, _,
          intCast_div_pow_mem h n (k + 1), by push_cast; ring⟩
  | coprime a b ha hb hab iha ihb =>
    intro hd _ n
    have ha' := iha (fun ℓ hℓ => hd ℓ (hℓ.mul_right b)) (by omega)
    have hb' := ihb (fun ℓ hℓ => hd ℓ (hℓ.mul_left a)) (by omega)
    have hbez : (a : ℤ) * Nat.gcdA a b + b * Nat.gcdB a b = 1 := by
      rw [← Nat.gcd_eq_gcd_ab, hab.gcd_eq_one, Nat.cast_one]
    have hq : (a : ℚ) * (Nat.gcdA a b : ℚ) + (b : ℚ) * (Nat.gcdB a b : ℚ) = 1 := by
      exact_mod_cast hbez
    have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have key : (n : ℚ) / ((a * b : ℕ) : ℚ) =
        ((n * Nat.gcdA a b : ℤ) : ℚ) / b + ((n * Nat.gcdB a b : ℤ) : ℚ) / a := by
      rw [div_add_div _ _ hb0 ha0, div_eq_div_iff (by push_cast; exact mul_ne_zero ha0 hb0)
        (mul_ne_zero hb0 ha0)]
      push_cast
      linear_combination (-(n : ℚ) * a * b) * hq
    rw [key]
    exact add_mem_add (hb' _) (ha' _)

/-- A prime dividing the denominator of `x` has `|x|_ℓ > 1`. -/
private theorem not_padicNorm_le_one_of_dvd_den {x : ℚ} {ℓ : Nat.Primes} (h : (ℓ : ℕ) ∣ x.den) :
    ¬padicNorm (ℓ : ℕ) x ≤ 1 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.prop⟩
  intro hx
  have hden : padicNorm (ℓ : ℕ) ((x.den : ℤ) : ℚ) < 1 :=
    (padicNorm.int_lt_one_iff _).2 (Int.natCast_dvd_natCast.2 h)
  have hnum : padicNorm (ℓ : ℕ) ((x.num : ℤ) : ℚ) < 1 := by
    rw [← Rat.mul_den_eq_num, padicNorm.mul]
    push_cast at hden
    calc padicNorm (ℓ : ℕ) x * padicNorm (ℓ : ℕ) (x.den : ℚ)
        ≤ 1 * padicNorm (ℓ : ℕ) (x.den : ℚ) :=
          mul_le_mul_of_nonneg_right hx (padicNorm.nonneg _)
      _ < 1 := by rwa [one_mul]
  have hnum' : (ℓ : ℕ) ∣ x.num.natAbs :=
    Int.natCast_dvd.1 ((padicNorm.int_lt_one_iff _).1 hnum)
  have hg := Nat.dvd_gcd hnum' h
  rw [x.reduced.gcd_eq_one] at hg
  exact ℓ.prop.one_lt.ne' (Nat.dvd_one.1 hg)

/-- **Sum of two rings of rationals integral at sets of primes.** For any sets
$\Delta_1, \Delta_2$ of primes (for finite sets these rings are semilocal),

$$\bigcap_{\ell \in \Delta_1} \mathbb{Z}_{(\ell)} + \bigcap_{\ell \in \Delta_2} \mathbb{Z}_{(\ell)}
  = \bigcap_{\ell \in \Delta_1 \cap \Delta_2} \mathbb{Z}_{(\ell)},$$

with the pointwise sum of sets on the left: `integralAtPrimes Δ₁ + integralAtPrimes Δ₂` equals
`integralAtPrimes (Δ₁ ∩ Δ₂)`.

This is the finite-place case of the second equality of the source, extended to arbitrary sets
of rational primes. The source states it for the finite ramification sets $\Delta_{a,b}$ and
$\Delta_{c,d}$, which may contain the real place: when $\infty \in \Delta_{a,b}$, its summand
$T_{a,b}$ is also bounded at the real place, which `integralAtPrimes` does not model. No finiteness
is needed here, as the proof splits the denominator by Bézout's identity instead of using
approximation.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93;
preprint arXiv:1011.3424v2 (13 Nov 2013), Remark 8(a), p. 8:
"$T_{a,b} + T_{c,d} = \bigcap_{l \in \Delta_{a,b}} \mathbb{Z}_{(l)} +
\bigcap_{l \in \Delta_{c,d}} \mathbb{Z}_{(l)} = \bigcap_{l \in \Delta_{a,b} \cap \Delta_{c,d}}
\mathbb{Z}_{(l)}$", the second equality, with its proof on p. 9: "For the second equation, the
inclusion '⊆' is obvious. For '⊇', assume $x \in \bigcap_{l \in \Delta_{a,b} \cap \Delta_{c,d}}
\mathbb{Z}_{(l)}$. By approximation, there is $y \in \mathbb{Q}$ such that …". -/
theorem integralAtPrimes_add_integralAtPrimes (Δ₁ Δ₂ : Set Nat.Primes) :
    integralAtPrimes Δ₁ + integralAtPrimes Δ₂ = integralAtPrimes (Δ₁ ∩ Δ₂) := by
  ext x
  constructor
  · intro hx ℓ hℓ
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.1 hx
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.prop⟩
    exact padicNorm.nonarchimedean.trans (max_le (hy ℓ hℓ.1) (hz ℓ hℓ.2))
  · intro hx
    have h := intCast_div_mem_add Δ₁ Δ₂ x.den (fun ℓ hℓ => by
      by_contra hc
      push Not at hc
      exact not_padicNorm_le_one_of_dvd_den hℓ (hx ℓ hc)) x.den_pos x.num
    rwa [Rat.num_div_den] at h

end Rat
