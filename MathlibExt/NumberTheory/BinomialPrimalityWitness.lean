/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Choose.Consecutive
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-!
# Identifying the first binomial witness to compositeness

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.6(1), pp. 42–43. The exercise asks for a formal polynomial criterion on positive
integers and a randomized test. The criterion holds for n≥2; modulus one is exceptional. The gcd
certificate, first-failure location, exact scan counts and independent-modulus classification are
proved here. No randomized bit-time result is claimed.
-/

@[expose] public section
namespace NumberTheory.BinomialPrimalityWitness
open Finset Polynomial

/-- **Formal binomial identity for an exponent and a modulus.** In the polynomial ring over
residues modulo $m$, compare the expansion with just its two endpoint terms. The indeterminate
is formal: agreeing on inputs drawn from the residue ring is not the same test.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.6(1), p. 42, asks about the identity with exponent equal to modulus. The
two-parameter predicate is defined here. -/
def Matches (m n : ℕ) : Prop := (X + 1 : (ZMod m)[X]) ^ n = X ^ n + 1

/-- **All shifted unit tests reduce to the same middle coefficients.** For natural modulus
$m$ and positive exponent $n$, translating the indeterminate by any unit $u$ gives the
endpoint identity exactly when $m$ divides every intermediate binomial coefficient. The
right-hand endpoint at degree zero is $u^n$; the other is the monomial $X^n$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.6(1), p. 42, asks about the shift by one modulo the exponent. This unit and
modulus variation is proved here. -/
theorem unit_shift (m n : ℕ) (hn : 0 < n) (u : (ZMod m)ˣ) :
    ((X + C (u : ZMod m)) ^ n = X ^ n + C ((u : ZMod m) ^ n)) ↔
      ∀ k, 0 < k → k < n → m ∣ n.choose k := by
  constructor
  · intro h k hk hkn
    have H := congrArg (fun P : (ZMod m)[X] ↦ P.coeff k) h
    simp only [coeff_X_add_C_pow, coeff_add, coeff_X_pow, ite_eq_right (by omega : k ≠ n),
      coeff_C, ite_eq_right (by omega : k ≠ 0), add_zero] at H
    have z := (isUnit_iff_exists_inv'.mp (u.isUnit.pow (n - k)))
    obtain ⟨w,hw⟩ := z
    have hh := congrArg (fun t : ZMod m ↦ w*t) H
    simpa only [← mul_assoc,hw,one_mul,mul_zero,ZMod.natCast_eq_zero_iff] using hh
  · intro h; ext k
    rw [coeff_X_add_C_pow,coeff_add,coeff_X_pow,coeff_C]
    rcases eq_or_ne k 0 with rfl | hk
    · simp [hn.ne]
    rcases eq_or_ne k n with rfl | hkn
    · simp [hk]
    rcases lt_or_gt_of_ne hkn with lt | gt
    · simp [hk,hkn,(ZMod.natCast_eq_zero_iff ..).mpr (h k (by omega) lt)]
    · simp [hk,hkn,Nat.choose_eq_zero_of_lt gt]

private lemma matches_iff {m n : ℕ} (hn : 0 < n) :
    Matches m n ↔ ∀ k, 0 < k → k < n → m ∣ n.choose k := by
  simpa [Matches] using unit_shift m n hn 1

/-- **Which moduli pass the formal test?** For $n>1$ a prime power, exactly the divisors of
its prime base pass. For $n>1$ not a prime power, only modulus one passes. This is a statement
about a formal polynomial, not its induced function; in particular it includes nonprime moduli.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.6(1), p. 42, asks about equal exponent and modulus. The classification with
independent modulus uses Mathlib's binomial row gcd and is derived here. -/
theorem moduli (m n : ℕ) (hn : 1 < n) :
    Matches m n ↔ m ∣ (if IsPrimePow n then n.minFac else 1) := by
  classical
  have h : Matches m n ↔ m ∣ (Icc 1 (n-1)).gcd n.choose := by
    rw [matches_iff (by omega),Finset.dvd_gcd_iff]; constructor
    · intro a k hk; obtain ⟨lo,hi⟩ := mem_Icc.mp hk; exact a k lo (by omega)
    · intro a k hk hkn; exact a k (mem_Icc.mpr ⟨hk,by omega⟩)
  by_cases H : IsPrimePow n
  · simpa [H,Choose.gcd_choose_eq_minFac_of_isPrimePow H] using h
  · simpa [H,Choose.gcd_choose_eq_one_of_not_isPrimePow hn H] using h

/-- **A single coefficient recovers a specified prime divisor.** If $n>0$ and the prime
$p$ divides $n$, the gcd of $n$ with the coefficient of $X^p$ in $(X+1)^n$ over the
integers is exactly $n/p$. For a proper prime divisor the corresponding coefficient in
the residue ring is nonzero; the ratio of $n$ to the gcd recovers $p$, including when
$p^2$ divides $n$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.6(1), p. 42, asks for a primality criterion. This gcd certificate and its exact
value for each prime divisor are proved here. -/
theorem prime_slot {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) :
    n.gcd (n.choose p) = n / p := by
  obtain ⟨k,rfl⟩ := hd
  rw [Nat.mul_comm p k, Nat.choose_mul_right hp.ne_zero,Nat.gcd_mul_left,
    Nat.mul_div_cancel _ hp.pos]
  have hpos : 0 < k*p := by simpa [Nat.mul_comm] using hn
  have hl : p ≤ k*p := Nat.le_of_dvd hpos (dvd_mul_left p k)
  have cop : p.Coprime ((k*p-1).choose (p-1)) := by
    apply hp.coprime_iff_not_dvd.mpr
    rw [hp.dvd_choose_iff (Nat.sub_one_lt hp.ne_zero) (Nat.sub_le_sub_right hl 1)]
    rintro ⟨i,hi,h⟩
    have h₁ : k*p = (k*p-1-i) + (i+1) := by omega
    have hc : p ∣ i+1 := (Nat.dvd_add_right h).mp (h₁ ▸ (dvd_mul_left p k))
    have := Nat.le_of_dvd (by omega : 0 < i+1) hc; omega
  rw [cop.gcd_eq_one,mul_one]

private lemma earlier {n k : ℕ} (hn : 1 < n) (hk : 0 < k) (hl : k < n.minFac) : n ∣ n.choose k := by
  apply (Nat.coprime_of_lt_minFac hk.ne' hl).dvd_of_dvd_mul_right
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [← Nat.add_one_mul_choose_eq]; exact dvd_mul_right ..

/-- **First failing slot for a composite modulus.** For a composite $n>1$, every positive
index below its least prime divisor passes the divisibility test. That divisor is an interior
index, fails the test, and the gcd with the coefficient there is $n/p$. Thus a scan need not
search all $n-1$ positive interior coefficients on a composite input.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.6(1), p. 42, asks for the polynomial criterion. The location of the first failing
coefficient is established here. -/
theorem first_failure (n : ℕ) (hn : 1 < n) (hc : ¬n.Prime) :
    let p := n.minFac
    p < n ∧ ¬n ∣ n.choose p ∧ (∀ k, 0 < k → k < p → n ∣ n.choose k) ∧
      n.gcd (n.choose p) = n / p := by
  intro p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have eq := prime_slot (by omega : 0 < n) hp (Nat.minFac_dvd n)
  have ht := (Nat.not_prime_iff_minFac_lt hn).mp hc
  refine ⟨ht,?_,fun _ h l ↦ earlier hn h l,eq⟩
  intro h; rw [Nat.gcd_eq_left h] at eq
  exact (Nat.div_lt_self (by omega) hp.one_lt).ne' eq

/-- **Primality from the formal identity.** For $n\ge2$, the two endpoint terms give the
entire binomial expansion over $\mathbb Z/n\mathbb Z$ exactly when $n$ is prime. At $n=1$
the identity holds in the trivial ring, although one is not prime; the lower bound matters.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.6(1), p. 42, asks for this criterion for positive integers. Here it is proved for
$n\ge2$, with the exceptional modulus one handled separately. -/
theorem criterion (n : ℕ) (hn : 1 < n) : Matches n n ↔ n.Prime := by
  rw [matches_iff (by omega)]; constructor
  · intro H; by_contra h; obtain ⟨l,f,_,_⟩ := first_failure n hn h
    exact f (H _ (Nat.minFac_pos _) l)
  · intro hp k hk hkn; exact hp.dvd_choose_self hk.ne' hkn


/-- **Scan consecutive binomial coefficients.** Starting at index $s$, test at most $t$
coefficients of row $n$ for divisibility by $n$. Return the first failing index if present,
along with the number of coefficients actually inspected. One charge is a coefficient test,
not a bit operation, and no factorization of $n$ is used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.6, pp. 42–43, asks about a polynomial identity and a randomized algorithm. This
deterministic coefficient scan is defined here instead. -/
def scan (n s : ℕ) : ℕ → Option ℕ × ℕ
  | 0 => (none, 0)
  | t+1 => if n ∣ n.choose s then
      let r := scan n (s+1) t
      (r.1, r.2+1)
    else (some s,1)

private lemma scan_all (n s t : ℕ) (h : ∀ k, s ≤ k → k < s + t → n ∣ n.choose k) :
    scan n s t = (none,t) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    have hs := h s le_rfl (by omega)
    have later := ih (s+1) (fun k lo hi ↦ h k (by omega) (by omega))
    simp [scan,hs,later]

private lemma scan_first (n s t p : ℕ) (hs : s ≤ p) (ht : p < s + t)
    (pass : ∀ k, s ≤ k → k < p → n ∣ n.choose k) (fail : ¬n ∣ n.choose p) :
    scan n s t = (some p,p-s+1) := by
  induction t generalizing s with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le hs with rfl | less
    · simp [scan,fail]
    · have H := ih (s+1) (by omega) (by omega) (fun k lo hi ↦ pass k (by omega) hi)
      simp [scan, pass s le_rfl less, H]; omega

/-- **Exact inspection cost on the interior of a row.** At every modulus $n\ge2$, the scan
starting at index one accepts prime inputs after checking $n-1$ slots and returns no witness.
On composite inputs it stops after exactly $p$ checks and reports $p$, the least prime divisor.
It does not evaluate a polynomial at random points or establish a polynomial bit-time bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.6(1)–(2), pp. 42–43, asks about primality testing. This exact deterministic count
and the earliest certificate are proved here. -/
theorem scan_interior (n : ℕ) (hn : 1 < n) : scan n 1 (n-1) =
    if n.Prime then (none,n-1) else (some n.minFac,n.minFac) := by
  by_cases prime : n.Prime
  · rw [ite_eq_left prime]; apply scan_all
    intro k lo hi; exact prime.dvd_choose_self (by omega) (by omega)
  · rw [ite_eq_right prime]; obtain ⟨ht,hfail,hearly,_⟩ := first_failure n hn prime
    have hs := Nat.minFac_pos n
    have H := scan_first n 1 (n-1) n.minFac hs (by omega) (fun k lo hi ↦ hearly k lo hi) hfail
    simpa [Nat.sub_add_cancel hs] using H

end NumberTheory.BinomialPrimalityWitness
