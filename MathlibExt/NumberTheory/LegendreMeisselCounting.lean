/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import MathlibExt.NumberTheory.ArithmeticFunction.MoebiusCoprimeCount
import Mathlib.Tactic.Linarith

/-!
# Exact elementary prime counts by partial sieving

## References

* J. C. Lagarias, V. S. Miller and A. M. Odlyzko,
  [*Computing π(x): the Meissel–Lehmer method*](https://www-users.cse.umn.edu/~odlyzko/doc/arch/meissel.lehmer.troff),
  §§1–2, (1.1) and (2.1)–(2.4).
-/

namespace MetaMathlibExt

open Finset

private abbrev R (x y : ℕ) := (Icc 1 x).filter (primorial y).Coprime

/-- **Partial-sieve count.** For natural $x,y$, this counts the positive integers at most $x$
not divisible by any prime at most $y$. Thus one survives whenever $x\ge1$.

Source: J. C. Lagarias, V. S. Miller and A. M. Odlyzko,
[*Computing π(x): the Meissel–Lehmer method*](https://www-users.cse.umn.edu/~odlyzko/doc/arch/meissel.lehmer.troff),
§2, definition before (2.1); $y$ denotes the prime cutoff, not its index. -/
@[expose] public def legendreSiftedCount (x y : ℕ) : ℕ :=
  ((Icc 1 x).filter (primorial y).Coprime).card

private lemma survives {y n : ℕ} : (primorial y).Coprime n ↔
    ∀ p : ℕ, p.Prime → p ∣ n → y < p := by
  constructor
  · intro h p hp hd; by_contra! hle
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hp.dvd_primorial_iff.mpr hle,hd⟩ h
  · intro h; by_contra! H
    obtain ⟨p,hp,hd,hd'⟩ := Nat.Prime.not_coprime_iff_dvd.mp H
    exact (h p hp hd').not_ge (hp.dvd_primorial_iff.mp hd)

private abbrev bigPrimes (x y : ℕ) := x.primesLE \ y.primesLE
private abbrev composites (x y : ℕ) := (R x y).filter (fun n ↦ n ≠ 1 ∧ ¬n.Prime)

private lemma mem_big {x y p : ℕ} : p ∈ bigPrimes x y ↔ y < p ∧ p ≤ x ∧ p.Prime := by
  simp only [mem_sdiff,Nat.mem_primesLE]; by_cases h : p.Prime <;> simp [h]; omega

private lemma partition (x y : ℕ) (hx : 0 < x) (hy : y ≤ x) :
    legendreSiftedCount x y = 1 + (x.primeCounting-y.primeCounting) + (composites x y).card := by
  have hset : R x y = insert 1 (bigPrimes x y ∪ composites x y) := by
    ext n; rw [mem_insert,mem_union,mem_big]
    by_cases h1 : n=1
    · subst n; simp [R]; omega
    by_cases hp : n.Prime
    · have he : (primorial y).Coprime n ↔ y < n := by
        rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,hp.dvd_primorial_iff,not_le]
      simp [R,composites,he,h1,hp,mem_Icc,hp.one_le]
      tauto
    · simp [R,composites,h1,hp]
  have hnot : 1 ∉ bigPrimes x y ∪ composites x y := by
    simp [Nat.mem_primesLE,composites,Nat.not_prime_one]
  have hdis : Disjoint (bigPrimes x y) (composites x y) := by
    rw [disjoint_left]; intro p hp hc
    exact (mem_filter.mp hc).2.2 (mem_big.mp hp).2.2
  change (R x y).card = _
  rw [hset,card_insert_of_notMem hnot,card_union_of_disjoint hdis,
    card_sdiff_of_subset (Nat.primesLE_mono hy),Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]; omega

/-- **Legendre’s exact prime-counting identity.** For a positive integer $x$, let
$s=\lfloor\sqrt{x}\rfloor$
and $P$ be the product of the primes up to $s$. Then $\pi(x)-\pi(s)+1$ equals the sum of
$\mu(d)\lfloor x/d\rfloor$ over positive divisors $d$ of $P$.

Source: J. C. Lagarias, V. S. Miller and A. M. Odlyzko,
[*Computing π(x): the Meissel–Lehmer method*](https://www-users.cse.umn.edu/~odlyzko/doc/arch/meissel.lehmer.troff),
§1, (1.1), written as a sum over squarefree divisors. -/
public theorem legendre_prime_count_floor_sum {x : ℕ} (hx : 0 < x) :
    (x.primeCounting : ℤ) - x.sqrt.primeCounting + 1 =
      ∑ d ∈ (primorial x.sqrt).divisors, ArithmeticFunction.moebius d * ((x/d : ℕ) : ℤ) := by
  have hem : composites x x.sqrt = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr; intro n hn
    obtain ⟨hr,h1,hp⟩ := mem_filter.mp hn
    obtain ⟨hi,hcop⟩ := mem_filter.mp hr
    obtain ⟨hn₀,hnx⟩ := mem_Icc.mp hi
    have hgt := survives.mp hcop _ (Nat.minFac_prime h1) (Nat.minFac_dvd n)
    have hle := Nat.minFac_sq_le_self hn₀ hp
    exact hgt.not_ge (Nat.le_sqrt.mpr (by simpa only [← sq] using hle.trans hnx))
  have hs := partition x x.sqrt hx (Nat.sqrt_le_self _)
  rw [hem,card_empty,add_zero] at hs
  have he := ArithmeticFunction.card_filter_coprime_eq_sum_moebius_multiples (Icc 1 x)
    (primorial_ne_zero x.sqrt)
  change (legendreSiftedCount x x.sqrt : ℤ) = _ at he
  rw [hs,Nat.cast_add,Nat.cast_sub (Nat.monotone_primeCounting (Nat.sqrt_le_self _)),Nat.cast_one,
    add_comm] at he
  refine he.trans (sum_congr rfl fun d hd ↦ ?_)
  have eqn : (Icc 1 x).filter (fun j ↦ d ∣ j) = (range (x+1)).filter (fun j ↦ j ≠ 0 ∧ d ∣ j) := by
    ext j; simp only [mem_filter,mem_Icc,mem_range]; omega
  rw [eqn,Nat.card_multiples']

/-- **One step of the exact partial sieve.** For a prime $p$
and a natural $x$, sieving the positive integers
up to $x$ by primes below $p$ leaves the survivors at cutoff $p$
together with as many additional numbers
as survive at cutoff $p-1$ up to $\lfloor x/p\rfloor$.

Source: J. C. Lagarias, V. S. Miller and A. M. Odlyzko,
[*Computing π(x): the Meissel–Lehmer method*](https://www-users.cse.umn.edu/~odlyzko/doc/arch/meissel.lehmer.troff),
§2, recurrence (2.4). -/
public theorem legendre_sifted_step (x p : ℕ) (hp : p.Prime) :
    legendreSiftedCount x (p-1) = legendreSiftedCount x p + legendreSiftedCount (x/p) (p-1) := by
  let S := R x (p-1)
  have he n : (primorial p).Coprime n ↔ (primorial (p-1)).Coprime n ∧ ¬p ∣ n := by
    simp only [survives]; constructor
    · intro H; exact ⟨fun q hq hd ↦ by have := H q hq hd; omega,fun hd ↦ (H p hp hd).false⟩
    · rintro ⟨H,H'⟩ q hq hd
      have := H q hq hd; by_contra! h; exact H' (show p ∣ n by rwa [show p=q by omega])
  have hnew : S.filter (fun n ↦ ¬p ∣ n) = R x p := by
    ext n; simp only [S,R,mem_filter,he]; tauto
  have hcop : (primorial (p-1)).Coprime p := by
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,hp.dvd_primorial_iff]; have := hp.pos; omega
  have hcut : (S.filter (fun n ↦ p ∣ n)).card = (R (x/p) (p-1)).card := by
    symm; apply card_bij (fun j _ ↦ j*p)
    · intro j hj
      obtain ⟨hi,hj'⟩ := mem_filter.mp hj
      obtain ⟨hj₀,hjx⟩ := mem_Icc.mp hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.mul_pos hj₀ hp.pos,(Nat.le_div_iff_mul_le hp.pos).mp hjx⟩,
        Nat.coprime_mul_iff_right.mpr ⟨hj',hcop⟩⟩,dvd_mul_left _ _⟩
    · intro a _ b _ h; exact Nat.mul_right_cancel hp.pos h
    · intro j hj
      obtain ⟨hS,hd⟩ := mem_filter.mp hj
      obtain ⟨hi,hj'⟩ := mem_filter.mp hS
      obtain ⟨hj₀,hjx⟩ := mem_Icc.mp hi
      refine ⟨j/p,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hj₀ hd) hp.pos,
        Nat.div_le_div_right hjx⟩,hj'.coprime_dvd_right (Nat.div_dvd_of_dvd hd)⟩,
        Nat.div_mul_cancel hd⟩
  have H := card_filter_add_card_filter_not (s := S) (fun n ↦ p ∣ n)
  rw [hnew,hcut,add_comm] at H; exact H.symm


private lemma least_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    (p*q).minFac = p := by
  apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right ..))
  have hm := Nat.minFac_prime (n := p*q) (by have := hp.two_le; have := hq.two_le; nlinarith)
  rcases hm.dvd_mul.mp (Nat.minFac_dvd _) with hd|hd
  · exact ((Nat.prime_dvd_prime_iff_eq hm hp).mp hd).ge
  · exact ((Nat.prime_dvd_prime_iff_eq hm hq).mp hd).symm ▸ hpq

private abbrev pairs (x y : ℕ) :=
  (bigPrimes x.sqrt y).sigma (fun p ↦ bigPrimes (x/p) (p-1))

private lemma semiprime_count {x y : ℕ} (hx : x < (y + 1) ^ 3) :
    (pairs x y).card = (composites x y).card := by
  apply card_bij (fun (v : (p : ℕ) × ℕ) _ ↦ v.1*v.2)
  · rintro ⟨p,q⟩ hv
    obtain ⟨hp,hq⟩ := mem_sigma.mp hv
    change p ∈ bigPrimes x.sqrt y at hp
    change q ∈ bigPrimes (x/p) (p-1) at hq
    change p*q ∈ composites x y
    obtain ⟨hyp,hp',hp⟩ := mem_big.mp hp
    obtain ⟨hpq,hqx,hq⟩ := mem_big.mp hq
    have hqp : y < q := by omega
    have hc (r : ℕ) (hr : r.Prime) (hy : y < r) : (primorial y).Coprime r := by
      rw [Nat.coprime_comm,hr.coprime_iff_not_dvd,hr.dvd_primorial_iff]; omega
    have hprod : 1 < p*q := by have := hp.two_le; have := hq.two_le; nlinarith
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,?_⟩,
      Nat.coprime_mul_iff_right.mpr ⟨hc _ hp hyp,hc _ hq hqp⟩⟩,hprod.ne',
      Nat.not_prime_mul hp.ne_one hq.ne_one⟩
    simpa [mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hqx
  · rintro ⟨p,q⟩ h₁ ⟨r,s⟩ h₂ h
    obtain ⟨hp,hq⟩ := mem_sigma.mp h₁; obtain ⟨hr,hs⟩ := mem_sigma.mp h₂
    change p ∈ bigPrimes x.sqrt y at hp
    change q ∈ bigPrimes (x/p) (p-1) at hq
    change r ∈ bigPrimes x.sqrt y at hr
    change s ∈ bigPrimes (x/r) (r-1) at hs
    obtain ⟨_,_,hp⟩ := mem_big.mp hp; obtain ⟨hpq,_,hq⟩ := mem_big.mp hq
    obtain ⟨_,_,hr⟩ := mem_big.mp hr; obtain ⟨hrs,_,hs⟩ := mem_big.mp hs
    change p*q = r*s at h
    have e : p=r := by
      rw [← least_semiprime hp hq (by omega),h,least_semiprime hr hs (by omega)]
    subst r; have := Nat.mul_left_cancel hp.pos h; subst s; rfl
  · intro n hn
    obtain ⟨hR,hn₁,hnp⟩ := mem_filter.mp hn
    obtain ⟨hi,hcop⟩ := mem_filter.mp hR
    obtain ⟨hn₀,hnx⟩ := mem_Icc.mp hi
    let p := n.minFac; let q := n/p
    have hp : p.Prime := Nat.minFac_prime hn₁
    have hpn : p ∣ n := Nat.minFac_dvd _
    have hprod : p*q=n := Nat.mul_div_cancel' hpn
    have hpq : p ≤ q := Nat.minFac_le_div hn₀ hnp
    have hpy := survives.mp hcop p hp hpn
    have hq : q.Prime := by
      by_contra hnot
      have hq₂ : 2 ≤ q := hp.two_le.trans hpq
      have hr := Nat.minFac_prime (by omega : q ≠ 1)
      have hd : q.minFac ∣ n := hprod ▸ (Nat.minFac_dvd q).trans (dvd_mul_left _ _)
      have hl := survives.mp hcop _ hr hd
      have hh := Nat.minFac_sq_le_self (by omega : 0 < q) hnot
      have hr₂ : (y+1)^2 ≤ q := (Nat.pow_le_pow_left hl 2).trans hh
      have H := Nat.mul_le_mul hpy hr₂
      rw [hprod] at H
      nlinarith
    refine ⟨⟨p,q⟩,mem_sigma.mpr ?_,hprod⟩
    change p ∈ bigPrimes x.sqrt y ∧ q ∈ bigPrimes (x/p) (p-1)
    refine ⟨mem_big.mpr ⟨hpy,?_,hp⟩,mem_big.mpr ⟨by omega,?_,hq⟩⟩
    · exact Nat.le_sqrt.mpr ((Nat.mul_le_mul_left p hpq).trans (hprod.le.trans hnx))
    · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hprod.le.trans hnx)

/-- **Meissel’s semiprime correction.** Let $x,y$ be natural numbers with $0<x$, $y\le x$ and
$x<(y+1)^3$. The partial-sieve count is one plus $\pi(x)-\pi(y)$ plus the sum, over
primes $y<p\le\lfloor\sqrt x\rfloor$, of $\pi(\lfloor x/p\rfloor)-\pi(p-1)$.
Thus each surviving semiprime is counted once, including a square of a prime.

Source: J. C. Lagarias, V. S. Miller and A. M. Odlyzko,
[*Computing π(x): the Meissel–Lehmer method*](https://www-users.cse.umn.edu/~odlyzko/doc/arch/meissel.lehmer.troff),
§2, (2.1)–(2.3), with a cutoff for which no triple product survives. -/
public theorem meissel_semiprime_correction {x y : ℕ} (hx : 0 < x) (hy : y ≤ x)
    (hc : x < (y + 1) ^ 3) : legendreSiftedCount x y = 1 + (x.primeCounting - y.primeCounting) +
      ∑ p ∈ x.sqrt.primesLE \ y.primesLE, ((x/p).primeCounting - (p-1).primeCounting) := by
  rw [partition x y hx hy,← semiprime_count hc,Finset.card_sigma]
  congr 1
  apply sum_congr rfl; intro p hp
  obtain ⟨_,hle,hp⟩ := mem_big.mp hp
  have hpd : p ≤ x/p := (Nat.le_div_iff_mul_le hp.pos).mpr (Nat.le_sqrt.mp hle)
  rw [card_sdiff_of_subset (Nat.primesLE_mono (by omega : p-1 ≤ x/p))]
  simp

end MetaMathlibExt
