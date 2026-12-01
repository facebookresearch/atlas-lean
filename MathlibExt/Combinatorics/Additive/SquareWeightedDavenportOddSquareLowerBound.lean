/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
public import MathlibExt.Combinatorics.Additive.WeightedDavenport
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Lower bound for the square-weighted Davenport constant of an odd square

For an odd square $n \ge 2$, the square-weighted Davenport constant of $\mathbb Z_n$ is at
least five. Write $d$ for the radical of $n$. Proposition 17 supplies units $u,v$ whose
reduction has no nonzero-square-weighted zero-sum subsequence modulo any prime divisor of $n$.
The witness is the four-term sequence $(u,v,du,dv)$.

For a prime $p$ dividing $n$, first reduce a hypothetical weighted sum modulo $p$ to see that
the first two weight roots are divisible by $p$. Their squares therefore vanish modulo $p^2$.
Since $d$ is divisible by $p$ exactly once, the remaining terms, after cancellation of $p$,
force the last two roots to be divisible by $p$ as well. Dividing out $p^2$ and iterating
shows that each weight vanishes in the prime-power component.

## References

* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
  Sequences 27 (2024), Article 24.6.6, pp. 1–16, Theorem 26 (pp. 10–11), using Lemma 25
  (p. 10) and Proposition 17 (p. 8).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Paul2/paul2.pdf
* Santanu Mondal, Krishnendu Paul and Shameek Paul, *Extremal sequences for a weighted zero-sum
  constant*, INTEGERS 22 (2022), Article A93, pp. 1–16, Corollary 2 (p. 4), cited in the proof
  of Proposition 17. The latter is reused as `exists_pair_units_avoiding_prime_squareWeights`
  from `MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum`.
-/

namespace MetaMathlibExt

/-- **A prime divides both roots of a vanishing square-weighted pair.** Let $p$ be prime.
If $(u,v)$ has no nonzero-square-weighted zero-sum subsequence modulo $p$ and
$p$ divides $a^2u+b^2v$, then $p$ divides both $a$ and $b$. -/
public theorem dvd_roots_of_square_pair_sum {p u v a b : ℕ} [Fact p.Prime]
    (hpair : ¬ HasWeightedZeroSumSubseq (squareSet p) ![(u : ZMod p), (v : ZMod p)])
    (hsum : p ∣ a ^ 2 * u + b ^ 2 * v) : p ∣ a ∧ p ∣ b := by
  let w : Fin 2 → ZMod p := ![(a : ZMod p) ^ 2, (b : ZMod p) ^ 2]
  let t : Fin 2 → ZMod p := ![(u : ZMod p), (v : ZMod p)]
  let J := Finset.univ.filter fun i => w i ≠ 0
  have hzero : ∑ i, w i * t i = 0 := by
    simpa [w, t, Fin.sum_univ_two] using (ZMod.natCast_eq_zero_iff _ _).mpr hsum
  have hall (i : Fin 2) : w i = 0 := by
    by_contra hi
    apply hpair
    refine ⟨J, ⟨i, by simp [J, hi]⟩, w, ?_, ?_⟩
    · intro j hj
      refine mem_squareSet_iff.mpr ⟨(Finset.mem_filter.mp hj).2, ?_⟩
      fin_cases j
      · exact ⟨(a : ZMod p), rfl⟩
      · exact ⟨(b : ZMod p), rfl⟩
    · change (∑ j ∈ J, w j * t j) = 0
      rw [← hzero]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
        have : w j = 0 := by simpa [J] using hj
        simp [this]
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp (eq_zero_of_pow_eq_zero (hall 0)),
    (ZMod.natCast_eq_zero_iff _ _).mp (eq_zero_of_pow_eq_zero (hall 1))⟩

/-- **Prime-power divisibility for two scaled square pairs.** Let $p$ be prime, let $p$ not
divide $d$, and assume that $p \mid a^2u+b^2v$ forces $p$ to divide both roots for every
$a,b$. If $p^{2k}$ divides $a^2u+b^2v+pd(c^2u+e^2v)$, then $p^k$ divides all four roots. -/
public theorem pow_dvd_roots_of_two_scaled_square_pairs {p u v d : ℕ} (hp : p.Prime)
    (hd : ¬ p ∣ d)
    (hpair : ∀ a b : ℕ, p ∣ a ^ 2 * u + b ^ 2 * v → p ∣ a ∧ p ∣ b)
    (k a b c e : ℕ)
    (h : p ^ (k * 2) ∣ a ^ 2 * u + b ^ 2 * v + (p * d) * (c ^ 2 * u + e ^ 2 * v)) :
    p ^ k ∣ a ∧ p ^ k ∣ b ∧ p ^ k ∣ c ∧ p ^ k ∣ e := by
  induction k generalizing a b c e with
  | zero => simp
  | succ k ih =>
    have h₂ := (pow_dvd_pow p (show 2 ≤ (k + 1) * 2 by omega)).trans h
    have h₁ := (dvd_pow_self p two_ne_zero).trans h₂
    have hfirst := (Nat.dvd_add_iff_left ((dvd_mul_right p d).mul_right _)).mpr h₁
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := hpair a b hfirst
    -- The squares in the first pair now have a factor of `p²`.
    have hsplit :
        (p * a') ^ 2 * u + (p * b') ^ 2 * v + (p * d) * (c ^ 2 * u + e ^ 2 * v) =
          p * (p * (a' ^ 2 * u + b' ^ 2 * v) + d * (c ^ 2 * u + e ^ 2 * v)) := by ring
    rw [hsplit, pow_two, Nat.mul_dvd_mul_iff_left hp.pos] at h₂
    have hsecond := (Nat.dvd_add_iff_right (dvd_mul_right p _)).mpr h₂
    obtain ⟨⟨c', rfl⟩, ⟨e', rfl⟩⟩ := hpair c e ((hp.dvd_mul.mp hsecond).resolve_left hd)
    -- Both pairs scale by `p²`, leaving the same expression with smaller roots.
    have hsplit' :
        (p * a') ^ 2 * u + (p * b') ^ 2 * v + (p * d) * ((p * c') ^ 2 * u + (p * e') ^ 2 * v) =
          p ^ 2 * (a' ^ 2 * u + b' ^ 2 * v + (p * d) * (c' ^ 2 * u + e' ^ 2 * v)) := by ring
    rw [show (k + 1) * 2 = 2 + k * 2 by omega, pow_add, hsplit',
      Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)] at h
    simpa only [pow_succ', Nat.mul_dvd_mul_iff_left hp.pos] using ih a' b' c' e' h

/-- **The square-weighted Davenport constant of an odd square is at least five.** Let $n \ge 2$
be an odd perfect square, let $S(n)$ be the set of nonzero squares in $\mathbb{Z}_n$, and let $A$
be the set of integers $a$ with $0 \le a < n$ whose residue modulo $n$ lies in $S(n)$. Then the
$A$-weighted Davenport constant $D_{S(n)}$ of $\mathbb{Z}_n$ is at least $5$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Theorem 26. -/
public theorem weightedDavenport_squareSet_oddSquare_lowerBound (n : ℕ)
    (hn : 2 ≤ n) (hnOdd : Odd n) (hsquare : IsSquare n) :
    5 ≤ weightedDavenport (zmodWeightReps (squareSet n)) (ZMod n) := by
  have hn0 : n ≠ 0 := by omega
  let : NeZero n := ⟨hn0⟩
  obtain ⟨m, hm⟩ := hsquare
  obtain ⟨u, v, -, -, hpair⟩ := exists_pair_units_avoiding_prime_squareWeights n hn hnOdd
  let d := ∏ p ∈ n.primeFactors, p
  let t : Fin 4 → ℕ := ![u.val, v.val, d * u.val, d * v.val]
  let s : List (ZMod n) := [t 0, t 1, t 2, t 3]
  have hfree : IsWeightedZeroSumFree (zmodWeightReps (squareSet n)) s := by
    intro I hI a ha hsum
    have hget (i : Fin 4) : s.get i = (t i : ZMod n) := by fin_cases i <;> rfl
    -- Pad the chosen roots by zero outside the selected positions.
    have hroot (i : Fin 4) : ∃ r : ℕ,
        (r : ZMod n) ^ 2 = if i ∈ I then (a i : ZMod n) else 0 := by
      by_cases hi : i ∈ I
      · obtain ⟨-, y, hy⟩ := mem_squareSet_iff.mp (mem_zmodWeightReps.mp (ha i hi)).2
        exact ⟨y.val, by simp [hi, hy]⟩
      · exact ⟨0, by simp [hi]⟩
    choose r hr using hroot
    have hnat : n ∣ ∑ i, r i ^ 2 * t i := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      calc
        ((∑ i, r i ^ 2 * t i : ℕ) : ZMod n) = ∑ i, if i ∈ I then a i • s.get i else 0 := by
          simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, hr, hget, nsmul_eq_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
        _ = 0 := by rwa [Finset.sum_ite_mem, Finset.univ_inter]
    -- A selected nonzero weight gives a prime-power divisor on which its root does not vanish.
    obtain ⟨i, hi⟩ := hI
    have hmissing : ¬ m ∣ r i := by
      intro hmi
      have hzero : ((r i : ZMod n) ^ 2) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, hm, ← pow_two]
        exact pow_dvd_pow_of_dvd hmi 2
      exact (mem_squareSet_iff.mp (mem_zmodWeightReps.mp (ha i hi)).2).1
        ((ite_eq_left hi ▸ hr i).symm.trans hzero)
    rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hmissing
    push Not at hmissing
    obtain ⟨p, k, hp, hpk, hri⟩ := hmissing
    have hk : k ≠ 0 := by
      rintro rfl
      exact hri (by simp)
    have hpn : p ∣ n := by
      rw [hm]
      exact ((dvd_pow_self p hk).trans hpk).mul_right m
    have hpk2 : p ^ (k * 2) ∣ n := by
      rw [pow_mul, hm, ← pow_two]
      exact pow_dvd_pow_of_dvd hpk 2
    have hpd : p ∣ d := Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩)
    obtain ⟨d', hd⟩ := hpd
    have hd' : ¬ p ∣ d' := by
      intro h
      apply (Nat.squarefree_iff_prime_squarefree.mp (Nat.squarefree_prod_primeFactors n)) p hp
      change p * p ∣ d
      rw [hd]
      exact mul_dvd_mul_left p h
    have hred : (fun j : Fin 2 => (ZMod.cast (![u, v] j) : ZMod p)) =
        ![(u.val : ZMod p), (v.val : ZMod p)] := by
      funext j
      fin_cases j <;> exact ZMod.cast_eq_val _
    have hpair_p := hpair p hp hpn
    rw [hred] at hpair_p
    have hsplit : (∑ j, r j ^ 2 * t j) =
        r 0 ^ 2 * u.val + r 1 ^ 2 * v.val + (p * d') * (r 2 ^ 2 * u.val + r 3 ^ 2 * v.val) := by
      simp [t, Fin.sum_univ_succ, hd]
      ring
    have := Fact.mk hp
    have hdiv := hpk2.trans hnat
    rw [hsplit] at hdiv
    obtain ⟨h₀, h₁, h₂, h₃⟩ := pow_dvd_roots_of_two_scaled_square_pairs hp hd'
      (fun _ _ h => dvd_roots_of_square_pair_sum hpair_p h) k _ _ _ _ hdiv
    exact hri (by fin_cases i; exacts [h₀, h₁, h₂, h₃])
  have hlt := lt_weightedDavenport hfree
  change (4 : ℕ∞) < _ at hlt
  exact (ENat.add_one_le_iff (by simp : (4 : ℕ∞) ≠ ⊤)).mpr hlt

end MetaMathlibExt
