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
# Lower bounds for the square-weighted Davenport constant of an odd modulus

For an odd prime $p$ and a positive exponent $r$, a pair of units modulo $p^r$ has
no nonzero-square-weighted zero-sum subsequence if its reduction modulo $p$ has none.
The proof uses prime-power divisibility of the two square weights.

For an odd modulus $n \ge 2$, the pair $(u,v)$ of Proposition 17 gives a lower bound of three.
For each prime power dividing $n$, if a square-weighted sum of this pair vanishes modulo that
prime power, both weights vanish there.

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
  Sequences 27 (2024), Article 24.6.6, pp. 1–16, Theorems 19 (pp. 8–9) and 26 (pp. 10–11),
  using Proposition 17 and Lemma 18 (p. 8) and Lemma 25 (p. 10).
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

/- Apply the two-pair descent with one pair zero. For odd `r`, scale the sum by `p`
to reach the next even exponent, using the pair of scale `p` and the first pair zero. -/
private theorem pow_dvd_squares_of_square_pair_sum {p u v : ℕ} (hp : p.Prime)
    (hpair : ∀ a b : ℕ, p ∣ a ^ 2 * u + b ^ 2 * v → p ∣ a ∧ p ∣ b)
    (r a b : ℕ) (h : p ^ r ∣ a ^ 2 * u + b ^ 2 * v) : p ^ r ∣ a ^ 2 ∧ p ^ r ∣ b ^ 2 := by
  have hd : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
  rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hr : r = k * 2 := by omega
    have h' : p ^ (k * 2) ∣ a ^ 2 * u + b ^ 2 * v + (p * 1) * (0 ^ 2 * u + 0 ^ 2 * v) := by
      simpa only [hr, zero_pow two_ne_zero, zero_mul, add_zero, mul_zero] using h
    obtain ⟨ha, hb, -, -⟩ := pow_dvd_roots_of_two_scaled_square_pairs hp hd hpair k a b 0 0 h'
    rw [hr, pow_mul]
    exact ⟨pow_dvd_pow_of_dvd ha 2, pow_dvd_pow_of_dvd hb 2⟩
  · have hr : (k + 1) * 2 = r + 1 := by omega
    have h' : p ^ ((k + 1) * 2) ∣ 0 ^ 2 * u + 0 ^ 2 * v + (p * 1) * (a ^ 2 * u + b ^ 2 * v) := by
      simpa only [hr, pow_succ', zero_pow two_ne_zero, zero_mul, zero_add, mul_one] using
        Nat.mul_dvd_mul_left p h
    obtain ⟨-, -, ha, hb⟩ :=
      pow_dvd_roots_of_two_scaled_square_pairs hp hd hpair (k + 1) 0 0 a b h'
    have hle := pow_dvd_pow p (show r ≤ (k + 1) * 2 by omega)
    rw [pow_mul] at hle
    exact ⟨hle.trans (pow_dvd_pow_of_dvd ha 2), hle.trans (pow_dvd_pow_of_dvd hb 2)⟩

/-- **Square-weighted zero-sum free unit pairs lift to odd prime powers.** Let $p$ be an odd
prime, let $r \ge 1$, and let $x_1, x_2$ be units of $\mathbb{Z}_{p^r}$. Write $S(m)$ for the set
of nonzero squares in $\mathbb{Z}_m$, and say that a sequence $(y_i)$ in $\mathbb{Z}_m$ has an
$A$-weighted zero-sum subsequence when there are a non-empty set $J$ of indices and weights
$a_j \in A$ for $j \in J$ with $\sum_{j \in J} a_j y_j = 0$. If the reduction
$(\bar x_1, \bar x_2)$ of $(x_1, x_2)$ modulo $p$ has no $S(p)$-weighted zero-sum subsequence,
then $(x_1, x_2)$ has no $S(p^r)$-weighted zero-sum subsequence.

The paper rules out an $S(p)$-weighted zero sum of the full reduced pair. This is equivalent here:
the reductions of units are units, and a singleton unit cannot cancel with a nonzero weight.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Lemma 18. -/
public theorem no_squareWeightedSubseq_pair_of_reduction (p r : ℕ)
    (hp : p.Prime) (hpOdd : Odd p) (hr : 0 < r) (S : Fin 2 → ZMod (p ^ r))
    (hunit : ∀ i, IsUnit (S i))
    (hred : ¬HasWeightedZeroSumSubseq (squareSet p)
      (fun i => (ZMod.cast (S i) : ZMod p))) :
    ¬HasWeightedZeroSumSubseq (squareSet (p ^ r)) S := by
  classical
  let : NeZero (p ^ r) := ⟨pow_ne_zero _ hpOdd.pos.ne'⟩
  let : Fact p.Prime := ⟨hp⟩
  intro h
  obtain ⟨J, hJ, w, hw, hsum⟩ := hasWeightedZeroSumSubseq_iff.mp h
  -- A singleton sum cannot vanish: the entry is a unit and its weight is nonzero.
  have hnot_singleton : J.card ≠ 1 := by
    intro hcard
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [Finset.sum_singleton] at hsum
    exact (mem_squareSet_iff.mp (hw i (Finset.mem_singleton_self i))).1
      ((hunit i).mul_left_eq_zero.mp hsum)
  have hfull : J = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hpos := Finset.card_pos.mpr hJ
    have hle := Finset.card_le_univ J
    simp only [Fintype.card_fin] at hle ⊢
    omega
  subst J
  have hroot (i : Fin 2) : ∃ a : ℕ, (a : ZMod (p ^ r)) ^ 2 = w i := by
    obtain ⟨-, y, hy⟩ := mem_squareSet_iff.mp (hw i (Finset.mem_univ i))
    exact ⟨y.val, by simp [hy]⟩
  choose a ha using hroot
  have hd : p ^ r ∣ a 0 ^ 2 * (S 0).val + a 1 ^ 2 * (S 1).val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Fin.sum_univ_two, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      ZMod.natCast_zmod_val, ha] using hsum
  let f := ZMod.castHom (dvd_pow_self p hr.ne') (ZMod p)
  have hcast : (fun i : Fin 2 => (ZMod.cast (S i) : ZMod p)) =
      ![((S 0).val : ZMod p), ((S 1).val : ZMod p)] := by
    funext i
    change f (S i) = _
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    fin_cases i <;> rfl
  rw [hcast] at hred
  obtain ⟨h₀, -⟩ := pow_dvd_squares_of_square_pair_sum hp
    (fun _ _ => dvd_roots_of_square_pair_sum hred) r _ _ hd
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h₀
  rw [Nat.cast_pow, ha] at hz
  exact (mem_squareSet_iff.mp (hw 0 (Finset.mem_univ 0))).1 hz

/-- **The square-weighted Davenport constant of an odd modulus is at least three.** Let $n \ge 2$
be odd, let $S(n)$ be the set of nonzero squares in $\mathbb{Z}_n$, and let $A$ be the set of
integers $a$ with $0 \le a < n$ whose residue modulo $n$ lies in $S(n)$. Then the $A$-weighted
Davenport constant $D_{S(n)}$ of $\mathbb{Z}_n$ is at least $3$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Theorem 19. -/
public theorem weightedDavenport_squareSet_odd_lowerBound (n : ℕ)
    (hn : 2 ≤ n) (hnOdd : Odd n) :
    3 ≤ weightedDavenport (zmodWeightReps (squareSet n)) (ZMod n) := by
  classical
  let : NeZero n := ⟨by omega⟩
  obtain ⟨u, v, -, -, hpair⟩ := exists_pair_units_avoiding_prime_squareWeights n hn hnOdd
  let S := [u, v]
  have hfree : IsWeightedZeroSumFree (zmodWeightReps (squareSet n)) S := by
    by_contra hfree
    obtain ⟨J, hJ, w, hw, hsum⟩ := not_isWeightedZeroSumFree_iff_exists_zmod_weights.mp hfree
    -- Pad missing positions by zero so the same argument handles each possible support.
    have hroot (i : Fin 2) : ∃ a : ℕ, (a : ZMod n) ^ 2 = if i ∈ J then w i else 0 := by
      by_cases hi : i ∈ J
      · obtain ⟨-, y, hy⟩ := mem_squareSet_iff.mp (hw i hi)
        exact ⟨y.val, by simp [hi, hy]⟩
      · exact ⟨0, by simp [hi]⟩
    choose a ha using hroot
    have hsum' : n ∣ a 0 ^ 2 * u.val + a 1 ^ 2 * v.val := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      calc
        _ = ∑ i : Fin 2, (a i : ZMod n) ^ 2 * S.get i := by
          simp only [Fin.sum_univ_two, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
            ZMod.natCast_zmod_val]
          rfl
        _ = 0 := by
          simp only [ha, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
          exact hsum
    have hdiv (p r : ℕ) (hp : p.Prime) (hpr : p ^ r ∣ n) :
        p ^ r ∣ a 0 ^ 2 ∧ p ^ r ∣ a 1 ^ 2 := by
      by_cases hr : r = 0
      · simp [hr]
      let : Fact p.Prime := ⟨hp⟩
      have hp' := hpair p hp ((dvd_pow_self p hr).trans hpr)
      have hcast : (fun i : Fin 2 => (ZMod.cast (![u, v] i) : ZMod p)) =
          ![(u.val : ZMod p), (v.val : ZMod p)] := by
        funext i
        fin_cases i <;> exact ZMod.cast_eq_val _
      rw [hcast] at hp'
      exact pow_dvd_squares_of_square_pair_sum hp (fun _ _ => dvd_roots_of_square_pair_sum hp')
        r _ _ (hpr.trans hsum')
    obtain ⟨i, hi⟩ := hJ
    have hvanish : n ∣ a i ^ 2 := by
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro p r hp hpr
      fin_cases i
      · exact (hdiv p r hp hpr).1
      · exact (hdiv p r hp hpr).2
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hvanish
    rw [Nat.cast_pow, ha, ite_eq_left hi] at hz
    exact (mem_squareSet_iff.mp (hw i hi)).1 hz
  have hlt := lt_weightedDavenport hfree
  change (2 : ℕ∞) < _ at hlt
  exact (ENat.add_one_le_iff (by simp : (2 : ℕ∞) ≠ ⊤)).mpr hlt

/-- **Three-term sequences without square-weighted zero-sum subsequences.** Let $p$ be a prime and
$r$ a nonzero even natural number, and write $S(m)$ for the set of nonzero squares in
$\mathbb{Z}/m\mathbb{Z}$. Let $z_1, z_2$ be units of $\mathbb{Z}/p^2\mathbb{Z}$ whose reduction
$(z_1 \bmod p, z_2 \bmod p)$ is not an $S(p)$-weighted zero-sum sequence. Let $T = (x_1, x_2, y_1)$
be a sequence in $\mathbb{Z}/p^r\mathbb{Z}$ whose reduction modulo $p^2$ is $(z_1, z_2, p)$. Then
$T$ has no $S(p^r)$-weighted zero-sum subsequence.

The paper states the lemma for sequences of units modulo $p^r$, which no $y_1$ reducing to the
nonunit $p$ can be; following the paper's proof and its application in Theorem 12, the sequence is
taken in $\mathbb{Z}/p^r\mathbb{Z}$. Then $x_1, x_2$ are automatically units, since $z_1, z_2$ are.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Lemma 11. -/
public theorem no_squareWeightedSubseq_pair_and_prime_of_reduction (p r : ℕ)
    (hp : p.Prime) (hr0 : r ≠ 0) (hrEven : Even r) (z : Fin 2 → ZMod (p ^ 2))
    (hz : ∀ i, IsUnit (z i))
    (hzred : ¬HasWeightedZeroSum (squareSet p) (fun i => (ZMod.cast (z i) : ZMod p)))
    (S : Fin 3 → ZMod (p ^ r))
    (hS : ∀ i, (ZMod.cast (S i) : ZMod (p ^ 2)) = ![z 0, z 1, (p : ZMod (p ^ 2))] i) :
    ¬HasWeightedZeroSumSubseq (squareSet (p ^ r)) S := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨k, hk⟩ := hrEven
  have hrk : r = k * 2 := by omega
  have hpp : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  let red := ZMod.castHom hpp (ZMod p)
  have hred₂ (i : Fin 2) : ((S i.castSucc).val : ZMod (p ^ 2)) = z i := by
    fin_cases i
    · exact (ZMod.cast_eq_val (S 0)).symm.trans (hS 0)
    · exact (ZMod.cast_eq_val (S 1)).symm.trans (hS 1)
  have hred (i : Fin 2) : ((S i.castSucc).val : ZMod p) = red (z i) := by
    simpa only [map_natCast] using congrArg red (hred₂ i)
  let t : Fin 2 → ZMod p := ![((S 0).val : ZMod p), ((S 1).val : ZMod p)]
  have ht (i : Fin 2) : t i = red (z i) := by
    fin_cases i
    · exact hred 0
    · exact hred 1
  -- A singleton cannot cancel a unit, so a nonempty zero-sum support must be the full pair.
  have hpair : ¬HasWeightedZeroSumSubseq (squareSet p) t := by
    rintro ⟨J, ⟨j, hj⟩, a, ha, hsum⟩
    have hmem (i : Fin 2) : i ∈ J := by
      by_contra hi
      have hJ : J = {j} := by
        ext l
        simp only [Finset.mem_singleton]
        refine ⟨fun hl => ?_, fun hl => hl ▸ hj⟩
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        have hli : l ≠ i := fun h => hi (h ▸ hl)
        omega
      rw [hJ, Finset.sum_singleton] at hsum
      have htj : IsUnit (t j) := by rw [ht]; exact (hz j).map red
      exact (mem_squareSet_iff.mp (ha j hj)).1 ((mul_eq_zero.mp hsum).resolve_right htj.ne_zero)
    exact hzred ⟨a, fun i => ha i (hmem i), by
      simpa only [Finset.eq_univ_of_forall hmem, ht, red, ZMod.castHom_apply] using hsum⟩
  -- Express the third coefficient as `p * d` times the first unit, with `p ∤ d`.
  have hS0 : IsUnit (S 0) := by
    have hcop : (S 0).val.Coprime (p ^ 2) := (ZMod.isUnit_iff_coprime _ _).mp (by
      change IsUnit (((S (0 : Fin 2).castSucc).val : ℕ) : ZMod (p ^ 2))
      rw [hred₂ 0]
      exact hz 0)
    have hcop' := (Nat.coprime_pow_right_iff (by omega : 0 < r) _ _).mpr
      ((Nat.coprime_pow_right_iff (by decide : 0 < 2) _ _).mp hcop)
    simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime _ _).mpr hcop'
  obtain ⟨u, hu⟩ := hS0
  have hS2 : ((S 2).val : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) :=
    (ZMod.cast_eq_val (S 2)).symm.trans (hS 2)
  have hpS2 : p ∣ (S 2).val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [map_natCast, ZMod.natCast_self] using congrArg red hS2
  obtain ⟨q, hq⟩ := hpS2
  let d := ((q : ZMod (p ^ r)) * ↑u⁻¹).val
  have hscale : S 2 = (p : ZMod (p ^ r)) * d * S 0 := by
    calc
      S 2 = (p : ZMod (p ^ r)) * q := by rw [← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]
      _ = _ := by
        dsimp only [d]
        rw [ZMod.natCast_zmod_val, ← hu]
        simp [mul_assoc]
  have hd : ¬ p ∣ d := by
    rintro ⟨e, he⟩
    have hzero : (p : ZMod (p ^ 2)) * d = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, he, pow_two, ← mul_assoc]
      exact dvd_mul_right _ _
    let f := ZMod.castHom (pow_dvd_pow p (show 2 ≤ r by omega)) (ZMod (p ^ 2))
    have hf : f (S 2) = (p : ZMod (p ^ 2)) := by
      simpa only [f, ZMod.castHom_apply, ZMod.cast_eq_val] using hS2
    have hpzero : (p : ZMod (p ^ 2)) = 0 := by
      rw [← hf, hscale, map_mul, map_mul, map_natCast, map_natCast, hzero, zero_mul]
    have hlt : p < p ^ 2 := by
      have hle := Nat.mul_le_mul_left p hp.two_le
      rw [Nat.mul_two, ← pow_two] at hle
      have := hp.pos
      omega
    exact Nat.not_dvd_of_pos_of_lt hp.pos hlt ((ZMod.natCast_eq_zero_iff _ _).mp hpzero)
  rintro ⟨J, hJ, a, ha, hsum⟩
  -- Pad omitted positions with zero roots before applying the two-pair descent with fourth root 0.
  have hroot (i : Fin 3) : ∃ w : ℕ,
      (w : ZMod (p ^ r)) ^ 2 = if i ∈ J then a i else 0 := by
    by_cases hi : i ∈ J
    · obtain ⟨-, y, hy⟩ := mem_squareSet_iff.mp (ha i hi)
      exact ⟨y.val, by simp [hi, hy]⟩
    · exact ⟨0, by simp [hi]⟩
  choose w hw using hroot
  let c : Fin 3 → ℕ := ![(S 0).val, (S 1).val, (p * d) * (S 0).val]
  have hc (i : Fin 3) : (c i : ZMod (p ^ r)) = S i := by
    fin_cases i
    · exact ZMod.natCast_zmod_val _
    · exact ZMod.natCast_zmod_val _
    · change (((p * d) * (S 0).val : ℕ) : ZMod (p ^ r)) = S 2
      rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val (S 0)]
      exact hscale.symm
  have hnat : p ^ r ∣ ∑ i, w i ^ 2 * c i := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    calc
      ((∑ i, w i ^ 2 * c i : ℕ) : ZMod (p ^ r)) = ∑ i, if i ∈ J then a i * S i else 0 := by
        simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, hw, hc]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      _ = 0 := by rwa [Finset.sum_ite_mem, Finset.univ_inter]
  have hsplit : (∑ i, w i ^ 2 * c i) =
      w 0 ^ 2 * (S 0).val + w 1 ^ 2 * (S 1).val +
        (p * d) * (w 2 ^ 2 * (S 0).val + (0 : ℕ) ^ 2 * (S 1).val) := by
    simp [c, Fin.sum_univ_succ]
    ring
  rw [hrk, hsplit] at hnat
  obtain ⟨h₀, h₁, h₂, -⟩ := pow_dvd_roots_of_two_scaled_square_pairs hp hd
    (fun _ _ h => dvd_roots_of_square_pair_sum hpair h) k _ _ _ 0 hnat
  obtain ⟨i, hi⟩ := hJ
  have hwi : p ^ k ∣ w i := by fin_cases i; exacts [h₀, h₁, h₂]
  have hzero : ((w i : ZMod (p ^ r)) ^ 2) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, hrk, pow_mul]
    exact pow_dvd_pow_of_dvd hwi 2
  exact (mem_squareSet_iff.mp (ha i hi)).1 ((ite_eq_left hi ▸ hw i).symm.trans hzero)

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
