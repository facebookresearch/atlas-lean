/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.OesterleProductLowerBound

/-!
# Oesterlé's table of lower bounds for his product

The factor $1 - \lfloor 2\sqrt p \rfloor / (p + 1)$ of Oesterlé's product is $\tfrac13$,
$\tfrac14$, $\tfrac13$, $\tfrac38$ at $p = 2, 3, 5, 7$ and at least $\tfrac12$ at every other
prime. So the product over a set of at most $k$ primes is at least `OesterleTwoAdic.tableBound k`:
$1, \tfrac14, \tfrac1{12}, \tfrac1{36}$ for $k = 0, 1, 2, 3$ and $\tfrac16\, 2^{-k}$ for $k \ge 4$
(`MetaMathlibExt.OesterleTwoAdic.tableBound_le_prod_factor`). These are the constants of
Oesterlé's 2-adic consequences of his Théorème 1 (`OesterleTheoremOneTwoAdic`).
-/

set_option autoImplicit false

@[expose] public section

namespace MetaMathlibExt

namespace OesterleTwoAdic

/-- Oesterlé's table of lower bounds: the least value of the product of
$1 - \lfloor 2\sqrt p \rfloor / (p + 1)$ over a set of at most $k$ primes, namely $1$,
$\tfrac14$, $\tfrac1{12}$, $\tfrac1{36}$ for $k = 0, 1, 2, 3$ and
$\tfrac16 \left(\tfrac12\right)^k$ for $k \ge 4$ (`tableBound_le_prod_factor`). -/
noncomputable def tableBound : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 4
  | 2 => 1 / 12
  | 3 => 1 / 36
  | k + 4 => 1 / 6 * (1 / 2) ^ (k + 4)

/-- `⌊2√n⌋ = k` when `k² ≤ 4n < (k + 1)²`. -/
private theorem floor_two_mul_sqrt_natCast_eq (n k : ℕ) (h1 : k ^ 2 ≤ 4 * n)
    (h2 : 4 * n < (k + 1) ^ 2) : ⌊2 * Real.sqrt n⌋ = k := by
  have hs : 2 * Real.sqrt n = Real.sqrt (4 * n) := by
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [Int.floor_eq_iff, hs]
  constructor
  · push_cast
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast h1
  · push_cast
    rw [Real.sqrt_lt' (by positivity)]
    exact_mod_cast h2

/-- The floor `⌊2√n⌋` is nonnegative and its square is at most `4n`. -/
private theorem floor_two_mul_sqrt_natCast_sq_le (n : ℕ) :
    0 ≤ ⌊2 * Real.sqrt n⌋ ∧ ⌊2 * Real.sqrt n⌋ ^ 2 ≤ 4 * (n : ℤ) := by
  have h0 : (0 : ℝ) ≤ 2 * Real.sqrt n := by positivity
  have hk0 : 0 ≤ ⌊2 * Real.sqrt n⌋ := Int.floor_nonneg.2 h0
  refine ⟨hk0, ?_⟩
  have hk : (⌊2 * Real.sqrt n⌋ : ℝ) ≤ 2 * Real.sqrt n := Int.floor_le _
  have hk0' : (0 : ℝ) ≤ (⌊2 * Real.sqrt n⌋ : ℝ) := by exact_mod_cast hk0
  have hsq : ((⌊2 * Real.sqrt n⌋ : ℝ)) ^ 2 ≤ (2 * Real.sqrt n) ^ 2 := pow_le_pow_left₀ hk0' hk 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  exact_mod_cast (show ((⌊2 * Real.sqrt n⌋ : ℝ)) ^ 2 ≤ 4 * (n : ℝ) by linarith)

/-- The factor `1 - ⌊2√n⌋/(n + 1)` is at least `1/2` for `n ≥ 11`. -/
private theorem half_le_floor_sqrt_factor (n : ℕ) (hn : 11 ≤ n) :
    1 / 2 ≤ 1 - (⌊2 * Real.sqrt n⌋ : ℝ) / ((n : ℝ) + 1) := by
  obtain ⟨hk0, hk⟩ := floor_two_mul_sqrt_natCast_sq_le n
  have hle : 2 * ⌊2 * Real.sqrt n⌋ ≤ (n : ℤ) + 1 := by
    by_contra h
    push Not at h
    have hn' : (11 : ℤ) ≤ n := by exact_mod_cast hn
    have h2 : (n : ℤ) + 2 ≤ 2 * ⌊2 * Real.sqrt n⌋ := by omega
    have h3 : ((n : ℤ) + 2) ^ 2 ≤ (2 * ⌊2 * Real.sqrt n⌋) ^ 2 :=
      pow_le_pow_left₀ (by omega) h2 2
    rcases eq_or_lt_of_le hn' with h11 | h12
    · have h7 : 7 ≤ ⌊2 * Real.sqrt n⌋ := by omega
      nlinarith
    · nlinarith
  have hle' : 2 * (⌊2 * Real.sqrt n⌋ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hle
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have : (⌊2 * Real.sqrt n⌋ : ℝ) / ((n : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ hpos]
    linarith
  linarith

/-- A prime other than `2`, `3`, `5` and `7` is at least `11`. -/
private theorem eleven_le_of_prime_of_ne {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3)
    (h5 : p ≠ 5) (h7 : p ≠ 7) : 11 ≤ p := by
  by_contra h
  push Not at h
  interval_cases p <;> first
    | exact absurd hp (by decide) | exact (h2 rfl).elim | exact (h3 rfl).elim
    | exact (h5 rfl).elim | exact (h7 rfl).elim

/-- The factor `1 - ⌊2√p⌋/(p + 1)` is at least `1/3` at every prime `p ≠ 3`: it is `1/3`, `1/3`,
`3/8` at `p = 2, 5, 7` and at least `1/2` from `11` on. -/
private theorem third_le_floor_sqrt_factor {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) :
    1 / 3 ≤ 1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1) := by
  by_cases h2 : p = 2
  · subst h2; rw [floor_two_mul_sqrt_natCast_eq 2 2 (by norm_num) (by norm_num)]; norm_num
  by_cases h5 : p = 5
  · subst h5; rw [floor_two_mul_sqrt_natCast_eq 5 4 (by norm_num) (by norm_num)]; norm_num
  by_cases h7 : p = 7
  · subst h7; rw [floor_two_mul_sqrt_natCast_eq 7 5 (by norm_num) (by norm_num)]; norm_num
  have := half_le_floor_sqrt_factor p (eleven_le_of_prime_of_ne hp h2 h3 h5 h7)
  linarith

/-- The lower bound for the factor at a prime `p`, doubled: `2/3`, `1/2`, `2/3`, `3/4` at
`p = 2, 3, 5, 7`, and `1` otherwise. -/
private noncomputable def doubledLowerFactor (p : ℕ) : ℝ :=
  if p = 2 then 2 / 3 else if p = 3 then 1 / 2 else if p = 5 then 2 / 3 else
    if p = 7 then 3 / 4 else 1

private theorem doubledLowerFactor_nonneg (p : ℕ) : 0 ≤ doubledLowerFactor p := by
  unfold doubledLowerFactor; split_ifs <;> norm_num

private theorem doubledLowerFactor_le_one (p : ℕ) : doubledLowerFactor p ≤ 1 := by
  unfold doubledLowerFactor; split_ifs <;> norm_num

private theorem doubledLowerFactor_le {p : ℕ} (hp : p.Prime) :
    doubledLowerFactor p ≤ 2 * (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1)) := by
  unfold doubledLowerFactor
  split_ifs with h2 h3 h5 h7
  · subst h2; rw [floor_two_mul_sqrt_natCast_eq 2 2 (by norm_num) (by norm_num)]; norm_num
  · subst h3; rw [floor_two_mul_sqrt_natCast_eq 3 3 (by norm_num) (by norm_num)]; norm_num
  · subst h5; rw [floor_two_mul_sqrt_natCast_eq 5 4 (by norm_num) (by norm_num)]; norm_num
  · subst h7; rw [floor_two_mul_sqrt_natCast_eq 7 5 (by norm_num) (by norm_num)]; norm_num
  · have := half_le_floor_sqrt_factor p (eleven_le_of_prime_of_ne hp h2 h3 h5 h7)
    linarith

/-- The lower bound for the factor at a prime `p`, tripled: `3/4` at `p = 3` and `1` otherwise. -/
private noncomputable def tripledLowerFactor (p : ℕ) : ℝ :=
  if p = 3 then 3 / 4 else 1

private theorem tripledLowerFactor_nonneg (p : ℕ) : 0 ≤ tripledLowerFactor p := by
  unfold tripledLowerFactor; split_ifs <;> norm_num

private theorem tripledLowerFactor_le {p : ℕ} (hp : p.Prime) :
    tripledLowerFactor p ≤ 3 * (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1)) := by
  unfold tripledLowerFactor
  split_ifs with h3
  · subst h3; rw [floor_two_mul_sqrt_natCast_eq 3 3 (by norm_num) (by norm_num)]; norm_num
  · have := third_le_floor_sqrt_factor hp h3
    linarith

/-- **Fowler's product bound for a finite set of primes.** For a finite set $P$ of primes,
$$\prod_{p \in P} \left(1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}\right)
  \ge \frac16 \left(\frac12\right)^{|P|}.$$
The factors are $\tfrac13$, $\tfrac14$, $\tfrac13$, $\tfrac38$ at $p = 2, 3, 5, 7$ and at least
$\tfrac12$ at every other prime, and $\tfrac13 \cdot \tfrac14 \cdot \tfrac13 \cdot \tfrac38 =
\tfrac1{6} \left(\tfrac12\right)^4$.

Source: Guy Fowler, *Some uniform effective results on André–Oort for sums of powers in*
$\mathbb{C}^n$, Math. Proc. Cambridge Philos. Soc. 180 (2026), 607–641, read in the preprint
arXiv:2405.06456v2, proof of Proposition 2.6, p. 8; the factor values are Oesterlé's,
*Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exp. 631,
Astérisque 121–122 (1985), 309–323, pp. 310–311. -/
theorem sixth_mul_half_pow_card_le_prod_floor_sqrt (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (1 / 6 : ℝ) * (1 / 2) ^ P.card ≤
      ∏ p ∈ P, (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1)) := by
  set f : ℕ → ℝ := fun p => 1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1) with hf
  have hsplit : ∏ p ∈ P, f p = (1 / 2) ^ P.card * ∏ p ∈ P, (2 * f p) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← mul_assoc, ← mul_pow]
    norm_num
  have hcmp : ∏ p ∈ P, doubledLowerFactor p ≤ ∏ p ∈ P, (2 * f p) :=
    Finset.prod_le_prod₀ (fun p _ => doubledLowerFactor_nonneg p)
      (fun p hp => doubledLowerFactor_le (hP p hp))
  set S : Finset ℕ := {2, 3, 5, 7} with hS
  have hSval : ∏ p ∈ S, doubledLowerFactor p = 1 / 6 := by
    simp [hS, doubledLowerFactor]
    norm_num
  have hPS : ∏ p ∈ P, doubledLowerFactor p = ∏ p ∈ P ∩ S, doubledLowerFactor p := by
    refine (Finset.prod_subset Finset.inter_subset_left fun p hp hn => ?_).symm
    have hpS : p ∉ S := fun h => hn (Finset.mem_inter.2 ⟨hp, h⟩)
    simp only [hS, Finset.mem_insert, Finset.mem_singleton, not_or] at hpS
    obtain ⟨h2, h3, h5, h7⟩ := hpS
    simp [doubledLowerFactor, h2, h3, h5, h7]
  have hsub : P ∩ S ⊆ S := Finset.inter_subset_right
  have hsd := Finset.prod_sdiff (f := doubledLowerFactor) hsub
  have hle1 : ∏ p ∈ S \ (P ∩ S), doubledLowerFactor p ≤ 1 :=
    Finset.prod_le_one₀ (fun p _ => doubledLowerFactor_nonneg p)
      (fun p _ => doubledLowerFactor_le_one p)
  have hnn : 0 ≤ ∏ p ∈ P ∩ S, doubledLowerFactor p :=
    Finset.prod_nonneg fun p _ => doubledLowerFactor_nonneg p
  have hsixth : 1 / 6 ≤ ∏ p ∈ P, doubledLowerFactor p := by
    rw [hPS, ← hSval, ← hsd]
    nlinarith
  rw [hsplit]
  have hpow : (0 : ℝ) ≤ (1 / 2) ^ P.card := by positivity
  rw [mul_comm (1 / 6 : ℝ)]
  exact mul_le_mul_of_nonneg_left (hsixth.trans hcmp) hpow

/-- **The product bound for small sets of primes.** For a finite set $P$ of primes,
$$\prod_{p \in P} \left(1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}\right)
  \ge \frac34 \left(\frac13\right)^{|P|}.$$
The factor is $\tfrac14$ at $p = 3$ and at least $\tfrac13$ at every other prime ($\tfrac13$,
$\tfrac13$, $\tfrac38$ at $p = 2, 5, 7$ and at least $\tfrac12$ from $11$ on). For $|P| = 1, 2, 3$
this is Oesterlé's $\tfrac14$, $\tfrac1{12}$, $\tfrac1{36}$.

Source: Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire
Bourbaki exp. 631, Astérisque 121–122 (1985), 309–323, pp. 310–311, for the values of the factors
at $p = 2, 3, 5, 7$ and the bound $\tfrac12$ for $p \ge 11$. -/
theorem three_quarters_mul_third_pow_card_le_prod_floor_sqrt (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    (3 / 4 : ℝ) * (1 / 3) ^ P.card ≤
      ∏ p ∈ P, (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1)) := by
  set f : ℕ → ℝ := fun p => 1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1) with hf
  have hsplit : ∏ p ∈ P, f p = (1 / 3) ^ P.card * ∏ p ∈ P, (3 * f p) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← mul_assoc, ← mul_pow]
    norm_num
  have hcmp : ∏ p ∈ P, tripledLowerFactor p ≤ ∏ p ∈ P, (3 * f p) :=
    Finset.prod_le_prod₀ (fun p _ => tripledLowerFactor_nonneg p)
      (fun p hp => tripledLowerFactor_le (hP p hp))
  have hq : 3 / 4 ≤ ∏ p ∈ P, tripledLowerFactor p := by
    by_cases h3 : 3 ∈ P
    · rw [← Finset.mul_prod_erase P _ h3]
      have hrest : ∏ p ∈ P.erase 3, tripledLowerFactor p = 1 :=
        Finset.prod_eq_one fun p hp => by
          simp [tripledLowerFactor, Finset.ne_of_mem_erase hp]
      rw [hrest]
      simp [tripledLowerFactor]
    · have hall : ∏ p ∈ P, tripledLowerFactor p = 1 :=
        Finset.prod_eq_one fun p hp => by
          have hp3 : p ≠ 3 := fun h => h3 (h ▸ hp)
          simp [tripledLowerFactor, hp3]
      rw [hall]
      norm_num
  rw [hsplit]
  have hpow : (0 : ℝ) ≤ (1 / 3) ^ P.card := by positivity
  rw [mul_comm (3 / 4 : ℝ)]
  exact mul_le_mul_of_nonneg_left (hq.trans hcmp) hpow

/-- `tableBound k` is positive. -/
theorem tableBound_pos (k : ℕ) : 0 < tableBound k := by
  match k with
  | 0 => norm_num [tableBound]
  | 1 => norm_num [tableBound]
  | 2 => norm_num [tableBound]
  | 3 => norm_num [tableBound]
  | k + 4 =>
    rw [tableBound]
    positivity

/-- **Oesterlé's table.** For a finite set $P$ of at most $k$ primes,
$$\mathrm{tableBound}(k) \le
  \prod_{p \in P} \left(1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}\right),$$
where $\mathrm{tableBound}(k)$ is $1, \tfrac14, \tfrac1{12}, \tfrac1{36}$ for $k = 0, 1, 2, 3$ and
$\tfrac16 \left(\tfrac12\right)^k$ for $k \ge 4$: the product of the $k$ smallest values
$\tfrac14, \tfrac13, \tfrac13, \tfrac38, \tfrac12, \tfrac12, \ldots$ of the factors.

Source: Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire
Bourbaki exp. 631, Astérisque 121–122 (1985), 309–323, pp. 310–311, whose factors at
$p = 2, 3, 5, 7$ and bound for $p \ge 11$ give the constants $1, 4, 12, 36$ of his implications;
for $k \ge 4$, Guy Fowler, arXiv:2405.06456v2, proof of Proposition 2.6, p. 8. -/
theorem tableBound_le_prod_factor (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {k : ℕ}
    (hk : P.card ≤ k) :
    tableBound k ≤ ∏ p ∈ P, (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1)) := by
  have key3 : ∀ j : ℕ, P.card ≤ j → (3 / 4 : ℝ) * (1 / 3) ^ j ≤
      ∏ p ∈ P, (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1)) := fun j hj =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj)
      (by norm_num)).trans (three_quarters_mul_third_pow_card_le_prod_floor_sqrt P hP)
  have key6 : ∀ j : ℕ, P.card ≤ j → (1 / 6 : ℝ) * (1 / 2) ^ j ≤
      ∏ p ∈ P, (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1)) := fun j hj =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj)
      (by norm_num)).trans (sixth_mul_half_pow_card_le_prod_floor_sqrt P hP)
  match k, hk with
  | 0, hk =>
    have hP0 : P = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hk)
    subst hP0
    simp [tableBound]
  | 1, hk =>
    calc tableBound 1 = (3 / 4 : ℝ) * (1 / 3) ^ 1 := by norm_num [tableBound]
      _ ≤ _ := key3 1 hk
  | 2, hk =>
    calc tableBound 2 = (3 / 4 : ℝ) * (1 / 3) ^ 2 := by norm_num [tableBound]
      _ ≤ _ := key3 2 hk
  | 3, hk =>
    calc tableBound 3 = (3 / 4 : ℝ) * (1 / 3) ^ 3 := by norm_num [tableBound]
      _ ≤ _ := key3 3 hk
  | k + 4, hk =>
    calc tableBound (k + 4) = (1 / 6 : ℝ) * (1 / 2) ^ (k + 4) := by rw [tableBound]
      _ ≤ _ := key6 (k + 4) hk

end OesterleTwoAdic

end MetaMathlibExt
