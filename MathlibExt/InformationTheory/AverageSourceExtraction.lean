/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordinary extraction with average min-entropy side information

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problems 6.7–6.8, pp. 206–207; The exercises ask for the guessing interpretation and
average extraction at unchanged entropy. Here, for finite joint mass tables, the guessing
interpretation is proved, and average extraction at unchanged entropy is proved for caps $b$
with $Nb\ge2$ and at full entropy $b=1/N$. -/

public section

namespace InformationTheory.AverageSourceExtraction

open Finset Real

private abbrev Table (N D M : ℕ) := Fin N → Fin D → Fin M
private noncomputable abbrev kernel {N D M : ℕ} (E : Table N D M) (i : Fin N) (y : Fin M) : ℝ :=
  ((univ.filter fun d ↦ E i d = y).card : ℝ) / D

/-- **Extracted mass of an output symbol.**
With $D>0$ independently uniform seeds, a table $E$ sends a source mass vector $p$ to the
mixture of its row histograms. This definition also applies to a subprobability row of a
joint law, without dividing by the marginal mass of the side observation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.8, pp. 206–207; The problem uses an independent uniform seed; here output mass
is a row-histogram mixture, also defined for subnormalized inputs. -/
@[expose] noncomputable def output {N D M : ℕ} (E : Fin N → Fin D → Fin M) (p : Fin N → ℝ)
    (y : Fin M) := ∑ i, p i * (((univ.filter fun d ↦ E i d = y).card : ℝ) / D)

private noncomputable abbrev diff {N D M : ℕ} (E : Table N D M) (p : Fin N → ℝ) (y : Fin M) :=
  ∑ i, p i * (kernel E i y - 1 / (M : ℝ))

/-- **Output error extended homogeneously to source rows.**
Sum the absolute output deviations and divide by two. On a normalized source this is total
variation from the uniform output. On a row of mass $m$ the comparison mass at each symbol
is $m/M$, so summing these errors retains the side information in the test.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.8(2), p. 207; The exercise asks for a joint distance bound; here a side row of
mass m is compared to uniform mass m/M per output. -/
@[expose] noncomputable def error {N D M : ℕ} (E : Fin N → Fin D → Fin M) (p : Fin N → ℝ) :=
  (∑ y, |output E p y - (∑ i, p i) / M|) / 2

private lemma error_eq {N D M : ℕ} (E : Table N D M) (p : Fin N → ℝ) :
    error E p = (∑ y, |diff E p y|) / 2 := by
  unfold error; congr 1; apply sum_congr rfl; intro y _; congr 1
  simp only [diff, mul_sub, sum_sub_distrib, mul_one_div, ← sum_div]; rfl

/-- **Ordinary extractor specified by a probability cap.**
For every nonnegative source on $N$ inputs summing to one with each mass at most $b$, the
uniformly seeded output is within $e$ of uniform on $M$ symbols. For min-entropy $k$ the
cap is $2^{-k}$. The seed is not included in the output.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.8(1), p. 207; The hypothesis is ordinary seeded extraction at entropy k; here it
is expressed using atom cap b=2⁻ᵏ and half-ℓ₁ error. -/
abbrev Extracts {N D M : ℕ} (E : Fin N → Fin D → Fin M) (b e : ℝ) :=
  ∀ p : Fin N → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ b) → ∑ i, p i = 1 → error E p ≤ e

private lemma signed_bound {N D M : ℕ} (E : Table N D M) (p q v : Fin N → ℝ) {a : ℝ}
    (ha : 1 ≤ a) (h : ∀ i, p i = a * q i - (a - 1) * v i) :
    error E p ≤ a * error E q + (a - 1) * error E v := by
  have hd y : diff E p y = a * diff E q y - (a - 1) * diff E v y := by
    dsimp only [diff]; rw [mul_sum, mul_sum, ← sum_sub_distrib]; apply sum_congr rfl
    intro i _; rw [h]; ring
  have hh y : |diff E p y| ≤ a*|diff E q y| + (a - 1)*|diff E v y| := by
    rw [hd]
    simpa [abs_mul, abs_of_nonneg (zero_le_one.trans ha), abs_of_nonneg (sub_nonneg.mpr ha)]
      using abs_sub (a * diff E q y) ((a - 1) * diff E v y)
  have hh' := sum_le_sum (s := univ) (fun i _ ↦ hh i)
  simp only [sum_add_distrib, ← mul_sum] at hh'
  simp only [error_eq]; linarith

/-- **Degradation under a multiplicatively relaxed cap.**
Let $b>0$, $Nb\ge2$, and $a\ge1$. If the extractor has error $e$ at cap $b$, its error
at cap $ab$ is at most $(2a-1)e$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.8(1), p. 207; The exercise asks for factor 2^(t+1) when k≤n−1; common padding
gives (2a−1)ε here when cap b grows to ab, Nb≥2 and a≥1. -/
-- The proof builds a common padding distribution and a mixture, each of cap `b`.
theorem degrade {N D M : ℕ} (E : Fin N → Fin D → Fin M) {a b e : ℝ} (hb : 0 < b)
    (hroom : 2 ≤ N * b) (ha : 1 ≤ a) (H : Extracts E b e) :
    Extracts E (a * b) ((2 * a - 1) * e) := by
  intro p hp hn
  let c := 1 / a
  have hap : 0 < a := by linarith
  have hc : 0 < c := one_div_pos.mpr hap
  have hc1 : c ≤ 1 := (div_le_one hap).mpr ha
  have hca : c * a = 1 := one_div_mul_cancel hap.ne'
  let den := N * b - c
  have hd : 1 ≤ den := by dsimp [den]; linarith
  have hdpos : 0 < den := by linarith
  let v i := (b - c * p i) / den
  have hres i : 0 ≤ b - c * p i := by
    nlinarith only [mul_le_mul_of_nonneg_left (hp i).2 hc.le, congrArg (fun x : ℝ ↦ x * b) hca]
  have hv i : 0 ≤ v i ∧ v i ≤ b := by
    refine ⟨div_nonneg (hres i) hdpos.le, (div_le_iff₀ hdpos).mpr ?_⟩
    nlinarith only [mul_nonneg hc.le (hp i).1, mul_le_mul_of_nonneg_left hd hb.le]
  have hnv : ∑ i, v i = 1 := by
    dsimp only [v]; rw [← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum, hn, mul_one, div_self hdpos.ne']
  let q i := c * p i + (1 - c) * v i
  have hq i : 0 ≤ q i ∧ q i ≤ b := by
    refine ⟨add_nonneg (mul_nonneg hc.le (hp i).1) (mul_nonneg (sub_nonneg.mpr hc1) (hv i).1), ?_⟩
    have eq : v i * den = b - c * p i := div_mul_cancel₀ _ hdpos.ne'
    have hfac : 1 - c ≤ den := by linarith
    dsimp only [q]
    nlinarith only [eq, mul_le_mul_of_nonneg_left hfac (hv i).1]
  have hnq : ∑ i, q i = 1 := by simp only [q, sum_add_distrib, ← mul_sum, hn, hnv]; ring
  have heq i : p i = a * q i - (a - 1) * v i := by
    dsimp only [q]
    nlinarith only [congrArg (fun z : ℝ ↦ z * p i) hca, congrArg (fun z : ℝ ↦ z * v i) hca]
  apply (signed_bound E p q v ha heq).trans
  nlinarith only [mul_le_mul_of_nonneg_left (H q hq hnq) hap.le,
    mul_le_mul_of_nonneg_left (H v hv hnv) (sub_nonneg.mpr ha)]

/-- **Entropy-loss formulation.**
For $K>0$ and $2K\le N$, ordinary extraction at cap $1/K$ and error $e\ge0$ implies
extraction at cap $2^t/K$ and error $2^{t+1}e$ for every real $t\ge0$. This is the cap
corresponding to losing $t$ bits of min-entropy relative to $\log_2 K$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.8(1), p. 207; The exercise asks about losing t>0 entropy bits; here cap 2ᵗ/K
gives error 2^(t+1)ε for real t≥0 and 2K≤N. -/
theorem entropy_loss {N D M K : ℕ} (E : Fin N → Fin D → Fin M) (hK : 0 < K) (hN : 2 * K ≤ N)
    {t e : ℝ} (ht : 0 ≤ t) (he : 0 ≤ e) (H : Extracts E (1 / K) e) :
    Extracts E ((2 : ℝ) ^ t / K) ((2 : ℝ) ^ (t + 1) * e) := by
  have hk := (Nat.cast_pos.mpr hK : (0 : ℝ) < K)
  have hroom : 2 ≤ (N : ℝ) * (1 / K) := by rw [mul_one_div, le_div_iff₀ hk]; exact_mod_cast hN
  have h := degrade E (one_div_pos.mpr hk) hroom (one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) ht) H
  rw [mul_one_div] at h
  intro p hp hn; apply (h p hp hn).trans
  rw [rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; linarith

/-- **Guessing probability of a finite joint law.**
Let $J(z,i)$ be the joint masses of a side observation and an input in a nonempty alphabet.
Summing the largest joint atom in each side row gives the probability of an optimal guess
after observing the side value. On positive-mass rows this is the side mass times the largest
conditional input probability. A zero-mass row contributes zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7, p. 206; The definition averages the largest conditional probability before
taking a base-two logarithm; here the guess mass is the sum of joint row maxima. -/
@[expose] noncomputable def guessing {Z N : ℕ} [NeZero N] (J : Fin Z → Fin N → ℝ) :=
  ∑ z, univ.sup' univ_nonempty (J z)

/-- **Guessing mass is attained by a side-dependent decision.**
For any joint mass table $J$ on side values and a nonempty finite input set, a deterministic
choice of input for each side value achieves the displayed guessing probability. Every
other choice has success mass at most this large. No division at a null side value is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1), p. 206; The exercise asks for the optimal-predictor interpretation; here a
finite rowwise argmax attains the mass bound, including null rows. -/
theorem guessing_spec {Z N : ℕ} [NeZero N] (J : Fin Z → Fin N → ℝ) :
    (∃ f : Fin Z → Fin N, guessing J = ∑ z, J z (f z)) ∧
      ∀ f : Fin Z → Fin N, ∑ z, J z (f z) ≤ guessing J := by
  classical
  choose f hf using fun z ↦ exists_mem_eq_sup' (s := (univ : Finset (Fin N))) univ_nonempty (J z)
  exact ⟨⟨f, sum_congr rfl fun z _ ↦ (hf z).2⟩,
    fun f ↦ sum_le_sum fun z _ ↦ le_sup' (J z) (mem_univ (f z))⟩

/-- **Extraction in the presence of classical side information.**
Test every nonnegative joint mass table of total one with guessing probability at most $b$.
The required distance is the half-$\ell_1$ distance of the output-side pair to a uniform
output independent of the same side marginal. Thus the distinguisher may use different tests
at different side values; the seed remains independently uniform in every row.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.8, pp. 206–207; The problem defines closeness jointly with side information;
here its entropy threshold is an upper bound on finite guessing mass. -/
abbrev Average {N D M : ℕ} [NeZero N] (E : Fin N → Fin D → Fin M) (b e : ℝ) :=
  ∀ (Z : ℕ) (J : Fin Z → Fin N → ℝ), (∀ z i, 0 ≤ J z i) → (∑ z, ∑ i, J z i) = 1 →
    guessing J ≤ b → (∑ t : Fin Z × Fin M, |output E (J t.1) t.2 - (∑ i, J t.1 i) / M|) / 2 ≤ e

/-- **Side information retained in total variation.**
For joint input masses $J(z,i)$ and an independently uniform seed, compare the joint output
masses to the product of uniform output and the unchanged side marginal. Half the joint
$\ell_1$ discrepancy equals the sum of the homogeneous errors of the side rows. Absolute
values are taken before summing over observations, not after mixing them together.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.8(2), p. 207; The exercise asks for a joint error estimate; the decomposition of
joint half-ℓ₁ distance into unnormalized row errors is proved here. -/
theorem split_joint {N D M Z : ℕ} (E : Fin N → Fin D → Fin M) (J : Fin Z → Fin N → ℝ) :
    (∑ t : Fin Z × Fin M, |output E (J t.1) t.2 - (∑ i, J t.1 i) / M|) / 2 =
    ∑ z, error E (J z) := by simp only [Fintype.sum_prod_type, error, sum_div]

private lemma homogeneous {N D M : ℕ} (E : Table N D M) (p : Fin N → ℝ) (s : ℝ) (hs : 0 ≤ s) :
    error E (fun i ↦ s * p i) = s * error E p := by
  simp only [error_eq, diff, mul_assoc, ← mul_sum, abs_mul, abs_of_nonneg hs]; ring

private lemma on_row {N D M : ℕ} (E : Table N D M) {b e : ℝ} (H : Extracts E b e)
    (p : Fin N → ℝ) {m : ℝ} (hm : 0 ≤ m) (hn : ∑ i, p i = m) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ m * b) :
    error E p ≤ m * e := by
  rcases hm.eq_or_lt with rfl | hpos
  · have hz : p = 0 := funext fun i ↦ le_antisymm (by simpa using (hp i).2) (hp i).1
    simp [hz, error_eq, diff]
  · let q i := p i / m
    have hq i : 0 ≤ q i ∧ q i ≤ b := ⟨div_nonneg (hp i).1 hpos.le,
      (div_le_iff₀ hpos).mpr (by simpa only [mul_comm] using (hp i).2)⟩
    have he : (fun i ↦ m * q i) = p := funext fun i ↦ mul_div_cancel₀ _ hpos.ne'
    have hh := H q hq (by dsimp [q]; rw [← sum_div, hn, div_self hpos.ne'])
    exact (he ▸ homogeneous E q m hpos.le).le.trans (mul_le_mul_of_nonneg_left hh hpos.le)

/-- **No entropy loss for the average source.**
Assume $b>0$ and $Nb\ge2$. An ordinary extractor of error $e\ge0$ at atom cap $b$ has
joint error at most $3e$ for every side-information law with guessing probability at most
that same $b$. In particular $b=1/K$ needs only $2K\le N$. Individual conditional laws
are allowed to be far more concentrated than $b$; no rare side value is discarded.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.8(2), p. 207; The exercise asks for error 3ε at unchanged k; here rows are
averaged at the original cap b under Nb≥2, not a pointwise posterior cap. -/
theorem ordinary_to_average {N D M : ℕ} [NeZero N] (E : Fin N → Fin D → Fin M)
    {b e : ℝ} (hb : 0 < b) (hroom : 2 ≤ N * b) (he : 0 ≤ e) (H : Extracts E b e) :
    Average E b (3 * e) := by
  intro Z J hJ hn hguess
  let m z := ∑ i, J z i
  let g z := univ.sup' univ_nonempty (J z)
  have hm z : 0 ≤ m z := sum_nonneg fun i _ ↦ hJ z i
  have hmax z i : J z i ≤ g z := le_sup' (J z) (mem_univ i)
  have hg z : 0 ≤ g z := (hJ z 0).trans (hmax z 0)
  have bound (z) : error E (J z) ≤ (m z + 2 * g z / b) * e := by
    by_cases good : ∀ i, J z i ≤ m z * b
    · apply (on_row E H (J z) (hm z) rfl (fun i ↦ ⟨hJ z i, good i⟩)).trans
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity [hg z])) he
    · push Not at good; obtain ⟨i, hi⟩ := good
      have hz : 0 < m z := lt_of_lt_of_le ((mul_nonneg (hm z) hb.le).trans_lt hi)
        (single_le_sum (fun j _ ↦ hJ z j) (mem_univ i))
      let a := g z / (m z * b)
      have htmp : 0 < m z * b := mul_pos hz hb
      have ha : 1 ≤ a := (le_div_iff₀ htmp).mpr (by simpa using hi.le.trans (hmax z i))
      have heq : m z * (a * b) = g z := by dsimp [a]; field_simp
      have hh := on_row E (degrade E hb hroom ha H) (J z) (hm z) rfl
        (fun j ↦ ⟨hJ z j, heq ▸ hmax z j⟩)
      apply hh.trans; rw [← mul_assoc]; apply mul_le_mul_of_nonneg_right _ he
      rw [show 2 * g z / b = 2 * m z * a by rw [← heq]; field_simp]; linarith [hm z]
  rw [split_joint]; apply (sum_le_sum (s := univ) (fun z _ ↦ bound z)).trans
  change ∑ z, (m z + 2 * g z / b) * e ≤ 3 * e
  rw [← sum_mul, sum_add_distrib, ← sum_div, ← mul_sum, show ∑ z, m z = 1 from hn]
  apply mul_le_mul_of_nonneg_right _ he
  have hh : (∑ z, g z) / b ≤ 1 := (div_le_one hb).mpr hguess
  rw [mul_div_assoc]; linarith

/-- **Full-entropy boundary for average extraction.**
Let the input alphabet have $N\ge1$ elements. If an extractor has error at most $e$ on every
source whose masses are at most $1/N$, then for every joint law of a side observation and an
input with guessing probability at most $1/N$, the joint distance of (output, side) from
(uniform, side) is at most $e$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.8(2), p. 207; The requested transfer includes full input entropy; here the
cap $1/N$ case is proved with no additional error. -/
-- At cap `1/N`, every positive-mass side row has uniform conditional input.
theorem average_full {N D M : ℕ} [NeZero N] (E : Fin N → Fin D → Fin M) {e : ℝ}
    (H : Extracts E (1 / N) e) : Average E (1 / N) e := by
  intro Z J hJ hn hg
  let g z := univ.sup' univ_nonempty (J z)
  let m z := ∑ i, J z i
  have hmax z i : J z i ≤ g z := le_sup' (J z) (mem_univ i)
  have hm z : m z ≤ N * g z := by simpa [m] using sum_le_sum (s := univ) (fun i _ ↦ hmax z i)
  have hN := (Nat.cast_pos.mpr (NeZero.pos N) : (0 : ℝ) < N)
  have hs : (∑ z, ((N : ℝ) * g z - m z)) = 0 := by
    rw [sum_sub_distrib, ← mul_sum, show ∑ z, m z = 1 from hn]
    have hle := (le_div_iff₀ hN).mp hg
    have hge := sum_le_sum (s := univ) (fun z _ ↦ hm z)
    rw [← mul_sum, show ∑ z, m z = 1 from hn] at hge
    change (∑ z, g z) * N ≤ _ at hle; linarith
  have eq z : (N : ℝ) * g z - m z = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun z _ ↦ sub_nonneg.mpr (hm z))).mp hs z (mem_univ z)
  rw [split_joint]; calc _ ≤ ∑ z, m z * e := by
                              apply sum_le_sum; intro z _
                              apply on_row E H _ (sum_nonneg (fun i _ ↦ hJ z i)) rfl
                              intro i; refine ⟨hJ z i, ?_⟩
                              rw [mul_one_div]; apply (le_div_iff₀ hN).mpr
                              nlinarith only [mul_le_mul_of_nonneg_left (hmax z i) hN.le, eq z]
                         _ = _ := by rw [← sum_mul, show ∑ z, m z = 1 from hn, one_mul]

/-- **Average min-entropy extraction at every integer bit threshold.**
Let an ordinary extractor on $n$ input bits have error $e\ge0$ at min-entropy $k$, with
$0\le k\le n$ integral. For the same table, side information of average guessing mass at
most $2^{-k}$ gives joint error at most $3e$. The case $k=n$ uses the full-entropy endpoint;
cap degradation for lower-entropy sources is not invoked in that case.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.8(2), p. 207; The exercise asks for the (k,3ε) average guarantee. Here the proof
covers integral 0≤k≤n, treating k=n separately from k<n. -/
theorem binary_average (n k : ℕ) (hk : k ≤ n) {D M : ℕ} (E : Fin (2 ^ n) → Fin D → Fin M)
    {e : ℝ} (he : 0 ≤ e) (H : Extracts E (1 / (2 : ℝ) ^ k) e) :
    Average E (1 / (2 : ℝ) ^ k) (3 * e) := by
  rcases hk.eq_or_lt with rfl | h
  · have hH : Extracts E (1 / ((2 ^ k : ℕ) : ℝ)) e := by simpa using H
    have hh := average_full E hH
    intro Z J hJ hn hguess
    exact (hh Z J hJ hn (by simpa using hguess)).trans (by linarith)
  · apply ordinary_to_average E (by positivity) _ he H
    rw [mul_one_div, le_div_iff₀ (by positivity)]; push_cast
    have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show k + 1 ≤ n from h)
    rwa [pow_succ, mul_comm] at hh

end InformationTheory.AverageSourceExtraction
