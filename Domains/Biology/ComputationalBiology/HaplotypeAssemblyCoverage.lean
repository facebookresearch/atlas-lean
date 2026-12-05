/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.PoissonRace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Optimal coverage for haplotype assembly from adjacent-SNP mate-pair reads

A diploid chromosome carries `n` heterozygous SNPs: one homologue has alleles
`S 0, …, S (n - 1)` and the other the complements. A mate-pair read covers the adjacent SNPs
`i` and `i + 1` (`i` uniform among the `n - 1` pairs), comes from either homologue with
probability `1/2`, and each of its two allele calls is wrong independently with probability `p`.
The number of reads is Poisson with mean `c (n - 1) log n`; the observation is the vector of
read counts per pair and pair of calls (`obsLaw`). An assembler reconstructs the haplotype if
its output has the same adjacent parities `S i ⊕ S (i + 1)` as `S`, that is, if it equals `S`
up to swapping the homologues (`parity_eq_parity_iff`).

`IsOptimalCoverage p c` says that for every `ε ∈ (0, 1)`, for all large `n`, no assembler
reconstructs every haplotype with probability at least `1 - ε` from coverage `c - ε`, while
some assembler does so from coverage `c + ε`.

## Main results

* `obsLaw_eq_parityLaw`: for `0 ≤ p ≤ 1` and `2 ≤ n` the read counts are independent Poisson
  counts whose means depend on `S` only through its adjacent parities.
* `eventually_majorityAssembly_succeeds`: for `0 ≤ p ≤ 1`, `0 < c`,
  `1 < c (1 - 2 √(θ (1 - θ)))` and `ε > 0`, for all large `n` the majority-vote assembler
  reconstructs every haplotype with probability at least `1 - ε`.
* `isOptimalCoverage_optimalCoverage`: for `0 ≤ p ≤ 1` with `p ≠ 1/2`, the optimal coverage is
  `1 / (1 - 2 √(θ (1 - θ)))` with `θ = 2 p (1 - p)`.
* `exp_neg_halfDivergence`: for `0 < θ < 1`, `exp (-D(1/2 ‖ θ)) = 2 √(θ (1 - θ))`.
* `optimal_coverage_adjacent_snp`: for `0 ≤ p ≤ 1` with `p ≠ 1/2`, the optimal coverage is
  `1 / (1 - e^{-D(θ)})`, which is `1` at `p = 0` and `p = 1`, where `D(θ) = ∞`.
* `not_suffices_half`: at `p = 1/2`, for every coverage `c` and every `ε < 1`, for all large
  `n`, no assembler reconstructs every haplotype with probability at least `1 - ε`. It is
  derived here, not the source's.

The noiseless statement of the source's Section II, about exactly `c (n - 1) log (n - 1)`
reads, is not formalised here.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section II (noiseless reads) and Section III
(Eqs. (1)–(9), Theorem 3.1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped ENNReal NNReal Topology Nat

namespace Domains.Biology.ComputationalBiology.HaplotypeAssemblyCoverage

variable {n : ℕ}

/-- **Mate-pair read record.** A read is the index `i : Fin (n - 1)` of the adjacent SNP pair
`(i, i + 1)` that it covers together with its two allele calls.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III. -/
abbrev Read (n : ℕ) : Type := Fin (n - 1) × Bool × Bool

/-- **Read-count observation.** The value at `i` and `(a, b)` is the number of reads that
cover the pair `(i, i + 1)` and call `a` at SNP `i` and `b` at SNP `i + 1`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III. -/
abbrev Observation (n : ℕ) : Type := Fin (n - 1) → Bool × Bool → ℕ

/-- **Left SNP of an adjacent pair.** The pair index `i : Fin (n - 1)` covers SNP `i`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section II. -/
def leftSNP (i : Fin (n - 1)) : Fin n := ⟨i, by omega⟩

/-- **Right SNP of an adjacent pair.** The pair index `i : Fin (n - 1)` covers SNP `i + 1`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section II. -/
def rightSNP (i : Fin (n - 1)) : Fin n := ⟨i + 1, by omega⟩

/-- **Adjacent parity of a haplotype.** `parity S i = S i ⊕ S (i + 1)`; it is the same for the
haplotype and its complement.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III (the parities `L_i`). -/
def parity (S : Fin n → Bool) (i : Fin (n - 1)) : Bool := xor (S (leftSNP i)) (S (rightSNP i))

/-- **Probability of an allele call.** A call of the true allele `s` reports `a` with
probability `1 - p` if `a = s` and `p` otherwise.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III. -/
def callProb (p : ℝ) (s a : Bool) : ℝ := if a = s then 1 - p else p

/-- **Probability of a read record.** For the read `(i, a, b)`,
`readProb p S (i, a, b) = (n - 1)⁻¹ ∑_h (1/2) callProb p (S i ⊕ h) a · callProb p (S (i+1) ⊕ h) b`:
the pair is uniform, the homologue `h` is a fair coin (`h = true` reads the complement) and the
two calls err independently.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III. -/
noncomputable def readProb (p : ℝ) (S : Fin n → Bool) (r : Read n) : ℝ :=
  ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ h : Bool,
    1 / 2 * callProb p (xor (S (leftSNP r.1)) h) r.2.1 *
      callProb p (xor (S (rightSNP r.1)) h) r.2.2

/-- **Law of one read.** The measure on read records with mass `readProb p S r` (clipped at
`0`) at each record `r`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III. -/
noncomputable def readLaw (p : ℝ) (S : Fin n → Bool) : Measure (Read n) :=
  Measure.sum fun r => ENNReal.ofReal (readProb p S r) • Measure.dirac r

private theorem readLaw_singleton (p : ℝ) (S : Fin n → Bool) (r : Read n) :
    readLaw p S {r} = ENNReal.ofReal (readProb p S r) := by
  rw [readLaw, Measure.sum_smul_dirac_singleton]

/-- **The read law is finite.** `readLaw p S` is a finite sum of finite point masses.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III. -/
instance (p : ℝ) (S : Fin n → Bool) : IsFiniteMeasure (readLaw p S) := by
  refine ⟨?_⟩
  rw [readLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top

/-- **Mean number of reads.** `readRate c n = c (n - 1) log n`, clipped at `0`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III (`M ~ Poiss(c (n - 1) ln n)`). -/
noncomputable def readRate (c : ℝ) (n : ℕ) : ℝ≥0 :=
  Real.toNNReal (c * ((n - 1 : ℕ) : ℝ) * Real.log n)

/-- **Law of the read counts.** Draw a `Po(readRate c n)` number `N` of reads, then `N`
independent reads with law `readLaw p S`, and count the reads of each pair and pair of calls.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III. -/
noncomputable def obsLaw (p c : ℝ) (n : ℕ) (S : Fin n → Bool) : Measure (Observation n) :=
  (poissonMeasure (readRate c n)).bind fun N =>
    (Measure.pi fun _ : Fin N => readLaw p S).map
      fun (x : Fin N → Read n) i ab => #{j | x j = (i, ab)}

/-- **Reconstruction probability.** The `obsLaw p c n S`-probability that the assembler `est`
outputs a haplotype with the same adjacent parities as `S`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III. -/
noncomputable def successProb (p c : ℝ) (n : ℕ) (est : Observation n → Fin n → Bool)
    (S : Fin n → Bool) : ℝ :=
  (obsLaw p c n S).real {ω | parity (est ω) = parity S}

/-- **Coverage that suffices.** `Suffices p c n ε` holds if some assembler reconstructs every
haplotype on `n` SNPs with probability at least `1 - ε` from coverage `c`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III. -/
def Suffices (p c : ℝ) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ est : Observation n → Fin n → Bool, ∀ S, 1 - ε ≤ successProb p c n est S

/-- **Optimal coverage.** `IsOptimalCoverage p c` holds if for every `ε` with `0 < ε < 1`,
for all large `n`, coverage `c - ε` does not suffice and coverage `c + ε` suffices for
reconstruction with probability at least `1 - ε`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III. -/
def IsOptimalCoverage (p c : ℝ) : Prop :=
  ∀ ε, 0 < ε → ε < 1 →
    (∀ᶠ n in atTop, ¬ Suffices p (c - ε) n ε) ∧ ∀ᶠ n in atTop, Suffices p (c + ε) n ε

/-- **Wrong-parity probability of a read.** `theta p = 2 p (1 - p)`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III, Eq. (1). -/
def theta (p : ℝ) : ℝ := 2 * p * (1 - p)

/-- **Relative entropy of a fair coin from a `θ`-coin.**
`halfDivergence θ = (1/2) log ((1/2) / θ) + (1/2) log ((1/2) / (1 - θ))`, the relative entropy
`D(1/2 ‖ θ)` in nats of a fair coin from a `θ`-coin for `0 < θ < 1` (Lean's `log 0 = 0` and
`x / 0 = 0` give junk values outside).

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III, Eq. (2). -/
noncomputable def halfDivergence (θ : ℝ) : ℝ :=
  1 / 2 * Real.log (1 / 2 / θ) + 1 / 2 * Real.log (1 / 2 / (1 - θ))

/-- **Optimal coverage formula.** `optimalCoverage p = 1 / (1 - 2 √(θ (1 - θ)))` with
`θ = theta p`; Lean's `x / 0 = 0` gives `0` at `p = 1/2`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III, Theorem 3.1. -/
noncomputable def optimalCoverage (p : ℝ) : ℝ :=
  1 / (1 - 2 * √(theta p * (1 - theta p)))

/-- **Reads per pair.** `perPairRate c n = c log n`, clipped at `0`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III (`N_i ~ Poiss(c log n)`). -/
noncomputable def perPairRate (c : ℝ) (n : ℕ) : ℝ≥0 := Real.toNNReal (c * Real.log n)

/-- **Mean count of a read type.** For a pair of parity `b` and calls `ab`,
`blockRate p c n b ab = perPairRate c n · w` where `w = (1 - θ)/2` if `ab.1 ⊕ ab.2 = b` and
`w = θ / 2` otherwise (`θ = theta p`, `w` clipped at `0`).

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III, Eqs. (1) and (3). -/
noncomputable def blockRate (p c : ℝ) (n : ℕ) (b : Bool) (ab : Bool × Bool) : ℝ≥0 :=
  perPairRate c n * Real.toNNReal (if xor ab.1 ab.2 = b then (1 - theta p) / 2 else theta p / 2)

/-- **Law of the counts of one pair.** For parity `b`, the four counts are independent with
laws `Po(blockRate p c n b ab)`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III, Eq. (3). -/
noncomputable def blockLaw (p c : ℝ) (n : ℕ) (b : Bool) : Measure (Bool × Bool → ℕ) :=
  Measure.pi fun ab => poissonMeasure (blockRate p c n b ab)

/-- **The counts of one pair have a probability law.** `blockLaw p c n b` is a product of
Poisson laws.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III. -/
instance (p c : ℝ) (n : ℕ) (b : Bool) : IsProbabilityMeasure (blockLaw p c n b) := by
  unfold blockLaw
  infer_instance

/-- **Law of the read counts given the parities.** The pairs are independent, pair `i` with
law `blockLaw p c n (L i)`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III. -/
noncomputable def parityLaw (p c : ℝ) (n : ℕ) (L : Fin (n - 1) → Bool) :
    Measure (Observation n) :=
  Measure.pi fun i => blockLaw p c n (L i)

/-- **The read counts given the parities have a probability law.** `parityLaw p c n L` is a
product of the laws `blockLaw p c n (L i)`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III. -/
instance (p c : ℝ) (n : ℕ) (L : Fin (n - 1) → Bool) :
    IsProbabilityMeasure (parityLaw p c n L) := by
  unfold parityLaw
  infer_instance

/-- **Reads of a pair reporting a parity.** `parityCount x d = ∑_{a ⊕ b = d} x (a, b)`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III. -/
def parityCount (x : Bool × Bool → ℕ) (d : Bool) : ℕ := ∑ ab with xor ab.1 ab.2 = d, x ab

/-- **Majority parity call.** `majorityParity x = true` iff strictly more reads report parity
`true` than parity `false`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III (the ML rule). -/
def majorityParity (x : Bool × Bool → ℕ) : Bool := decide (parityCount x false < parityCount x true)

/-- **Prefix parity.** `prefixParity L 0 = false` and
`prefixParity L (k + 1) = prefixParity L k ⊕ L k` (with `L k = false` for `k ≥ n - 1`).

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section II. -/
def prefixParity (L : Fin (n - 1) → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => xor (prefixParity L k) (if h : k < n - 1 then L ⟨k, h⟩ else false)

/-- **Haplotype with given parities.** `ofParities L j = prefixParity L j`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section II. -/
def ofParities (L : Fin (n - 1) → Bool) (j : Fin n) : Bool := prefixParity L j

/-- **Majority-vote assembler.** Call each parity by majority and output `ofParities` of the
calls.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III (the ML rule). -/
def majorityAssembly (ω : Observation n) : Fin n → Bool :=
  ofParities fun i => majorityParity (ω i)

/-! ### Parities -/

/-- **Parities of the prefix-parity haplotype.** `parity (ofParities L) = L`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section II. -/
theorem parity_ofParities (L : Fin (n - 1) → Bool) : parity (ofParities L) = L := by
  funext i
  simp only [parity, ofParities, leftSNP, rightSNP, prefixParity, i.isLt, dite_true]
  cases prefixParity L i <;> simp

/-- **Equal parities means equal up to swapping homologues.** `parity T = parity S` iff
`T = S` or `T` is the complement of `S`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section II. -/
theorem parity_eq_parity_iff {S T : Fin n → Bool} :
    parity T = parity S ↔ T = S ∨ T = fun j => !S j := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      exact Or.inl (funext fun j => j.elim0)
    have key : ∀ k (hk : k < n), xor (T ⟨k, hk⟩) (S ⟨k, hk⟩) = xor (T ⟨0, hn⟩) (S ⟨0, hn⟩) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hpi := congrFun h ⟨k, by omega⟩
        simp only [parity, leftSNP, rightSNP] at hpi
        rw [← ih (by omega)]
        revert hpi
        generalize T ⟨k, by omega⟩ = a
        generalize T ⟨k + 1, hk⟩ = b
        generalize S ⟨k, by omega⟩ = d
        generalize S ⟨k + 1, hk⟩ = e
        revert a b d e
        decide
    cases h0 : xor (T ⟨0, hn⟩) (S ⟨0, hn⟩)
    · left
      funext j
      have := key j j.2
      rw [h0] at this
      revert this
      cases T j <;> cases S j <;> simp
    · right
      funext j
      have := key j j.2
      rw [h0] at this
      revert this
      cases T j <;> cases S j <;> simp
  · rintro (rfl | rfl)
    · rfl
    · funext i
      simp only [parity]
      cases S (leftSNP i) <;> cases S (rightSNP i) <;> rfl

/-! ### The law of one read -/

private theorem theta_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ theta p := by
  unfold theta
  have : 0 ≤ 1 - p := by linarith
  positivity

private theorem theta_le_half (p : ℝ) : theta p ≤ 1 / 2 := by
  unfold theta
  nlinarith [sq_nonneg (2 * p - 1)]

private lemma pair_sum (p : ℝ) (u v a b : Bool) :
    1 / 2 * callProb p (xor u true) a * callProb p (xor v true) b +
        1 / 2 * callProb p (xor u false) a * callProb p (xor v false) b =
      if xor a b = xor u v then (1 - theta p) / 2 else theta p / 2 := by
  cases u <;> cases v <;> cases a <;> cases b <;> simp [callProb, theta] <;> ring

/-- **Read probability in parity form.** `readProb p S (i, a, b)` is `(n - 1)⁻¹ (1 - θ)/2` if
`a ⊕ b = parity S i` and `(n - 1)⁻¹ θ/2` otherwise, `θ = theta p`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III, Eq. (1). -/
theorem readProb_eq (p : ℝ) (S : Fin n → Bool) (i : Fin (n - 1)) (a b : Bool) :
    readProb p S (i, a, b) = ((n - 1 : ℕ) : ℝ)⁻¹ *
      (if xor a b = parity S i then (1 - theta p) / 2 else theta p / 2) := by
  simp only [readProb, parity, Fintype.sum_bool]
  rw [pair_sum]
  exact rfl

private theorem readProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Fin n → Bool)
    (r : Read n) :
    0 ≤ readProb p S r := by
  obtain ⟨i, a, b⟩ := r
  rw [readProb_eq]
  have h0 := theta_nonneg hp0 hp1
  have h1 := theta_le_half p
  refine mul_nonneg (by positivity) ?_
  split_ifs <;> linarith

private theorem sum_readProb {p : ℝ} (hn : 2 ≤ n) (S : Fin n → Bool) : ∑ r, readProb p S r = 1 := by
  rw [Fintype.sum_prod_type]
  have hpair : ∀ i : Fin (n - 1), ∑ ab : Bool × Bool, readProb p S (i, ab) =
      ((n - 1 : ℕ) : ℝ)⁻¹ := by
    intro i
    rw [Fintype.sum_prod_type]
    simp only [readProb_eq, Fintype.sum_bool]
    cases parity S i <;> simp <;> ring
  simp only [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 1 ≤ n - 1 := by omega
    positivity
  field_simp

/-- **The read law is a probability measure.** For `0 ≤ p ≤ 1` and `2 ≤ n`, the masses
`readProb p S r` are nonnegative and sum to `1`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III. -/
theorem readLaw_isProbabilityMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n)
    (S : Fin n → Bool) : IsProbabilityMeasure (readLaw p S) := by
  have h : HasSum (fun r => readProb p S r) 1 := by
    rw [← sum_readProb hn S]
    exact hasSum_fintype _
  exact h.isProbabilityMeasure_sum_dirac (fun r => readProb_nonneg hp0 hp1 S r)

/-- **Poisson splitting of the reads.** For `0 ≤ p ≤ 1` and `2 ≤ n`, the read counts have the
law `parityLaw p c n (parity S)`: independent Poisson counts whose means depend on `S` only
through its parities.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III (Poisson splitting). -/
theorem obsLaw_eq_parityLaw {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : ℝ) (hn : 2 ≤ n)
    (S : Fin n → Bool) : obsLaw p c n S = parityLaw p c n (parity S) := by
  have := readLaw_isProbabilityMeasure hp0 hp1 hn S
  have hsplit := poissonMeasure_bind_histogram (readRate c n) (readLaw p S)
  apply Measure.ext_of_singleton
  intro ω
  set ω' : Read n → ℕ := fun r => ω r.1 r.2 with hω'
  have hpre : ∀ N : ℕ, (Measure.pi fun _ : Fin N => readLaw p S).map
      (fun (x : Fin N → Read n) i ab => #{j | x j = (i, ab)}) {ω} =
      (Measure.pi fun _ : Fin N => readLaw p S).map
      (fun (x : Fin N → Read n) c => #{j | x j = c}) {ω'} := by
    intro N
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hω']
    constructor
    · rintro rfl
      rfl
    · intro hx
      funext i ab
      exact congrFun hx (i, ab)
  rw [obsLaw, Measure.bind_apply (measurableSet_singleton _)
    (measurable_of_countable _).aemeasurable]
  simp_rw [hpre]
  rw [← Measure.bind_apply (measurableSet_singleton _) (measurable_of_countable _).aemeasurable,
    hsplit, Measure.pi_singleton, parityLaw, Measure.pi_singleton, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [blockLaw, Measure.pi_singleton]
  refine Finset.prod_congr rfl fun ab _ => ?_
  congr 2
  rw [measureReal_def, readLaw_singleton, ENNReal.toReal_ofReal (readProb_nonneg hp0 hp1 S _),
    readProb_eq, readRate, blockRate, perPairRate]
  have hm : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 1 ≤ n - 1 := by omega
    positivity
  rw [Real.toNNReal_mul (inv_nonneg.2 hm.le),
    show c * ((n - 1 : ℕ) : ℝ) * Real.log n = ((n - 1 : ℕ) : ℝ) * (c * Real.log n) by ring,
    Real.toNNReal_mul hm.le]
  have h1 : Real.toNNReal ((n - 1 : ℕ) : ℝ) * Real.toNNReal ((n - 1 : ℕ) : ℝ)⁻¹ = 1 := by
    rw [← Real.toNNReal_mul hm.le, mul_inv_cancel₀ hm.ne', Real.toNNReal_one]
  calc Real.toNNReal ((n - 1 : ℕ) : ℝ) * Real.toNNReal (c * Real.log n) *
        (Real.toNNReal ((n - 1 : ℕ) : ℝ)⁻¹ * Real.toNNReal
          (if xor ab.1 ab.2 = parity S i then (1 - theta p) / 2 else theta p / 2))
      = (Real.toNNReal ((n - 1 : ℕ) : ℝ) * Real.toNNReal ((n - 1 : ℕ) : ℝ)⁻¹) *
          (Real.toNNReal (c * Real.log n) * Real.toNNReal
            (if xor ab.1 ab.2 = parity S i then (1 - theta p) / 2 else theta p / 2)) := by ring
    _ = _ := by rw [h1, one_mul]

/-! ### Counts of one pair -/

private theorem sum_filter_not_xor (x : Bool × Bool → ℕ) (b : Bool) :
    ∑ ab with ¬ xor ab.1 ab.2 = b, x ab = parityCount x (!b) := by
  unfold parityCount
  refine Finset.sum_congr (Finset.filter_congr fun ab _ => ?_) fun _ _ => rfl
  cases xor ab.1 ab.2 <;> cases b <;> simp

private lemma sum_blockRate_agree (p c : ℝ) (n : ℕ) (b : Bool) :
    ∑ ab with xor ab.1 ab.2 = b, blockRate p c n b ab =
      perPairRate c n * (2 * Real.toNNReal ((1 - theta p) / 2)) := by
  cases b <;> simp [Finset.sum_filter, Fintype.sum_prod_type, blockRate] <;> ring

private lemma sum_blockRate_disagree (p c : ℝ) (n : ℕ) (b : Bool) :
    ∑ ab with ¬ xor ab.1 ab.2 = b, blockRate p c n b ab =
      perPairRate c n * (2 * Real.toNNReal (theta p / 2)) := by
  cases b <;> simp [Finset.sum_filter, Fintype.sum_prod_type, blockRate] <;> ring

/-- **Agreeing and disagreeing reads of a pair.** Under `blockLaw p c n b`, the numbers of reads
reporting parity `b` and parity `!b` are independent Poisson counts with means
`perPairRate c n · 2 (1 - θ)/2` and `perPairRate c n · 2 θ/2` (weights clipped at `0`).

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III and Appendix A (Poisson races). -/
theorem map_parityCount_blockLaw (p c : ℝ) (n : ℕ) (b : Bool) :
    (blockLaw p c n b).map (fun x => (parityCount x b, parityCount x (!b))) =
      (poissonMeasure (perPairRate c n * (2 * Real.toNNReal ((1 - theta p) / 2)))).prod
        (poissonMeasure (perPairRate c n * (2 * Real.toNNReal (theta p / 2)))) := by
  have h := map_sums_pi_poissonMeasure (blockRate p c n b) (fun ab => xor ab.1 ab.2 = b)
  rw [sum_blockRate_agree, sum_blockRate_disagree] at h
  rw [blockLaw, ← h]
  congr 1
  funext x
  rw [sum_filter_not_xor]
  rfl

private lemma coe_rate_agree {p : ℝ} (c : ℝ) (n : ℕ) :
    ((perPairRate c n * (2 * Real.toNNReal ((1 - theta p) / 2)) : ℝ≥0) : ℝ) =
      perPairRate c n * (1 - theta p) := by
  have := theta_le_half p
  rw [NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ (by linarith)]
  push_cast
  ring

private lemma coe_rate_disagree {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : ℝ) (n : ℕ) :
    ((perPairRate c n * (2 * Real.toNNReal (theta p / 2)) : ℝ≥0) : ℝ) =
      perPairRate c n * theta p := by
  have := theta_nonneg hp0 hp1
  rw [NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ (by linarith)]
  push_cast
  ring

private lemma race_exponent {κ θ : ℝ} (hκ : 0 ≤ κ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (√(κ * (1 - θ)) - √(κ * θ)) ^ 2 = κ * (1 - 2 * √(θ * (1 - θ))) := by
  rw [Real.sqrt_mul hκ, Real.sqrt_mul hκ, ← mul_sub, mul_pow, Real.sq_sqrt hκ, sub_sq,
    Real.sq_sqrt (by linarith), Real.sq_sqrt h0, Real.sqrt_mul h0]
  ring

private lemma tie_root {κ θ : ℝ} (hκ : 0 ≤ κ) :
    √(κ * (1 - θ) * (κ * θ)) = κ * √(θ * (1 - θ)) := by
  rw [show κ * (1 - θ) * (κ * θ) = κ ^ 2 * (θ * (1 - θ)) by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hκ]

/-- **A wrong majority call is rare.** For `0 ≤ p ≤ 1`, the majority parity of a pair of parity
`b` is wrong with probability at most `exp (-κ (1 - 2 √(θ (1 - θ))))`, `κ = perPairRate c n`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III, Eq. (6), and Appendix A, Eq. (34). -/
theorem blockLaw_majorityParity_ne_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : ℝ) (n : ℕ)
    (b : Bool) :
    blockLaw p c n b {x | majorityParity x ≠ b} ≤
      ENNReal.ofReal (exp (-(perPairRate c n * (1 - 2 * √(theta p * (1 - theta p)))))) := by
  have ht0 := theta_nonneg hp0 hp1
  have ht1 := theta_le_half p
  have hsub : {x | majorityParity x ≠ b} ⊆
      (fun x => (parityCount x b, parityCount x (!b))) ⁻¹' {z : ℕ × ℕ | z.1 ≤ z.2} := by
    intro x hx
    change majorityParity x ≠ b at hx
    change parityCount x b ≤ parityCount x (!b)
    cases b <;> simp [majorityParity] at hx ⊢ <;> omega
  have hBA : perPairRate c n * (2 * Real.toNNReal (theta p / 2)) ≤
      perPairRate c n * (2 * Real.toNNReal ((1 - theta p) / 2)) := by
    gcongr
    linarith
  calc blockLaw p c n b {x | majorityParity x ≠ b}
      ≤ blockLaw p c n b ((fun x => (parityCount x b, parityCount x (!b))) ⁻¹'
          {z : ℕ × ℕ | z.1 ≤ z.2}) := measure_mono hsub
    _ = (blockLaw p c n b).map (fun x => (parityCount x b, parityCount x (!b)))
          {z : ℕ × ℕ | z.1 ≤ z.2} :=
        (Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet).symm
    _ ≤ _ := by
        rw [map_parityCount_blockLaw]
        refine (poissonRace_le hBA).trans (le_of_eq ?_)
        rw [coe_rate_agree, coe_rate_disagree hp0 hp1,
          race_exponent (NNReal.coe_nonneg _) ht0 (by linarith)]

/-- **A tie between the parities is not too rare.** For `0 ≤ p ≤ 1`, the two parity counts of a
pair tie with probability at least
`exp (-κ (1 - 2 √(θ (1 - θ)))) / (e⁴ (κ √(θ (1 - θ)) + 1))`, `κ = perPairRate c n`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III, Eq. (7), and Appendix A, Eq. (35). -/
theorem le_blockLaw_tie {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : ℝ) (n : ℕ) (b : Bool) :
    ENNReal.ofReal (exp (-(perPairRate c n * (1 - 2 * √(theta p * (1 - theta p))))) /
        (exp 4 * (perPairRate c n * √(theta p * (1 - theta p)) + 1))) ≤
      blockLaw p c n b {x | parityCount x b = parityCount x (!b)} := by
  have ht0 := theta_nonneg hp0 hp1
  have ht1 := theta_le_half p
  have h := le_poissonTie (perPairRate c n * (2 * Real.toNNReal ((1 - theta p) / 2)))
    (perPairRate c n * (2 * Real.toNNReal (theta p / 2)))
  rw [coe_rate_agree, coe_rate_disagree hp0 hp1,
    race_exponent (NNReal.coe_nonneg _) ht0 (by linarith), tie_root (NNReal.coe_nonneg _)] at h
  refine h.trans (le_of_eq ?_)
  rw [← map_parityCount_blockLaw, Measure.map_apply (measurable_of_countable _)
    (Set.to_countable _).measurableSet]
  rfl

private lemma pow_mul_pow_le {A D : ℝ} (hD : 0 ≤ D) (hDA : D ≤ A) {u v : ℕ} (huv : u ≤ v) :
    A ^ u * D ^ v ≤ A ^ v * D ^ u := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le huv
  have hA : 0 ≤ A := hD.trans hDA
  have := pow_le_pow_left₀ hD hDA e
  calc A ^ u * D ^ (u + e) = A ^ u * D ^ u * D ^ e := by ring
    _ ≤ A ^ u * D ^ u * A ^ e := mul_le_mul_of_nonneg_left this (by positivity)
    _ = A ^ (u + e) * D ^ u := by ring

private lemma blockLaw_real_singleton {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : ℝ) (n : ℕ)
    (b : Bool) (x : Bool × Bool → ℕ) :
    (blockLaw p c n b).real {x} =
      exp (-(perPairRate c n * (1 - theta p) + perPairRate c n * theta p)) *
        (((perPairRate c n : ℝ) * ((1 - theta p) / 2)) ^ parityCount x b *
          ((perPairRate c n : ℝ) * (theta p / 2)) ^ parityCount x (!b)) /
        ∏ ab, ((x ab)! : ℝ) := by
  have ht0 := theta_nonneg hp0 hp1
  have ht1 := theta_le_half p
  have hρ : ∀ ab, (blockRate p c n b ab : ℝ) = (perPairRate c n : ℝ) *
      (if xor ab.1 ab.2 = b then (1 - theta p) / 2 else theta p / 2) := by
    intro ab
    rw [blockRate, NNReal.coe_mul, Real.coe_toNNReal _ (by split_ifs <;> linarith)]
  have hsum : ∑ ab, (blockRate p c n b ab : ℝ) =
      perPairRate c n * (1 - theta p) + perPairRate c n * theta p := by
    rw [← NNReal.coe_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ab : Bool × Bool => xor ab.1 ab.2 = b), sum_blockRate_agree, sum_blockRate_disagree,
      NNReal.coe_add, coe_rate_agree, coe_rate_disagree hp0 hp1]
  have hprod : ∏ ab, (blockRate p c n b ab : ℝ) ^ x ab =
      ((perPairRate c n : ℝ) * ((1 - theta p) / 2)) ^ parityCount x b *
        ((perPairRate c n : ℝ) * (theta p / 2)) ^ parityCount x (!b) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun ab : Bool × Bool => xor ab.1 ab.2 = b)]
    have h1 : ∏ ab with xor ab.1 ab.2 = b, (blockRate p c n b ab : ℝ) ^ x ab =
        ∏ ab with xor ab.1 ab.2 = b, ((perPairRate c n : ℝ) * ((1 - theta p) / 2)) ^ x ab :=
      Finset.prod_congr rfl fun ab hab => by
        rw [Finset.mem_filter] at hab
        rw [hρ]
        split_ifs with h
        · rfl
        · exact absurd hab.2 h
    have h2 : ∏ ab with ¬ xor ab.1 ab.2 = b, (blockRate p c n b ab : ℝ) ^ x ab =
        ∏ ab with ¬ xor ab.1 ab.2 = b, ((perPairRate c n : ℝ) * (theta p / 2)) ^ x ab :=
      Finset.prod_congr rfl fun ab hab => by
        rw [Finset.mem_filter] at hab
        rw [hρ]
        split_ifs with h
        · exact absurd h hab.2
        · rfl
    rw [h1, h2, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, sum_filter_not_xor]
    rfl
  rw [measureReal_def, blockLaw, Measure.pi_singleton, ENNReal.toReal_prod]
  simp_rw [poissonMeasure_singleton]
  rw [Finset.prod_congr rfl fun ab _ => ENNReal.toReal_ofReal (by positivity),
    Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib,
    hsum, hprod]

/-- **The majority call maximizes the likelihood of a pair.** For `0 ≤ p ≤ 1`, the mass of the
counts `x` under `blockLaw p c n b` is at most its mass under the parity `majorityParity x`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III (the ML rule is a majority vote). -/
theorem blockLaw_singleton_le_majority {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : ℝ) (n : ℕ)
    (b : Bool) (x : Bool × Bool → ℕ) :
    blockLaw p c n b {x} ≤ blockLaw p c n (majorityParity x) {x} := by
  have ht0 := theta_nonneg hp0 hp1
  have ht1 := theta_le_half p
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  change (blockLaw p c n b).real {x} ≤ (blockLaw p c n (majorityParity x)).real {x}
  rw [blockLaw_real_singleton hp0 hp1, blockLaw_real_singleton hp0 hp1]
  by_cases hb : b = majorityParity x
  · rw [hb]
  · have hκ : (0 : ℝ) ≤ perPairRate c n := NNReal.coe_nonneg _
    have hle : parityCount x (!majorityParity x) ≤ parityCount x (majorityParity x) := by
      cases hm : majorityParity x <;> simp [majorityParity] at hm ⊢ <;> omega
    have hbm : b = !majorityParity x := by
      revert hb
      generalize majorityParity x = m
      cases b <;> cases m <;> simp
    rw [hbm, Bool.not_not]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    exact pow_mul_pow_le (mul_nonneg hκ (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) hκ) hle

/-! ### The converse: too few reads -/

/-- **Product form of the per-pair events.** Under `parityLaw p c n L`, the probability that
the counts of every pair `i` lie in `s i` is `∏ i, blockLaw p c n (L i) (s i)`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III (independence of the pairs). -/
theorem parityLaw_forall_mem (p c : ℝ) (n : ℕ) (L : Fin (n - 1) → Bool)
    (s : Fin (n - 1) → Set (Bool × Bool → ℕ)) :
    parityLaw p c n L {ω | ∀ i, ω i ∈ s i} = ∏ i, blockLaw p c n (L i) (s i) := by
  have : {ω : Observation n | ∀ i, ω i ∈ s i} = Set.pi Set.univ s := by
    ext ω
    simp
  rw [this, parityLaw, Measure.pi_pi]

private lemma sum_parityLaw_le_majority {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : ℝ) (n : ℕ)
    (E : Observation n → Fin (n - 1) → Bool) :
    ∑ L, parityLaw p c n L {ω | E ω = L} ≤
      ∑ L, parityLaw p c n L {ω | (fun i => majorityParity (ω i)) = L} := by
  have hcount : ∀ (F : Observation n → Fin (n - 1) → Bool) (L : Fin (n - 1) → Bool),
      parityLaw p c n L {ω | F ω = L} =
        ∑' ω, (if F ω = L then parityLaw p c n L {ω} else 0) := by
    intro F L
    rw [← lintegral_indicator_one (Set.to_countable _).measurableSet, lintegral_countable']
    congr 1
    funext ω
    by_cases h : F ω = L <;> simp [h]
  simp_rw [hcount]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
    ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_le_tsum fun ω => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [parityLaw, Measure.pi_singleton, parityLaw, Measure.pi_singleton]
  exact Finset.prod_le_prod fun i _ => blockLaw_singleton_le_majority hp0 hp1 c n _ (ω i)

private lemma exists_parityLaw_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : ℝ) (n : ℕ)
    (E : Observation n → Fin (n - 1) → Bool) :
    ∃ L, (parityLaw p c n L).real {ω | E ω = L} ≤
      (1 - exp (-(perPairRate c n * (1 - 2 * √(theta p * (1 - theta p))))) /
        (exp 4 * (perPairRate c n * √(theta p * (1 - theta p)) + 1)) / 2) ^ (n - 1) := by
  set t := exp (-(perPairRate c n * (1 - 2 * √(theta p * (1 - theta p))))) /
    (exp 4 * (perPairRate c n * √(theta p * (1 - theta p)) + 1)) with ht
  have ht0 : 0 ≤ t := by positivity
  -- the majority sum
  have hq : ∀ b, (blockLaw p c n b).real {x | majorityParity x = b} ≤ if b then 1 - t else 1 := by
    intro b
    cases b
    · simp
    · simp only [ite_true]
      have hsub : {x | majorityParity x = true} ⊆
          {x | parityCount x true = parityCount x (!true)}ᶜ := by
        intro x hx hx'
        change majorityParity x = true at hx
        change parityCount x true = parityCount x (!true) at hx'
        simp [majorityParity] at hx hx'
        omega
      have htie := le_blockLaw_tie hp0 hp1 c n true
      have htie' : t ≤ (blockLaw p c n true).real
          {x | parityCount x true = parityCount x (!true)} :=
        (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 htie
      calc (blockLaw p c n true).real {x | majorityParity x = true}
          ≤ (blockLaw p c n true).real {x | parityCount x true = parityCount x (!true)}ᶜ :=
            measureReal_mono hsub
        _ = 1 - (blockLaw p c n true).real {x | parityCount x true = parityCount x (!true)} := by
            rw [measureReal_compl (Set.to_countable _).measurableSet, probReal_univ]
        _ ≤ 1 - t := by linarith
  have hsum : ∑ L, (parityLaw p c n L).real {ω | E ω = L} ≤ (2 - t) ^ (n - 1) := by
    have h1 := sum_parityLaw_le_majority hp0 hp1 c n E
    have h2 : ∑ L, (parityLaw p c n L).real {ω | (fun i => majorityParity (ω i)) = L} =
        ∏ _i : Fin (n - 1), ∑ b : Bool, (blockLaw p c n b).real {x | majorityParity x = b} := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun L _ => ?_
      have hset : {ω : Observation n | (fun i => majorityParity (ω i)) = L} =
          {ω | ∀ i, ω i ∈ {x | majorityParity x = L i}} := by
        ext ω
        simp [funext_iff]
      rw [hset, measureReal_def, parityLaw_forall_mem, ENNReal.toReal_prod]
      rfl
    calc ∑ L, (parityLaw p c n L).real {ω | E ω = L}
        = (∑ L, parityLaw p c n L {ω | E ω = L}).toReal :=
          (ENNReal.toReal_sum fun L _ => measure_ne_top _ _).symm
      _ ≤ (∑ L, parityLaw p c n L {ω | (fun i => majorityParity (ω i)) = L}).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun L _ => measure_ne_top _ _) h1
      _ = ∑ L, (parityLaw p c n L).real {ω | (fun i => majorityParity (ω i)) = L} :=
          ENNReal.toReal_sum fun L _ => measure_ne_top _ _
      _ = (∑ b : Bool, (blockLaw p c n b).real {x | majorityParity x = b}) ^ (n - 1) := by
          rw [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (2 - t) ^ (n - 1) := by
          refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => measureReal_nonneg) ?_ _
          rw [Fintype.sum_bool]
          have := hq true
          have := hq false
          simp only [ite_true, Bool.false_eq_true, ite_false] at *
          linarith
  by_contra hcon
  push Not at hcon
  have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun L _ => hcon L
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow] at hlt
  have : (2 : ℝ) * (1 - t / 2) = 2 - t := by ring
  rw [this] at hlt
  linarith

/-- **Too little coverage fails.** For `0 ≤ p ≤ 1` and `max c 0 · (1 - 2 √(θ (1 - θ))) < 1`
(`θ = theta p`), for every `ε < 1` and all large `n`, no assembler reconstructs every haplotype
with probability at least `1 - ε` from coverage `c`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III, Theorem 3.1 and Eq. (9). -/
theorem eventually_not_suffices {p c ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hcβ : max c 0 * (1 - 2 * √(theta p * (1 - theta p))) < 1) (hε : ε < 1) :
    ∀ᶠ n in atTop, ¬ Suffices p c n ε := by
  set r := √(theta p * (1 - theta p)) with hr
  set K := max c 0 with hK
  set δ := 1 - K * (1 - 2 * r) with hδ
  have hδ0 : 0 < δ := by linarith
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrh : r ≤ 1 / 2 := by
    rw [hr, Real.sqrt_le_left (by norm_num)]
    nlinarith [sq_nonneg (theta p - 1 / 2)]
  have hK0 : 0 ≤ K := le_max_right _ _
  set C := δ ^ 2 / (8 * exp 4 * (K * r + 1)) with hC
  have hC0 : 0 < C := by positivity
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(hlog.const_mul_atTop hC0).eventually_gt_atTop (-Real.log (1 - ε)),
    hlog.eventually_ge_atTop 1, eventually_ge_atTop 2] with n hn hlogn hn2
  rintro ⟨est, hest⟩
  obtain ⟨L, hL⟩ := exists_parityLaw_le hp0 hp1 c n (fun ω => parity (est ω))
  have hS := hest (ofParities L)
  rw [successProb, obsLaw_eq_parityLaw hp0 hp1 c hn2, parity_ofParities] at hS
  set κ : ℝ := (perPairRate c n : ℝ) with hκ
  set y : ℝ := Real.log n with hy
  have hκ0 : 0 ≤ κ := NNReal.coe_nonneg _
  have hκK : κ ≤ K * y := by
    rw [hκ, perPairRate, Real.coe_toNNReal']
    exact max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
      (by positivity)
  have hβ0 : 0 ≤ 1 - 2 * r := by linarith
  set t := exp (-(κ * (1 - 2 * r))) / (exp 4 * (κ * r + 1)) with ht
  have hN : (n : ℝ) = exp y := (Real.exp_log (by positivity)).symm
  have hN2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  -- lower bound on t
  have ht1 : exp (δ * y) / ((n : ℝ) * (exp 4 * ((K * r + 1) * y))) ≤ t := by
    rw [ht]
    have hnum : exp (-(K * (1 - 2 * r) * y)) ≤ exp (-(κ * (1 - 2 * r))) :=
      exp_le_exp.2 (by nlinarith)
    have hden : exp 4 * (κ * r + 1) ≤ exp 4 * ((K * r + 1) * y) := by
      gcongr
      nlinarith
    have heq : exp (δ * y) / (n : ℝ) = exp (-(K * (1 - 2 * r) * y)) := by
      rw [hN, ← exp_sub]
      congr 1
      rw [hδ]
      ring
    calc exp (δ * y) / ((n : ℝ) * (exp 4 * ((K * r + 1) * y)))
        = exp (-(K * (1 - 2 * r) * y)) / (exp 4 * ((K * r + 1) * y)) := by
          rw [← heq, div_div]
      _ ≤ exp (-(κ * (1 - 2 * r))) / (exp 4 * ((K * r + 1) * y)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ exp (-(κ * (1 - 2 * r))) / (exp 4 * (κ * r + 1)) :=
          div_le_div_of_nonneg_left (exp_pos _).le (by positivity) hden
  have hexp : (δ * y) ^ 2 / 2 ≤ exp (δ * y) := by
    have := Real.pow_div_factorial_le_exp (δ * y) (by positivity) 2
    simpa using this
  have hbig : C * y ≤ ((n : ℝ) - 1) * t / 2 := by
    have hn1 : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
    have hy0 : 0 < y := by linarith
    calc C * y = (δ * y) ^ 2 / 2 / (4 * (exp 4 * ((K * r + 1) * y))) := by
          rw [hC]
          field_simp
          ring
      _ ≤ exp (δ * y) / (4 * (exp 4 * ((K * r + 1) * y))) := by gcongr
      _ = (n : ℝ) / 2 * (exp (δ * y) / ((n : ℝ) * (exp 4 * ((K * r + 1) * y)))) / 2 := by
          field_simp
          ring
      _ ≤ ((n : ℝ) - 1) * t / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul hn1 ht1 (by positivity) (by linarith))
            (by norm_num)
  have hpow : (1 - t / 2) ^ (n - 1) ≤ exp (-(((n : ℝ) - 1) * t / 2)) := by
    have h1 : 0 ≤ 1 - t / 2 := by
      have : t ≤ 1 := by
        rw [ht, div_le_one (by positivity)]
        calc exp (-(κ * (1 - 2 * r))) ≤ 1 := by
              rw [exp_le_one_iff]
              nlinarith
          _ ≤ exp 4 * 1 := by rw [mul_one]; exact one_le_exp (by norm_num)
          _ ≤ exp 4 * (κ * r + 1) := by gcongr; nlinarith
      linarith
    calc (1 - t / 2) ^ (n - 1) ≤ exp (-(t / 2)) ^ (n - 1) :=
          pow_le_pow_left₀ h1 (by linarith [Real.add_one_le_exp (-(t / 2))]) _
      _ = exp (-(((n : ℝ) - 1) * t / 2)) := by
          rw [← Real.exp_nat_mul, Nat.cast_sub (by omega), Nat.cast_one]
          congr 1
          ring
  have hfin : exp (-(((n : ℝ) - 1) * t / 2)) < 1 - ε := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < 1 - ε), exp_lt_exp]
    linarith
  linarith

/-! ### Achievability: enough reads -/

private lemma pow_le_prod_of_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i ∈ s, a ≤ f i) : a ^ s.card ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, pow_succ']
    have hj' := h j (Finset.mem_insert_self _ _)
    exact mul_le_mul hj' (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) (pow_nonneg ha _)
      (ha.trans hj')

/-- **The majority vote succeeds with enough coverage.** For `0 ≤ p ≤ 1`, `0 < c` and
`1 < c (1 - 2 √(θ (1 - θ)))` (`θ = theta p`), for every `ε > 0` and all large `n`, the
majority-vote assembler reconstructs every haplotype with probability at least `1 - ε`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III, Theorem 3.1 and Eq. (8). -/
theorem eventually_majorityAssembly_succeeds {p c ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 < c) (hcβ : 1 < c * (1 - 2 * √(theta p * (1 - theta p)))) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ S, 1 - ε ≤ successProb p c n majorityAssembly S := by
  set r := √(theta p * (1 - theta p)) with hr
  set δ := c * (1 - 2 * r) - 1 with hδ
  have hδ0 : 0 < δ := by linarith
  have hlim : Tendsto (fun n : ℕ => exp (-(δ * Real.log n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hδ0)
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop 2] with n hn hn2 S
  have hp' := (⟨hp0, hp1⟩ : 0 ≤ p ∧ p ≤ 1)
  set L := parity S with hL
  have hN2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hy0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hκ : (perPairRate c n : ℝ) = c * Real.log n := by
    rw [perPairRate, Real.coe_toNNReal _ (by positivity)]
  set u := exp (-(c * Real.log n * (1 - 2 * r))) with hu
  have hu1 : u ≤ 1 := by
    rw [hu, exp_le_one_iff]
    have : 0 ≤ 1 - 2 * r := by nlinarith
    have : 0 ≤ c * Real.log n * (1 - 2 * r) := by positivity
    linarith
  have hu0 : 0 ≤ u := (exp_pos _).le
  have hblock : ∀ b, 1 - u ≤ (blockLaw p c n b).real {x | majorityParity x = b} := by
    intro b
    have h := blockLaw_majorityParity_ne_le hp0 hp1 c n b
    rw [hκ] at h
    have h' : (blockLaw p c n b).real {x | majorityParity x ≠ b} ≤ u :=
      ENNReal.toReal_le_of_le_ofReal hu0 h
    have hc : {x | majorityParity x = b} = {x | majorityParity x ≠ b}ᶜ := by
      ext x
      simp
    rw [hc, measureReal_compl (Set.to_countable _).measurableSet, probReal_univ]
    linarith
  have hset : {ω : Observation n | parity (majorityAssembly ω) = L} =
      {ω | ∀ i, ω i ∈ {x | majorityParity x = L i}} := by
    ext ω
    simp [majorityAssembly, parity_ofParities, funext_iff]
  rw [successProb, obsLaw_eq_parityLaw hp0 hp1 c hn2, ← hL, hset, measureReal_def,
    parityLaw_forall_mem, ENNReal.toReal_prod]
  have hprod :
      (1 - u) ^ (n - 1) ≤ ∏ i, (blockLaw p c n (L i) {x | majorityParity x = L i}).toReal := by
    have := pow_le_prod_of_le Finset.univ
      (fun i => (blockLaw p c n (L i) {x | majorityParity x = L i}).toReal)
      (by linarith : (0 : ℝ) ≤ 1 - u) fun i _ => hblock (L i)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hbern : 1 - ((n : ℝ) - 1) * u ≤ (1 - u) ^ (n - 1) := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -u by linarith) (n - 1)
    rw [Nat.cast_sub (by omega), Nat.cast_one, ← sub_eq_add_neg] at this
    linarith
  have hsmall : ((n : ℝ) - 1) * u ≤ ε := by
    have hN : (n : ℝ) = exp (Real.log n) := (Real.exp_log (by positivity)).symm
    calc ((n : ℝ) - 1) * u ≤ (n : ℝ) * u := by nlinarith
      _ = exp (-(δ * Real.log n)) := by
          rw [hu]
          nth_rewrite 1 [hN]
          rw [← exp_add]
          congr 1
          rw [hδ]
          ring
      _ ≤ ε := hn.le
  linarith

/-- **Enough coverage suffices.** For `0 ≤ p ≤ 1`, `0 < c` and
`1 < c (1 - 2 √(θ (1 - θ)))` (`θ = theta p`), for every `ε > 0` and all large `n`, some
assembler reconstructs every haplotype with probability at least `1 - ε`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III, Theorem 3.1 and Eq. (8). -/
theorem eventually_suffices {p c ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 < c)
    (hcβ : 1 < c * (1 - 2 * √(theta p * (1 - theta p)))) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Suffices p c n ε :=
  (eventually_majorityAssembly_succeeds hp0 hp1 hc hcβ hε).mono fun _ h => ⟨majorityAssembly, h⟩

/-! ### Optimal coverage -/

private theorem sqrt_theta_lt_half {p : ℝ} (hp : p ≠ 1 / 2) :
    √(theta p * (1 - theta p)) < 1 / 2 := by
  have hθ : theta p ≠ 1 / 2 := by
    intro h
    unfold theta at h
    have : (2 * p - 1) ^ 2 = 0 := by nlinarith
    have : 2 * p - 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    exact hp (by linarith)
  rw [Real.sqrt_lt' (by norm_num)]
  have : 0 < (theta p - 1 / 2) ^ 2 := by
    have : theta p - 1 / 2 ≠ 0 := sub_ne_zero.2 hθ
    positivity
  nlinarith

/-- **Optimal coverage for adjacent-SNP mate-pairs.** For `0 ≤ p ≤ 1` with `p ≠ 1/2`, the
optimal coverage is `optimalCoverage p = 1 / (1 - 2 √(θ (1 - θ)))`, `θ = 2 p (1 - p)`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III, Theorem 3.1. -/
theorem isOptimalCoverage_optimalCoverage {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : p ≠ 1 / 2) : IsOptimalCoverage p (optimalCoverage p) := by
  have hr := sqrt_theta_lt_half hp
  have hr0 : 0 ≤ √(theta p * (1 - theta p)) := Real.sqrt_nonneg _
  set β := 1 - 2 * √(theta p * (1 - theta p)) with hβ
  have hβ0 : 0 < β := by linarith
  have hβ1 : β ≤ 1 := by linarith
  have hcβ : optimalCoverage p * β = 1 := by
    rw [optimalCoverage, ← hβ]
    field_simp
  have hc1 : 1 ≤ optimalCoverage p := by
    rw [optimalCoverage, ← hβ, le_div_iff₀ hβ0]
    linarith
  intro ε hε0 hε1
  refine ⟨eventually_not_suffices hp0 hp1 ?_ hε1, eventually_suffices hp0 hp1 (by linarith) ?_ hε0⟩
  · rw [max_eq_left (by linarith)]
    nlinarith
  · nlinarith

/-- **Coverage in terms of relative entropy.** For `0 < θ < 1`,
`exp (-D(1/2 ‖ θ)) = 2 √(θ (1 - θ))`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III, Eq. (2) and Theorem 3.1. -/
theorem exp_neg_halfDivergence {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    exp (-halfDivergence θ) = 2 * √(θ * (1 - θ)) := by
  have h1' : 0 < 1 - θ := by linarith
  have hs : 0 < √(θ * (1 - θ)) := Real.sqrt_pos.2 (by positivity)
  rw [← Real.exp_log (by positivity : 0 < 2 * √(θ * (1 - θ)))]
  congr 1
  unfold halfDivergence
  rw [Real.log_mul (by norm_num) hs.ne', Real.log_sqrt (by positivity),
    Real.log_mul h0.ne' h1'.ne', Real.log_div (by norm_num) h0.ne',
    Real.log_div (by norm_num) h1'.ne', one_div, Real.log_inv]
  ring

/-- **No finite coverage suffices at `p = 1/2`.** For every coverage `c` and every `ε < 1`,
for all large `n`, no assembler reconstructs every haplotype with probability at least `1 - ε`.

Derived here, not the source's: G. M. Kamath, E. Şaşoğlu and D. Tse, arXiv:1502.01975 (2015),
state nothing at `p = 1/2`, where `θ = 1/2`, `D(θ) = 0` and their formula
`1 / (1 - e^{-D(θ)})` has no finite value. -/
theorem not_suffices_half (c : ℝ) {ε : ℝ} (hε : ε < 1) :
    ∀ᶠ n in atTop, ¬ Suffices (1 / 2) c n ε := by
  refine eventually_not_suffices (by norm_num) (by norm_num) ?_ hε
  have : √(theta (1 / 2) * (1 - theta (1 / 2))) = 1 / 2 := by
    rw [show theta (1 / 2) * (1 - theta (1 / 2)) = (1 / 2) ^ 2 by norm_num [theta]]
    exact Real.sqrt_sq (by norm_num)
  rw [this]
  norm_num

/-- **Optimal coverage for haplotype assembly from adjacent-SNP mate-pairs.** For `0 ≤ p ≤ 1`
with `p ≠ 1/2`, the optimal coverage, for every `ε` with `0 < ε < 1` (`IsOptimalCoverage`), is
`1 / (1 - e^{-D(θ)})` with `θ = 2 p (1 - p)` and `D(θ) = D(1/2 ‖ θ)` in nats: written with
`halfDivergence` for `0 < p < 1`, and `1` for `p = 0` and `p = 1`, where `θ = 0`, `D(θ) = ∞`
and `e^{-D(θ)} = 0` (`halfDivergence` has a junk value at `θ = 0`).

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III, Theorem 3.1. -/
theorem optimal_coverage_adjacent_snp :
    (∀ p : ℝ, 0 < p → p < 1 → p ≠ 1 / 2 →
      IsOptimalCoverage p (1 / (1 - exp (-halfDivergence (theta p))))) ∧
    IsOptimalCoverage 0 1 ∧ IsOptimalCoverage 1 1 := by
  refine ⟨fun p hp0 hp1 hp => ?_, ?_, ?_⟩
  · have ht0 : 0 < theta p := by
      unfold theta
      have : 0 < 1 - p := by linarith
      positivity
    have ht1 : theta p < 1 := by linarith [theta_le_half p]
    rw [exp_neg_halfDivergence ht0 ht1]
    exact isOptimalCoverage_optimalCoverage hp0.le hp1.le hp
  · have h := isOptimalCoverage_optimalCoverage (p := 0) le_rfl zero_le_one (by norm_num)
    have h1 : optimalCoverage 0 = 1 := by norm_num [optimalCoverage, theta]
    rwa [h1] at h
  · have h := isOptimalCoverage_optimalCoverage (p := 1) zero_le_one le_rfl (by norm_num)
    have h1 : optimalCoverage 1 = 1 := by norm_num [optimalCoverage, theta]
    rwa [h1] at h

end Domains.Biology.ComputationalBiology.HaplotypeAssemblyCoverage
