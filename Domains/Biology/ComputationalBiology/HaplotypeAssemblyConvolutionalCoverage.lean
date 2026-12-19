/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeAssemblyCoverage
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.Field.ZMod

/-!
# Optimal coverage for haplotype assembly via convolutional-code free distance

A diploid chromosome carries `n` heterozygous SNPs, one homologue with alleles
`S 0, …, S (n - 1)`. A mate pair starts at a position `i` among the first
`n - insertWidth q` and has separation `j + 1` with probability `q j`; it reports the parity
`S i ⊕ S (i + j + 1)` through a binary symmetric channel with crossover `θ = 2 p (1 - p)`.
The observation `insertObsLaw q p c n S` consists of independent Poisson counts per start,
separation and reported bit, whose means add up to `c n log n` when `0 ≤ c` and
`insertWidth q < n`. Writing the adjacent parities of `S` as a binary input `u`, separation
`j + 1` observes stream `j` of the rate-`1/w` convolutional code with generator
`1 + z + ⋯ + z^j` (`encode`).

## Main results

* `optimal_coverage_convolutional_code`: for `0 ≤ p ≤ 1` with `p ≠ 1/2`, the minimum averaged
  output weight over nonzero inputs is `min {E[W], 2}`, the optimal coverage is
  `1 / (min {E[W], 2} · informationFactor p)` for every separation law with non-catastrophic
  supported generators, and the uniform cases `w = 2` and `w ≥ 3` (free distance `2 w`)
  follow.

## Proof outline

The constants below are those of the proof formalised here. Write `W = insertWidth q`,
`κ = c n log n / (n - W)` for the mean number of pairs per start and
`β = 1 - 2 √(θ (1 - θ))`, which equals `informationFactor p`.

* Code algebra: `(1 + z) (1 + z + ⋯ + z^(s-1)) = 1 + z^s`, so every stream of a nonzero input
  other than a monomial has weight at least `2`, and a monomial has weight `j + 1` in stream
  `j`. Hence the averaged weight is at least `min {E[W], 2}`, attained by `u = 1` or
  `u = 1 + z`. A Bézout identity for the supported generators bounds the input weight
  linearly by the averaged output weight.
* The counts depend on `S` only through its parities, and the likelihood ratio of two parity
  vectors depends only on the pairs whose parity they change. If those pairs have total rate
  `Λ`, the likelihood test between the two errs with probability at most `exp (-Λ β)` and
  ties with probability at least `exp (-Λ β) / (e⁴ (Λ √(θ (1 - θ)) + 1))`.
* Converse: flip a minimum-weight pattern (`z^k` when `E[W] ≤ 2`, else `z^k + z^(k+1)`) in
  any subset of `K = ⌊(n - W) / (W + 2)⌋` disjoint blocks. The blocks are independent binary
  tests, so for every assembler some block hypothesis is recovered with probability at most
  `(1 - t/2)^K`, where `t` is the tie bound at `Λ = κ min {E[W], 2}`; this tends to `0` when
  `c · min {E[W], 2} · β < 1`.
* Achievability: the maximum-likelihood assembler fails with probability at most the sum,
  over nonzero flip patterns `V` of the parities, of `exp (-κ β wt V)`, where `wt V` is the
  total probability of the pairs whose parity `V` changes. Splitting `V` at its first gap of
  length `W` into a first cluster and the rest bounds the sum by `∏ₛ (1 + Aₛ) - 1`, where `Aₛ`
  sums over the clusters starting at `s`. A cluster in the interior has weight at least
  `min {E[W], 2}`, every cluster for large `n` at least the probability of the widest supported
  separation, and long clusters a weight linear in their size, so the product tends to `1` when
  `c · min {E[W], 2} · β > 1`.

## References

* G. M. Kamath, E. Şaşoğlu and D. Tse, *Optimal haplotype assembly from high-throughput
  mate-pair reads*, arXiv:1502.01975 (2015), https://doi.org/10.48550/arXiv.1502.01975,
  Section 4 (Theorems 4.1, 4.3 and 4.5, Lemmas 4.2 and 4.4) and Section 5.
-/

@[expose] public section

namespace WantedExt.Biology.HaplotypeAssemblyConvolutionalCoverageWanted

open MeasureTheory ProbabilityTheory Filter Finset
open Domains.Biology.ComputationalBiology.HaplotypeAssemblyCoverage

/-- The separation-`j` generator `1 + z + ⋯ + z^(j - 1)` over the binary field. -/
noncomputable def insertGenerator (j : ℕ) : Polynomial (ZMod 2) :=
  ∑ k ∈ Finset.range j, Polynomial.X ^ k

/-- Stream `j` of the rate-`1/w` encoder: the finite binary input `u` times
`insertGenerator (j.val + 1)`, with all its output coefficients, including the termination
tail. -/
noncomputable def encode (w : ℕ) (u : Polynomial (ZMod 2)) (j : Fin w) : Polynomial (ZMod 2) :=
  u * insertGenerator (j.val + 1)

/-- The Hamming weight of a finite binary polynomial. -/
def hammingWeight (u : Polynomial (ZMod 2)) : ℕ := u.support.card

/-- The free distance of the encoder, over nonzero finite inputs. -/
noncomputable def freeDistance (w : ℕ) : ℕ :=
  sInf {d | ∃ u : Polynomial (ZMod 2), u ≠ 0 ∧ d = ∑ j : Fin w, hammingWeight (encode w u j)}

/-- Nonnegative stream probabilities summing to one; stream `j` has separation `j.val + 1`. -/
def IsInsertDistribution {w : ℕ} (q : Fin w → ℝ) : Prop :=
  (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1

/-- Uniform separation on `1, …, w`. -/
noncomputable def uniformWeights (w : ℕ) : Fin w → ℝ := fun _ => (w : ℝ)⁻¹

/-- Probability-weighted output Hamming weight. -/
noncomputable def averagedWeight {w : ℕ} (q : Fin w → ℝ) (u : Polynomial (ZMod 2)) : ℝ :=
  ∑ j, q j * (hammingWeight (encode w u j) : ℝ)

/-- The averaged free distance: the infimum of `averagedWeight q u` over nonzero finite
inputs `u`. -/
noncomputable def averagedFreeDistance {w : ℕ} (q : Fin w → ℝ) : ℝ :=
  sInf {d | ∃ u : Polynomial (ZMod 2), u ≠ 0 ∧ d = averagedWeight q u}

/-- Expected separation. -/
noncomputable def expectedInsert {w : ℕ} (q : Fin w → ℝ) : ℝ :=
  ∑ j, q j * (j.val + 1 : ℕ)

/-- The supported generators have gcd `1`: over the binary polynomial ring this is
exactly the condition that they generate the unit ideal. -/
def NonCatastrophic {w : ℕ} (q : Fin w → ℝ) : Prop :=
  Ideal.span {g | ∃ j : Fin w, 0 < q j ∧ g = insertGenerator (j.val + 1)} = ⊤

/-- Largest separation having positive probability, ignoring zero-probability streams. -/
noncomputable def insertWidth {w : ℕ} (q : Fin w → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => 0 < q j).sup fun j => j.val + 1

/-- Parity reported by an error-free mate pair. All supported separations have valid
endpoints when the start lies among the first `n - insertWidth q` positions. The value
at an invalid endpoint is immaterial because that stream has zero probability. -/
def mateParity {w n : ℕ} (q : Fin w → ℝ) (S : Fin n → Bool)
    (i : Fin (n - insertWidth q)) (j : Fin w) : Bool :=
  if h : i.val + j.val + 1 < n then
    xor (S ⟨i.val, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_succ_lt h)⟩)
      (S ⟨i.val + j.val + 1, h⟩)
  else false

/-- Counts of reported parities, indexed by start, separation and reported bit. -/
abbrev InsertObservation {w : ℕ} (q : Fin w → ℝ) (n : ℕ) : Type :=
  Fin (n - insertWidth q) → Fin w → Bool → ℕ

/-- Independent Poisson counts of BSC parity reports: the count at start `i`, stream `j` and
reported bit `b` has mean `c n log n / (n - insertWidth q)` times `q j` times `1 - theta p`
when `b = mateParity q S i j` and `theta p` otherwise, clipped at `0`.
The start is uniform among the common valid positions and independent of separation,
whose law is `q`. The BSC crossover is the prerequisite's `theta p = 2 p (1 - p)`.
This common-start boundary convention keeps both endpoints on the chromosome. -/
noncomputable def insertObsLaw {w : ℕ} (q : Fin w → ℝ) (p c : ℝ) (n : ℕ)
    (S : Fin n → Bool) : Measure (InsertObservation q n) := by
  classical
  exact Measure.pi fun i => Measure.pi fun j => Measure.pi fun b =>
    poissonMeasure (Real.toNNReal
      (c * (n : ℝ) * Real.log n / ((n - insertWidth q : ℕ) : ℝ) * q j *
        (if b = mateParity q S i j then 1 - theta p else theta p)))

/-- Some single assembler reconstructs every haplotype on `n` SNPs up to swapping homologues
with probability at least `1 - ε` under `insertObsLaw q p c n`. -/
def InsertSuffices {w : ℕ} (q : Fin w → ℝ) (p c : ℝ) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ est : InsertObservation q n → Fin n → Bool, ∀ S : Fin n → Bool,
    1 - ε ≤ (insertObsLaw q p c n S).real {ω | parity (est ω) = parity S}

/-- Optimal coverage `c` for the separation law `q` and allele-error probability `p`: for every
`0 < ε < 1`, for all large `n`, coverage `c - ε` does not suffice and coverage `c + ε`
suffices (`InsertSuffices`, success probability at least `1 - ε`). -/
def IsOptimalInsertCoverage {w : ℕ} (q : Fin w → ℝ) (p c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    (∀ᶠ n in atTop, ¬ InsertSuffices q p (c - ε) n ε) ∧
      ∀ᶠ n in atTop, InsertSuffices q p (c + ε) n ε

/-- `1 - exp (-D(1/2 ‖ theta p))`, with the extended-divergence convention at `theta p = 0`. -/
noncomputable def informationFactor (p : ℝ) : ℝ := by
  classical
  exact if theta p = 0 then 1 else 1 - Real.exp (-halfDivergence (theta p))

open Polynomial Real
open scoped Topology ENNReal NNReal Nat



private lemma insertGenerator_coeff (s k : ℕ) :
    (insertGenerator s).coeff k = if k < s then 1 else 0 := by
  unfold insertGenerator
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_ite_eq (Finset.range s) k (fun _ => (1 : ZMod 2))]
  simp

private lemma support_insertGenerator (s : ℕ) : (insertGenerator s).support = Finset.range s := by
  ext k
  rw [mem_support_iff, insertGenerator_coeff, Finset.mem_range]
  split_ifs with h <;> simp [h]

private lemma hammingWeight_insertGenerator (s : ℕ) : hammingWeight (insertGenerator s) = s := by
  rw [hammingWeight, support_insertGenerator, Finset.card_range]

private lemma insertGenerator_ne_zero {s : ℕ} (hs : 1 ≤ s) : insertGenerator s ≠ 0 := by
  intro h
  have := congrArg (fun p => p.coeff 0) h
  simp only [insertGenerator_coeff, coeff_zero] at this
  rw [ite_eq_left (by omega)] at this
  exact one_ne_zero this

private lemma coeff_mul_insertGenerator (u : Polynomial (ZMod 2)) (s t : ℕ) :
    (u * insertGenerator s).coeff t =
      ∑ l ∈ Finset.range s, if l ≤ t then u.coeff (t - l) else 0 := by
  unfold insertGenerator
  rw [Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coeff_mul_X_pow']

/-- Over `ZMod 2`, `(1 + X) (1 + ⋯ + X^(s-1)) = 1 + X^s`. -/
private lemma one_add_X_mul_insertGenerator (s : ℕ) :
    (1 + X) * insertGenerator s = 1 + X ^ s := by
  unfold insertGenerator
  have h := geom_sum_mul (X : Polynomial (ZMod 2)) s
  rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add] at h
  rw [mul_comm, add_comm (1 : Polynomial (ZMod 2)) X, h, add_comm]

private lemma hammingWeight_one_add_X_pow {s : ℕ} (hs : 1 ≤ s) :
    hammingWeight (1 + X ^ s : Polynomial (ZMod 2)) = 2 := by
  rw [hammingWeight]
  have : (1 + X ^ s : Polynomial (ZMod 2)).support = {0, s} := by
    ext k
    rw [mem_support_iff, coeff_add, coeff_one, coeff_X_pow, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases h0 : k = 0
    · subst h0
      simp [show (0 : ℕ) ≠ s by omega]
    · by_cases hk : k = s
      · subst hk
        simp [h0]
      · simp [h0, hk]
  rw [this, Finset.card_pair (by omega)]

private lemma coeff_X_pow_mul_eq (p : Polynomial (ZMod 2)) (d t : ℕ) :
    (X ^ d * p).coeff (t + d) = p.coeff t := by
  rw [coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel]

private lemma hammingWeight_X_pow_mul (p : Polynomial (ZMod 2)) (d : ℕ) :
    hammingWeight (X ^ d * p) = hammingWeight p := by
  unfold hammingWeight
  have : (X ^ d * p).support = p.support.map (addRightEmbedding d) := by
    ext t
    rw [Finset.mem_map, mem_support_iff]
    constructor
    · intro h
      rw [coeff_X_pow_mul'] at h
      split_ifs at h with hd
      · exact ⟨t - d, mem_support_iff.2 h, by simp; omega⟩
      · exact absurd rfl h
    · rintro ⟨k, hk, rfl⟩
      rw [addRightEmbedding_apply, coeff_X_pow_mul_eq]
      exact mem_support_iff.1 hk
  rw [this, Finset.card_map]

/-- A nonzero binary polynomial whose support has one element is a power of `X`. -/
private lemma eq_X_pow_of_card_support_eq_one {u : Polynomial (ZMod 2)}
    (h : u.support.card = 1) : ∃ d, u = X ^ d := by
  obtain ⟨k, x, hx, rfl⟩ := Polynomial.card_support_eq_one.1 h
  have key : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
  have : x = 1 := key x hx
  exact ⟨k, by rw [this, C_1, one_mul]⟩

private lemma natTrailingDegree_eq_natDegree_of_card_support_le_one {u : Polynomial (ZMod 2)}
    (h : u.support.card ≤ 1) : u.natTrailingDegree = u.natDegree := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have h1 : u.natDegree ∈ u.support := natDegree_mem_support_of_ne_zero hu
  have h2 : u.natTrailingDegree ∈ u.support := natTrailingDegree_mem_support_of_ne_zero hu
  exact Finset.card_le_one.1 h _ h2 _ h1

private lemma two_le_card_support_of_natTrailingDegree_lt {u : Polynomial (ZMod 2)}
    (h : u.natTrailingDegree < u.natDegree) : 2 ≤ u.support.card := by
  by_contra hc
  have := natTrailingDegree_eq_natDegree_of_card_support_le_one (by omega : u.support.card ≤ 1)
  omega

/-- The product of a non-monomial with a nonzero binary polynomial is a non-monomial. -/
private lemma two_le_hammingWeight_mul {u g : Polynomial (ZMod 2)} (hu : 2 ≤ u.support.card)
    (hg : g ≠ 0) : 2 ≤ hammingWeight (u * g) := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hlt : u.natTrailingDegree < u.natDegree := by
    rcases (natTrailingDegree_le_natDegree (p := u)).lt_or_eq with h | h
    · exact h
    · exfalso
      have hsub : u.support ⊆ {u.natDegree} := by
        intro k hk
        rw [Finset.mem_singleton]
        have h1 := le_natDegree_of_mem_supp k hk
        have h2 := natTrailingDegree_le_of_mem_supp k hk
        omega
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega
  rw [hammingWeight]
  apply two_le_card_support_of_natTrailingDegree_lt
  rw [natTrailingDegree_mul hu0 hg, natDegree_mul hu0 hg]
  have := natTrailingDegree_le_natDegree (p := g)
  omega


/-- A nonzero binary polynomial is a power of `X` or has at least two monomials. -/
private lemma eq_X_pow_or_two_le {u : Polynomial (ZMod 2)} (hu : u ≠ 0) :
    (∃ d, u = X ^ d) ∨ 2 ≤ u.support.card := by
  have h1 : 1 ≤ u.support.card := Finset.card_pos.2 (support_nonempty.2 hu)
  rcases (show u.support.card = 1 ∨ 2 ≤ u.support.card by omega) with h | h
  · exact Or.inl (eq_X_pow_of_card_support_eq_one h)
  · exact Or.inr h

private lemma hammingWeight_encode_X_pow (w d : ℕ) (j : Fin w) :
    hammingWeight (encode w (X ^ d) j) = j.val + 1 := by
  rw [encode, hammingWeight_X_pow_mul, hammingWeight_insertGenerator]

private lemma two_le_hammingWeight_encode {w : ℕ} {u : Polynomial (ZMod 2)}
    (hu : 2 ≤ u.support.card) (j : Fin w) : 2 ≤ hammingWeight (encode w u j) :=
  two_le_hammingWeight_mul hu (insertGenerator_ne_zero (by omega))

private lemma hammingWeight_encode_one_add_X (w : ℕ) (j : Fin w) :
    hammingWeight (encode w (1 + X) j) = 2 := by
  rw [encode, one_add_X_mul_insertGenerator, hammingWeight_one_add_X_pow (by omega)]

private lemma averagedWeight_X_pow {w : ℕ} (q : Fin w → ℝ) (d : ℕ) :
    averagedWeight q (X ^ d) = expectedInsert q := by
  unfold averagedWeight expectedInsert
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hammingWeight_encode_X_pow]

private lemma averagedWeight_one_add_X {w : ℕ} {q : Fin w → ℝ} (hq : IsInsertDistribution q) :
    averagedWeight q (1 + X) = 2 := by
  unfold averagedWeight
  simp_rw [hammingWeight_encode_one_add_X]
  rw [← Finset.sum_mul, hq.2]
  norm_num

private lemma two_le_averagedWeight {w : ℕ} {q : Fin w → ℝ} (hq : IsInsertDistribution q)
    {u : Polynomial (ZMod 2)} (hu : 2 ≤ u.support.card) : 2 ≤ averagedWeight q u := by
  unfold averagedWeight
  calc (2 : ℝ) = ∑ j, q j * 2 := by rw [← Finset.sum_mul, hq.2]; norm_num
    _ ≤ ∑ j, q j * (hammingWeight (encode w u j) : ℝ) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hq.1 j)
        exact_mod_cast two_le_hammingWeight_encode hu j

private lemma min_le_averagedWeight {w : ℕ} {q : Fin w → ℝ} (hq : IsInsertDistribution q)
    {u : Polynomial (ZMod 2)} (hu : u ≠ 0) : min (expectedInsert q) 2 ≤ averagedWeight q u := by
  rcases eq_X_pow_or_two_le hu with ⟨d, rfl⟩ | h
  · rw [averagedWeight_X_pow]
    exact min_le_left _ _
  · exact (min_le_right _ _).trans (two_le_averagedWeight hq h)

private theorem isLeast_averagedWeight {w : ℕ} {q : Fin w → ℝ} (hq : IsInsertDistribution q) :
    IsLeast {d | ∃ u : Polynomial (ZMod 2), u ≠ 0 ∧ d = averagedWeight q u}
      (min (expectedInsert q) 2) := by
  refine ⟨?_, ?_⟩
  · rcases le_total (expectedInsert q) 2 with h | h
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [min_eq_left h, ← pow_zero (X : Polynomial (ZMod 2)), averagedWeight_X_pow]
    · refine ⟨1 + X, ?_, ?_⟩
      · intro h0
        have := congrArg (fun p => p.coeff 0) h0
        simp at this
      · rw [min_eq_right h, averagedWeight_one_add_X hq]
  · rintro d ⟨u, hu, rfl⟩
    exact min_le_averagedWeight hq hu

private theorem averagedFreeDistance_eq {w : ℕ} {q : Fin w → ℝ} (hq : IsInsertDistribution q) :
    averagedFreeDistance q = min (expectedInsert q) 2 :=
  (isLeast_averagedWeight hq).csInf_eq

private theorem freeDistance_eq {w : ℕ} (hw : 3 ≤ w) : freeDistance w = 2 * w := by
  have hnz : (1 + X : Polynomial (ZMod 2)) ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff 0) h0
    simp at this
  have hleast : IsLeast {d | ∃ u : Polynomial (ZMod 2), u ≠ 0 ∧
      d = ∑ j : Fin w, hammingWeight (encode w u j)} (2 * w) := by
    refine ⟨⟨1 + X, hnz, ?_⟩, ?_⟩
    · simp_rw [hammingWeight_encode_one_add_X]
      simp [mul_comm]
    · rintro d ⟨u, hu, rfl⟩
      rcases eq_X_pow_or_two_le hu with ⟨e, rfl⟩ | h
      · simp_rw [hammingWeight_encode_X_pow]
        calc 2 * w = ∑ _j : Fin w, 2 := by simp [mul_comm]
          _ ≤ ∑ j : Fin w, (j.val + 1) := by
              rw [Fin.sum_univ_eq_sum_range (fun j => j + 1), Finset.sum_add_distrib]
              have h := Finset.sum_range_id_mul_two w
              simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, mul_one]
              have h3 : 3 * (w - 1) ≤ w * (w - 1) := Nat.mul_le_mul_right _ hw
              omega
      · calc 2 * w = ∑ _j : Fin w, 2 := by simp [mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun j _ => two_le_hammingWeight_encode h j
  exact hleast.csInf_eq

/-- **Non-catastrophic codes have output weight growing with the input weight.** -/
private lemma exists_card_support_le {w : ℕ} {q : Fin w → ℝ} (hcode : NonCatastrophic q) :
    ∃ D : ℕ, ∀ u : Polynomial (ZMod 2), u.support.card ≤
      (D + 1) * ∑ j ∈ Finset.univ.filter (fun j => 0 < q j), hammingWeight (encode w u j) := by
  classical
  set f : {j : Fin w // 0 < q j} → Polynomial (ZMod 2) := fun j => insertGenerator (j.1.val + 1)
    with hf
  have hset : {g | ∃ j : Fin w, 0 < q j ∧ g = insertGenerator (j.val + 1)} = Set.range f := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_range, hf, Subtype.exists]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, rfl⟩
  have h1 : (1 : Polynomial (ZMod 2)) ∈ Ideal.span (Set.range f) := by
    rw [← hset, hcode]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h1
  refine ⟨Finset.univ.sup fun i => (c i).natDegree, fun u => ?_⟩
  set D := Finset.univ.sup fun i => (c i).natDegree with hD
  have hu : u = ∑ i, c i * (f i * u) := by
    calc u = (∑ i, c i • f i) * u := by rw [hc, one_mul]
      _ = ∑ i, c i * (f i * u) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_eq_mul, mul_assoc]
  have hsub : u.support ⊆ Finset.univ.biUnion fun i =>
      (f i * u).support.biUnion fun b => Finset.Icc b (b + D) := by
    intro k hk
    rw [mem_support_iff] at hk
    rw [hu, finsetSum_coeff] at hk
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rw [coeff_mul] at hi
    obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    have ha : (c i).coeff x.1 ≠ 0 := left_ne_zero_of_mul hx0
    have hb : (f i * u).coeff x.2 ≠ 0 := right_ne_zero_of_mul hx0
    have hxk := Finset.mem_antidiagonal.1 hx
    have hdeg : x.1 ≤ D :=
      (le_natDegree_of_ne_zero ha).trans (Finset.le_sup (f := fun i => (c i).natDegree)
        (Finset.mem_univ i))
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc]
    exact ⟨i, x.2, mem_support_iff.2 hb, by omega, by omega⟩
  calc u.support.card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ i, ((f i * u).support.biUnion fun b => Finset.Icc b (b + D)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ i, (D + 1) * (f i * u).support.card := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine Finset.card_biUnion_le.trans ?_
        simp only [Nat.card_Icc, show ∀ x, x + D + 1 - x = D + 1 by omega]
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (D + 1) * ∑ j ∈ Finset.univ.filter (fun j => 0 < q j), hammingWeight (encode w u j) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_subtype (Finset.univ.filter (fun j => 0 < q j))
          (p := fun j => 0 < q j) (by simp)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hammingWeight, encode, hf, mul_comm]

/-- **Linear growth of the averaged weight.** -/
private lemma exists_mul_card_le_averagedWeight {w : ℕ} {q : Fin w → ℝ}
    (hq : IsInsertDistribution q) (hcode : NonCatastrophic q) :
    ∃ β : ℝ, 0 < β ∧ ∀ u : Polynomial (ZMod 2), β * u.support.card ≤ averagedWeight q u := by
  classical
  obtain ⟨D, hD⟩ := exists_card_support_le hcode
  set P := Finset.univ.filter (fun j : Fin w => 0 < q j) with hP
  have hPne : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : ∑ j, q j = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have : j ∉ P := by rw [h]; exact Finset.notMem_empty j
      rw [hP, Finset.mem_filter] at this
      push Not at this
      exact le_antisymm (this (Finset.mem_univ j)) (hq.1 j)
    rw [hq.2] at this
    exact one_ne_zero this
  obtain ⟨j0, hj0, hmin⟩ := P.exists_min_image q hPne
  have hq0 : 0 < q j0 := (Finset.mem_filter.1 hj0).2
  refine ⟨q j0 / (D + 1), by positivity, fun u => ?_⟩
  have h1 := hD u
  calc q j0 / (D + 1) * u.support.card
      ≤ q j0 / (D + 1) * ((D + 1) * ∑ j ∈ P, (hammingWeight (encode w u j) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact_mod_cast h1
    _ = ∑ j ∈ P, q j0 * (hammingWeight (encode w u j) : ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp
    _ ≤ ∑ j ∈ P, q j * (hammingWeight (encode w u j) : ℝ) :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hmin j hj) (by positivity)
    _ ≤ averagedWeight q u := by
        unfold averagedWeight
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun j _ _ => mul_nonneg (hq.1 j) (by positivity)


/-! ## Poisson counts under two parity hypotheses -/

section TwoParity

private lemma sum_subtype_filter {ι M : Type*} [Fintype ι] [AddCommMonoid M] (p P : ι → Prop)
    [DecidablePred p] [DecidablePred P] (f : ι → M) :
    ∑ k : Subtype p with P k.1, f k.1 = ∑ k with p k ∧ P k, f k := by
  rw [Finset.sum_filter, ← Finset.sum_subtype (Finset.univ.filter p) (by simp)
    (fun k => if P k then f k else 0), ← Finset.sum_filter, Finset.filter_filter]

/-- **Sums of independent Poisson counts over two disjoint index sets.** -/
private theorem map_sums_disjoint_pi_poissonMeasure {ι : Type*} [Fintype ι]
    (r : ι → ℝ≥0) (A B : Finset ι) (hAB : Disjoint A B) :
    (Measure.pi fun k => poissonMeasure (r k)).map
        (fun x : ι → ℕ => (∑ k ∈ A, x k, ∑ k ∈ B, x k)) =
      (poissonMeasure (∑ k ∈ A, r k)).prod (poissonMeasure (∑ k ∈ B, r k)) := by
  classical
  set p : ι → Prop := fun k => k ∈ A ∨ k ∈ B with hp
  have he := measurePreserving_piEquivPiSubtypeProd (fun k => poissonMeasure (r k)) p
  have hfA : ∀ {M : Type} [AddCommMonoid M] (f : ι → M),
      ∑ k : Subtype p with k.1 ∈ A, f k.1 = ∑ k ∈ A, f k := by
    intro M _ f
    rw [sum_subtype_filter p (· ∈ A) f]
    congr 1
    ext k
    simp only [hp, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hfB : ∀ {M : Type} [AddCommMonoid M] (f : ι → M),
      ∑ k : Subtype p with ¬ k.1 ∈ A, f k.1 = ∑ k ∈ B, f k := by
    intro M _ f
    rw [sum_subtype_filter p (fun k => ¬ k ∈ A) f]
    congr 1
    ext k
    simp only [hp, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
    · intro h
      exact ⟨Or.inr h, Finset.disjoint_right.1 hAB h⟩
  set g : (Subtype p → ℕ) → ℕ × ℕ :=
    fun y => (∑ k with k.1 ∈ A, y k, ∑ k with ¬ k.1 ∈ A, y k) with hg
  have hstat : (fun x : ι → ℕ => (∑ k ∈ A, x k, ∑ k ∈ B, x k)) =
      g ∘ Prod.fst ∘ MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℕ) p := by
    funext x
    change (∑ k ∈ A, x k, ∑ k ∈ B, x k) =
      (∑ k : Subtype p with k.1 ∈ A, x k.1, ∑ k : Subtype p with ¬ k.1 ∈ A, x k.1)
    rw [hfA x, hfB x]
  have hmeas_g : Measurable g := measurable_of_countable _
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℕ) p with he_def
  have h := map_sums_pi_poissonMeasure (fun k : Subtype p => r k.1) (fun k => k.1 ∈ A)
  rw [hfA r, hfB r] at h
  rw [hstat, ← Measure.map_map hmeas_g (measurable_fst.comp e.measurable),
    ← Measure.map_map measurable_fst e.measurable, he.map_eq, Measure.map_fst_prod]
  have h1 : (Measure.pi fun i : {i // ¬ p i} => poissonMeasure (r i)) Set.univ = 1 :=
    measure_univ
  rw [h1, one_smul]
  exact h

/-! ### Flattening and regrouping product measures on countable spaces -/

private lemma pi_real_singleton {ι : Type*} [Fintype ι] {X : Type*} [MeasurableSpace X]
    (μ : ι → Measure X) [∀ i, SigmaFinite (μ i)] (z : ι → X) :
    (Measure.pi μ).real {z} = ∏ i, (μ i).real {z i} := by
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  rfl

private theorem map_flatten {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : α → β → γ → Measure ℕ) [∀ i j b, SigmaFinite (μ i j b)] :
    (Measure.pi fun i => Measure.pi fun j => Measure.pi fun b => μ i j b).map
        (fun ω (k : (α × β) × γ) => ω k.1.1 k.1.2 k.2) =
      Measure.pi fun k : (α × β) × γ => μ k.1.1 k.1.2 k.2 := by
  refine Measure.ext_of_singleton fun z => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton z)]
  have hpre : (fun ω : α → β → γ → ℕ => fun (k : (α × β) × γ) => ω k.1.1 k.1.2 k.2) ⁻¹' {z} =
      {fun i j b => z ((i, j), b)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      rfl
    · rintro rfl
      rfl
  rw [hpre, Measure.pi_singleton, Measure.pi_singleton, Fintype.prod_prod_type,
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.pi_singleton]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Measure.pi_singleton]

private theorem map_regroup {J κ : Type*} [Fintype J] [Fintype κ] [DecidableEq κ]
    (f : J → κ) (μ : J × Bool → Measure ℕ) [∀ k, SigmaFinite (μ k)] :
    (Measure.pi μ).map (fun z (o : κ) (x : {y // f y = o} × Bool) => z (x.1.1, x.2)) =
      Measure.pi fun o => Measure.pi fun x : {y // f y = o} × Bool => μ (x.1.1, x.2) := by
  refine Measure.ext_of_singleton fun g => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton g)]
  have hpre : (fun z : J × Bool → ℕ => fun (o : κ) (x : {y // f y = o} × Bool) =>
      z (x.1.1, x.2)) ⁻¹' {g} = {fun k => g (f k.1) (⟨k.1, rfl⟩, k.2)} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      rfl
    · rintro rfl
      funext o x
      obtain ⟨⟨y, rfl⟩, b⟩ := x
      rfl
  rw [hpre, Measure.pi_singleton, Measure.pi_singleton]
  have hrhs : ∀ o, (Measure.pi fun x : {y // f y = o} × Bool => μ (x.1.1, x.2)) {g o} =
      ∏ y : {y // f y = o}, ∏ b : Bool, μ (y.1, b) {g (f y.1) (⟨y.1, rfl⟩, b)} := by
    intro o
    rw [Measure.pi_singleton, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun y _ => Finset.prod_congr rfl fun b _ => ?_
    obtain ⟨y, rfl⟩ := y
    rfl
  simp_rw [hrhs]
  rw [Fintype.prod_fiberwise f (fun y => ∏ b : Bool, μ (y, b) {g (f y) (⟨y, rfl⟩, b)}),
    Fintype.prod_prod_type]

/-! ### Two parity hypotheses -/

variable {J : Type*} [Fintype J]

/-- Rate of the count `k = (π, b)`: `lam π (1 - θ)` if `b` is the parity `par π` and `lam π θ`
otherwise. -/
private noncomputable def twoRate (lam : J → ℝ≥0) (θ : ℝ) (par : J → Bool) (k : J × Bool) : ℝ≥0 :=
  lam k.1 * Real.toNNReal (if k.2 = par k.1 then 1 - θ else θ)

/-- Independent Poisson counts with rates `twoRate`. -/
private noncomputable def twoLaw (lam : J → ℝ≥0) (θ : ℝ) (par : J → Bool) : Measure (J × Bool → ℕ)
    :=
  Measure.pi fun k => poissonMeasure (twoRate lam θ par k)

private instance (lam : J → ℝ≥0) (θ : ℝ) (par : J → Bool) : IsProbabilityMeasure (twoLaw lam θ par)
    := by
  unfold twoLaw
  infer_instance

/-- Counts on `D` agreeing with `par`. -/
private def rightCount (D : Finset J) (par : J → Bool) (z : J × Bool → ℕ) : ℕ :=
  ∑ y ∈ D, z (y, par y)

/-- Counts on `D` disagreeing with `par`. -/
private def wrongCount (D : Finset J) (par : J → Bool) (z : J × Bool → ℕ) : ℕ :=
  ∑ y ∈ D, z (y, !par y)

private lemma pois_pair (l a b : ℝ) (hab : a + b = 1) (x y : ℕ) :
    exp (-(l * a)) * (l * a) ^ x / (x ! : ℝ) * (exp (-(l * b)) * (l * b) ^ y / (y ! : ℝ)) =
      exp (-l) * l ^ (x + y) / ((x ! : ℝ) * (y ! : ℝ)) * (a ^ x * b ^ y) := by
  have he : exp (-(l * a)) * exp (-(l * b)) = exp (-l) := by
    rw [← exp_add]
    congr 1
    linear_combination (-l) * hab
  have hx : (x ! : ℝ) ≠ 0 := by positivity
  have hy : (y ! : ℝ) ≠ 0 := by positivity
  rw [← he, mul_pow, mul_pow, pow_add]
  field_simp

private lemma pair_factor (l : ℝ≥0) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (c : Bool) (x : Bool → ℕ) :
    ∏ b : Bool, (poissonMeasure (l * Real.toNNReal (if b = c then 1 - θ else θ))).real {x b} =
      exp (-(l : ℝ)) * (l : ℝ) ^ (x true + x false) / ((x true)! * (x false)!) *
        ((1 - θ) ^ (x c) * θ ^ (x (!c))) := by
  rw [Fintype.prod_bool]
  have h1' : 0 ≤ 1 - θ := by linarith
  cases c
  · simp only [poissonMeasure_real_singleton, NNReal.coe_mul, Bool.true_eq_false,
      ↓reduceIte, Bool.not_false, Real.coe_toNNReal _ h0,
      Real.coe_toNNReal _ h1']
    rw [pois_pair (l : ℝ) θ (1 - θ) (by ring), mul_comm (θ ^ _), add_comm (x true) (x false),
      mul_comm ((x true)! : ℝ)]
  · simp only [poissonMeasure_real_singleton, NNReal.coe_mul,
      Bool.false_eq_true, ↓reduceIte, Bool.not_true, Real.coe_toNNReal _ h0,
      Real.coe_toNNReal _ h1']
    exact pois_pair (l : ℝ) (1 - θ) θ (by ring) _ _

/-- The part of the mass of `z` that does not depend on the parities on `D`. -/
private noncomputable def twoK [DecidableEq J] (lam : J → ℝ≥0) (θ : ℝ) (par : J → Bool)
    (D : Finset J) (z : J × Bool → ℕ) : ℝ :=
  (∏ y ∈ D, exp (-(lam y : ℝ)) * (lam y : ℝ) ^ (z (y, true) + z (y, false)) /
      ((z (y, true))! * (z (y, false))!)) *
    ∏ y ∈ Dᶜ, ∏ b : Bool, (poissonMeasure (twoRate lam θ par (y, b))).real {z (y, b)}

private lemma twoK_nonneg [DecidableEq J] (lam : J → ℝ≥0) (θ : ℝ) (par : J → Bool) (D : Finset J)
    (z : J × Bool → ℕ) : 0 ≤ twoK lam θ par D z := by
  unfold twoK
  refine mul_nonneg (Finset.prod_nonneg fun y _ => by positivity)
    (Finset.prod_nonneg fun y _ => Finset.prod_nonneg fun b _ => measureReal_nonneg)

/-- **Mass of a count vector under a parity hypothesis.** If `par'` agrees with `par` off `D`,
the mass of `z` under `twoLaw lam θ par'` is `twoK … z (1 - θ)^R θ^W`, with `R` and `W` the counts
on `D` agreeing and disagreeing with `par'`. -/
private theorem twoLaw_real_singleton [DecidableEq J] (lam : J → ℝ≥0) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) (D : Finset J) (par par' : J → Bool) (hagree : ∀ y ∉ D, par' y = par y)
    (z : J × Bool → ℕ) :
    (twoLaw lam θ par').real {z} = twoK lam θ par D z *
      ((1 - θ) ^ (rightCount D par' z) * θ ^ (wrongCount D par' z)) := by
  rw [twoLaw, pi_real_singleton, Fintype.prod_prod_type, ← Finset.prod_mul_prod_compl D]
  have hD : ∏ y ∈ D, ∏ b : Bool, (poissonMeasure (twoRate lam θ par' (y, b))).real {z (y, b)} =
      (∏ y ∈ D, exp (-(lam y : ℝ)) * (lam y : ℝ) ^ (z (y, true) + z (y, false)) /
        ((z (y, true))! * (z (y, false))!)) *
        ((1 - θ) ^ (rightCount D par' z) * θ ^ (wrongCount D par' z)) := by
    rw [rightCount, wrongCount, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun y _ => ?_
    exact pair_factor (lam y) h0 h1 (par' y) (fun b => z (y, b))
  have hDc : ∏ y ∈ Dᶜ, ∏ b : Bool, (poissonMeasure (twoRate lam θ par' (y, b))).real {z (y, b)} =
      ∏ y ∈ Dᶜ, ∏ b : Bool, (poissonMeasure (twoRate lam θ par (y, b))).real {z (y, b)} := by
    refine Finset.prod_congr rfl fun y hy => ?_
    rw [Finset.mem_compl] at hy
    simp only [twoRate, hagree y hy]
  rw [hD, hDc, twoK]
  ring

/-- **Law of the agreeing and disagreeing counts.** -/
private theorem map_counts_twoLaw (lam : J → ℝ≥0) (θ : ℝ) (D : Finset J) (par : J → Bool) :
    (twoLaw lam θ par).map (fun z => (rightCount D par z, wrongCount D par z)) =
      (poissonMeasure ((∑ y ∈ D, lam y) * Real.toNNReal (1 - θ))).prod
        (poissonMeasure ((∑ y ∈ D, lam y) * Real.toNNReal θ)) := by
  classical
  have hinj : ∀ (c : J → Bool), Set.InjOn (fun y => (y, c y)) D := by
    intro c y _ y' _ h
    exact (Prod.mk.inj h).1
  have hA : ∀ z : J × Bool → ℕ, rightCount D par z = ∑ k ∈ D.image (fun y => (y, par y)), z k :=
    fun z => (Finset.sum_image (hinj par)).symm
  have hB : ∀ z : J × Bool → ℕ, wrongCount D par z =
      ∑ k ∈ D.image (fun y => (y, !par y)), z k :=
    fun z => (Finset.sum_image (hinj fun y => !par y)).symm
  have hdisj : Disjoint (D.image (fun y => (y, par y))) (D.image (fun y => (y, !par y))) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨y', -, h⟩ := Finset.mem_image.1 hk'
    have h1 := (Prod.mk.inj h).1
    have h2 := (Prod.mk.inj h).2
    subst h1
    exact Bool.not_ne_self _ h2
  have h := map_sums_disjoint_pi_poissonMeasure (twoRate lam θ par) _ _ hdisj
  rw [Finset.sum_image (hinj par), Finset.sum_image (hinj fun y => !par y)] at h
  simp only [twoRate, ite_true, Bool.not_ne_self, ite_false, ← Finset.sum_mul] at h
  rw [twoLaw]
  convert h using 2
  · funext z
    rw [hA, hB]
  · rfl

private lemma race_exponent {κ θ : ℝ} (hκ : 0 ≤ κ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (√(κ * (1 - θ)) - √(κ * θ)) ^ 2 = κ * (1 - 2 * √(θ * (1 - θ))) := by
  rw [Real.sqrt_mul hκ, Real.sqrt_mul hκ, ← mul_sub, mul_pow, Real.sq_sqrt hκ, sub_sq,
    Real.sq_sqrt (by linarith), Real.sq_sqrt h0, Real.sqrt_mul h0]
  ring

private lemma tie_root {κ θ : ℝ} (hκ : 0 ≤ κ) :
    √(κ * (1 - θ) * (κ * θ)) = κ * √(θ * (1 - θ)) := by
  rw [show κ * (1 - θ) * (κ * θ) = κ ^ 2 * (θ * (1 - θ)) by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hκ]

private lemma measure_setOf_singleton_eq_zero {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] (μ : Measure X) : μ {z | μ {z} = 0} = 0 := by
  rw [← Measure.tsum_indicator_apply_singleton μ _ (Set.to_countable _).measurableSet]
  refine tsum_eq_zero_iff.2 fun z => ?_
  by_cases hz : z ∈ {z | μ {z} = 0}
  · rw [Set.indicator_of_mem hz]
    exact hz
  · rw [Set.indicator_of_notMem hz]

omit [Fintype J] in
private lemma rightCount_flip (D : Finset J) (par par' : J → Bool)
    (hD : ∀ y, y ∈ D ↔ par y ≠ par' y)
    (z : J × Bool → ℕ) : rightCount D par' z = wrongCount D par z := by
  refine Finset.sum_congr rfl fun y hy => ?_
  have := (hD y).1 hy
  congr 2
  revert this
  cases par y <;> cases par' y <;> simp

omit [Fintype J] in
private lemma wrongCount_flip (D : Finset J) (par par' : J → Bool)
    (hD : ∀ y, y ∈ D ↔ par y ≠ par' y)
    (z : J × Bool → ℕ) : wrongCount D par' z = rightCount D par z := by
  refine Finset.sum_congr rfl fun y hy => ?_
  have := (hD y).1 hy
  congr 2
  revert this
  cases par y <;> cases par' y <;> simp

omit [Fintype J] in
private lemma agree_of_notMem (D : Finset J) (par par' : J → Bool)
    (hD : ∀ y, y ∈ D ↔ par y ≠ par' y) :
    ∀ y ∉ D, par' y = par y := by
  intro y hy
  by_contra h
  exact hy ((hD y).2 (Ne.symm h))

/-- **A likelihood-ratio test between two parity hypotheses.** For `0 ≤ θ < 1/2`, under `par`,
the alternative `par'` is at least as likely as `par` with probability at most
`exp (-Λ (1 - 2 √(θ (1 - θ))))`, `Λ = ∑_{y ∈ D} lam y`, where `D` is where they differ. -/
private theorem twoLaw_le_alt_le (lam : J → ℝ≥0) {θ : ℝ} (h0 : 0 ≤ θ) (hθ : θ < 1 / 2)
    (D : Finset J) (par par' : J → Bool) (hD : ∀ y, y ∈ D ↔ par y ≠ par' y) :
    twoLaw lam θ par {z | (twoLaw lam θ par).real {z} ≤ (twoLaw lam θ par').real {z}} ≤
      ENNReal.ofReal (exp (-((∑ y ∈ D, (lam y : ℝ)) * (1 - 2 * √(θ * (1 - θ)))))) := by
  classical
  set μ := twoLaw lam θ par with hμ
  have h1 : θ ≤ 1 := by linarith
  have hag := agree_of_notMem D par par' hD
  set stat : (J × Bool → ℕ) → ℕ × ℕ := fun z => (rightCount D par z, wrongCount D par z)
    with hstat
  have hsub : {z | μ.real {z} ≤ (twoLaw lam θ par').real {z}} ⊆
      {z | μ {z} = 0} ∪ stat ⁻¹' {u | u.1 ≤ u.2} := by
    intro z hz
    by_cases hz0 : μ {z} = 0
    · exact Or.inl hz0
    right
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hstat]
    by_contra hlt
    push Not at hlt
    have hP := twoLaw_real_singleton lam h0 h1 D par par (fun _ _ => rfl) z
    have hP' := twoLaw_real_singleton lam h0 h1 D par par' hag z
    rw [rightCount_flip D par par' hD, wrongCount_flip D par par' hD] at hP'
    have hpos : 0 < μ.real {z} := ENNReal.toReal_pos hz0 (measure_ne_top _ _)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    set R := rightCount D par z
    set W := wrongCount D par z
    set X := twoK lam θ par D z * (1 - θ) ^ W * θ ^ W with hX
    have hPX : μ.real {z} = X * (1 - θ) ^ (d + 1) := by
      rw [hμ, hP, hd, hX]
      ring
    have hP'X : (twoLaw lam θ par').real {z} = X * θ ^ (d + 1) := by
      rw [hP', hd, hX]
      ring
    have hX0 : 0 < X := by
      rw [hPX] at hpos
      exact pos_of_mul_pos_left hpos (pow_nonneg (by linarith) _)
    have hlt' : θ ^ (d + 1) < (1 - θ) ^ (d + 1) :=
      pow_lt_pow_left₀ (by linarith) h0 (by omega)
    have : (twoLaw lam θ par').real {z} < μ.real {z} := by
      rw [hPX, hP'X]
      exact mul_lt_mul_of_pos_left hlt' hX0
    exact absurd hz (not_le.2 this)
  set Λ : ℝ≥0 := ∑ y ∈ D, lam y with hΛ
  have hba : Λ * Real.toNNReal θ ≤ Λ * Real.toNNReal (1 - θ) := by
    gcongr
    linarith
  calc μ {z | μ.real {z} ≤ (twoLaw lam θ par').real {z}}
      ≤ μ ({z | μ {z} = 0} ∪ stat ⁻¹' {u | u.1 ≤ u.2}) := measure_mono hsub
    _ ≤ μ {z | μ {z} = 0} + μ (stat ⁻¹' {u | u.1 ≤ u.2}) := measure_union_le _ _
    _ = μ.map stat {u | u.1 ≤ u.2} := by
        rw [measure_setOf_singleton_eq_zero, zero_add,
          Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
    _ ≤ _ := by
        rw [hμ, hstat, map_counts_twoLaw]
        refine (ProbabilityTheory.poissonRace_le hba).trans (le_of_eq ?_)
        congr 2
        rw [NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ h0,
          Real.coe_toNNReal _ (by linarith), race_exponent (NNReal.coe_nonneg _) h0 h1,
          hΛ, NNReal.coe_sum]

/-- **Tie between the agreeing and disagreeing counts.** -/
private theorem le_twoLaw_tie (lam : J → ℝ≥0) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (D : Finset J)
    (par : J → Bool) :
    ENNReal.ofReal (exp (-((∑ y ∈ D, (lam y : ℝ)) * (1 - 2 * √(θ * (1 - θ))))) /
        (exp 4 * ((∑ y ∈ D, (lam y : ℝ)) * √(θ * (1 - θ)) + 1))) ≤
      twoLaw lam θ par {z | rightCount D par z = wrongCount D par z} := by
  set Λ : ℝ≥0 := ∑ y ∈ D, lam y with hΛ
  have h := ProbabilityTheory.le_poissonTie (Λ * Real.toNNReal (1 - θ)) (Λ * Real.toNNReal θ)
  rw [NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ h0, Real.coe_toNNReal _ (by linarith),
    race_exponent (NNReal.coe_nonneg _) h0 h1, tie_root (NNReal.coe_nonneg _), hΛ,
    NNReal.coe_sum] at h
  refine h.trans (le_of_eq ?_)
  rw [← map_counts_twoLaw, Measure.map_apply (measurable_of_countable _)
    (Set.to_countable _).measurableSet]
  rfl

/-- **The majority hypothesis is at least as likely.** -/
private theorem twoLaw_real_le_of_wrong_le (lam : J → ℝ≥0) {θ : ℝ} (h0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2)
    (D : Finset J) (par par' : J → Bool) (hD : ∀ y, y ∈ D ↔ par y ≠ par' y) (z : J × Bool → ℕ)
    (h : wrongCount D par z ≤ rightCount D par z) :
    (twoLaw lam θ par').real {z} ≤ (twoLaw lam θ par).real {z} := by
  classical
  have h1 : θ ≤ 1 := by linarith
  have hP := twoLaw_real_singleton lam h0 h1 D par par (fun _ _ => rfl) z
  have hP' := twoLaw_real_singleton lam h0 h1 D par par' (agree_of_notMem D par par' hD) z
  rw [rightCount_flip D par par' hD, wrongCount_flip D par par' hD] at hP'
  rw [hP, hP']
  refine mul_le_mul_of_nonneg_left ?_ (twoK_nonneg _ _ _ _ _)
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h
  rw [he]
  have hA : θ ≤ 1 - θ := by linarith
  have := pow_le_pow_left₀ h0 hA e
  calc (1 - θ) ^ wrongCount D par z * θ ^ (wrongCount D par z + e)
      = (1 - θ) ^ wrongCount D par z * θ ^ wrongCount D par z * θ ^ e := by ring
    _ ≤ (1 - θ) ^ wrongCount D par z * θ ^ wrongCount D par z * (1 - θ) ^ e :=
        mul_le_mul_of_nonneg_left this
          (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg h0 _))
    _ = _ := by ring


end TwoParity

/-! ## The sampling model in flat coordinates -/

section Model

variable {w : ℕ}

private lemma theta_nonneg' {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ theta p := by
  unfold theta
  have : 0 ≤ 1 - p := by linarith
  positivity

private lemma theta_le_half' (p : ℝ) : theta p ≤ 1 / 2 := by
  unfold theta
  nlinarith [sq_nonneg (p - 1 / 2)]

private lemma theta_lt_half' {p : ℝ} (hp : p ≠ 1 / 2) : theta p < 1 / 2 := by
  unfold theta
  have : 0 < (p - 1 / 2) ^ 2 := by
    have : p - 1 / 2 ≠ 0 := sub_ne_zero.2 hp
    positivity
  nlinarith

private lemma le_insertWidth {q : Fin w → ℝ} {j : Fin w} (hj : 0 < q j) : j.val + 1 ≤ insertWidth q
    := by
  classical
  unfold insertWidth
  exact Finset.le_sup (f := fun j : Fin w => j.val + 1)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)

private lemma exists_insertWidth {q : Fin w → ℝ} (hq : IsInsertDistribution q) :
    ∃ j : Fin w, 0 < q j ∧ j.val + 1 = insertWidth q := by
  classical
  have hne : (Finset.univ.filter fun j : Fin w => 0 < q j).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : ∑ j, q j = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have : j ∉ Finset.univ.filter fun j : Fin w => 0 < q j := by
        rw [h]
        exact Finset.notMem_empty j
      rw [Finset.mem_filter] at this
      push Not at this
      exact le_antisymm (this (Finset.mem_univ j)) (hq.1 j)
    rw [hq.2] at this
    exact one_ne_zero this
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup _ hne (fun j : Fin w => j.val + 1)
  refine ⟨j, (Finset.mem_filter.1 hj).2, ?_⟩
  unfold insertWidth
  convert hjeq.symm

private lemma one_le_insertWidth {q : Fin w → ℝ} (hq : IsInsertDistribution q) : 1 ≤ insertWidth q
    := by
  obtain ⟨j, -, hj⟩ := exists_insertWidth hq
  omega

private lemma insertWidth_le {q : Fin w → ℝ} (hq : IsInsertDistribution q) : insertWidth q ≤ w := by
  obtain ⟨j, -, hj⟩ := exists_insertWidth hq
  omega

/-- Pairs `(start, stream)`. -/
private abbrev Pair (q : Fin w → ℝ) (n : ℕ) : Type := Fin (n - insertWidth q) × Fin w

/-- Flattening of an observation. -/
private def flatEquiv (q : Fin w → ℝ) (n : ℕ) : InsertObservation q n ≃ᵐ (Pair q n × Bool → ℕ) where
  toFun ω k := ω k.1.1 k.1.2 k.2
  invFun z i j b := z ((i, j), b)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

/-- Mean number of reads of a pair per unit stream weight. -/
private noncomputable def kappa (q : Fin w → ℝ) (c : ℝ) (n : ℕ) : ℝ :=
  c * (n : ℝ) * Real.log n / ((n - insertWidth q : ℕ) : ℝ)

/-- Base rate of a pair. -/
private noncomputable def pairRate (q : Fin w → ℝ) (c : ℝ) (n : ℕ) (y : Pair q n) : ℝ≥0 :=
  Real.toNNReal (kappa q c n * q y.2)

/-- Parity of each pair. -/
private def pairParity (q : Fin w → ℝ) {n : ℕ} (S : Fin n → Bool) (y : Pair q n) : Bool :=
  mateParity q S y.1 y.2

private theorem insertObsLaw_eq_map (q : Fin w → ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : ℝ)
    (n : ℕ) (S : Fin n → Bool) :
    insertObsLaw q p c n S =
      (twoLaw (pairRate q c n) (theta p) (pairParity q S)).map (flatEquiv q n).symm := by
  have ht0 := theta_nonneg' hp0 hp1
  have ht1 := theta_le_half' p
  rw [← MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq]
  have h := map_flatten (fun (i : Fin (n - insertWidth q)) (j : Fin w) (b : Bool) =>
    poissonMeasure (Real.toNNReal (c * (n : ℝ) * Real.log n / ((n - insertWidth q : ℕ) : ℝ) * q j *
      (if b = mateParity q S i j then 1 - theta p else theta p))))
  have hlaw : insertObsLaw q p c n S = Measure.pi fun i => Measure.pi fun j => Measure.pi fun b =>
      poissonMeasure (Real.toNNReal (c * (n : ℝ) * Real.log n / ((n - insertWidth q : ℕ) : ℝ) *
        q j * (if b = mateParity q S i j then 1 - theta p else theta p))) := by
    unfold insertObsLaw
    rfl
  rw [hlaw]
  convert h using 2
  case e'_2 => rfl
  case e'_3 =>
    unfold twoLaw
    refine congrArg Measure.pi (funext fun k => congrArg poissonMeasure ?_)
    simp only [twoRate, pairRate, pairParity, kappa]
    rw [mul_comm (c * (n : ℝ) * Real.log n / ((n - insertWidth q : ℕ) : ℝ) * q k.1.2),
      Real.toNNReal_mul (ite_nonneg (by linarith) ht0), mul_comm]
    congr

end Model

/-! ## Parities of mate pairs as polynomial coefficients -/

section Glue

/-- The `0`/`1` value of a Boolean in the binary field. -/
private def bval (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma bval_xor (a b : Bool) : bval (xor a b) = bval a + bval b := by
  cases a <;> cases b <;> decide

private lemma bval_ne_zero_iff (b : Bool) : bval b ≠ 0 ↔ b = true := by
  cases b <;> decide

private lemma ne_iff_bval_add_ne_zero (a b : Bool) : a ≠ b ↔ bval a + bval b ≠ 0 := by
  cases a <;> cases b <;> decide

/-- The binary polynomial with support `V`. -/
private noncomputable def polyOf (V : Finset ℕ) : Polynomial (ZMod 2) := ∑ k ∈ V, X ^ k

private lemma coeff_polyOf (V : Finset ℕ) (k : ℕ) : (polyOf V).coeff k = if k ∈ V then 1 else 0
    := by
  unfold polyOf
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_ite_eq]

private lemma support_polyOf (V : Finset ℕ) : (polyOf V).support = V := by
  ext k
  rw [mem_support_iff, coeff_polyOf]
  split_ifs with h <;> simp [h]

private lemma polyOf_symmDiff (A B : Finset ℕ) : polyOf (symmDiff A B) = polyOf A + polyOf B := by
  ext k
  rw [coeff_add, coeff_polyOf, coeff_polyOf, coeff_polyOf]
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;>
    simp [Finset.mem_symmDiff, hA, hB, CharTwo.add_self_eq_zero]

private lemma coeff_polyOf_mul (V : Finset ℕ) (s t : ℕ) :
    (polyOf V * insertGenerator s).coeff t =
      ((V.filter fun ℓ => ℓ ≤ t ∧ t < ℓ + s).card : ZMod 2) := by
  rw [coeff_mul_insertGenerator]
  have h1 : ∀ l ∈ Finset.range s, (if l ≤ t then (polyOf V).coeff (t - l) else 0) =
      if l ≤ t ∧ t - l ∈ V then (1 : ZMod 2) else 0 := by
    intro l _
    rw [coeff_polyOf]
    by_cases hl : l ≤ t <;> simp [hl]
  rw [Finset.sum_congr rfl h1, Finset.sum_boole]
  congr 1
  refine Finset.card_nbij' (fun l => t - l) (fun ℓ => t - ℓ) ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hl ⊢
    exact ⟨hl.2.2, by omega, by omega⟩
  · intro ℓ hℓ
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hℓ ⊢
    refine ⟨by omega, by omega, ?_⟩
    rw [show t - (t - ℓ) = ℓ by omega]
    exact hℓ.1
  · intro l hl
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hl
    dsimp only
    omega
  · intro ℓ hℓ
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hℓ
    dsimp only
    omega

variable {n : ℕ}

/-- Positions of the `true` parities. -/
private def setL (L : Fin (n - 1) → Bool) : Finset ℕ :=
  (Finset.range (n - 1)).filter fun ℓ => if h : ℓ < n - 1 then L ⟨ℓ, h⟩ = true else False

private lemma bval_prefixParity (L : Fin (n - 1) → Bool) (m : ℕ) :
    bval (prefixParity L m) = (((setL L).filter fun ℓ => ℓ < m).card : ZMod 2) := by
  induction m with
  | zero => simp [prefixParity, bval]
  | succ m ih =>
    rw [prefixParity, bval_xor, ih]
    by_cases hm : m ∈ setL L
    · have hset : (setL L).filter (fun ℓ => ℓ < m + 1) =
          insert m ((setL L).filter fun ℓ => ℓ < m) := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
          · exact Or.inr ⟨h1, h⟩
          · exact Or.inl h
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨hm, by omega⟩
          · exact ⟨h1, by omega⟩
      rw [hset, Finset.card_insert_of_notMem (by simp), Nat.cast_succ]
      have : (if h : m < n - 1 then L ⟨m, h⟩ else false) = true := by
        unfold setL at hm
        rw [Finset.mem_filter, Finset.mem_range] at hm
        obtain ⟨hr, h⟩ := hm
        rw [dite_eq_left hr] at h ⊢
        exact h
      rw [this]
      rfl
    · have hset : (setL L).filter (fun ℓ => ℓ < m + 1) = (setL L).filter fun ℓ => ℓ < m := by
        ext ℓ
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | rfl
          · exact h
          · exact absurd h1 hm
        · rintro ⟨h1, h2⟩
          exact ⟨h1, by omega⟩
      rw [hset]
      have : (if h : m < n - 1 then L ⟨m, h⟩ else false) = false := by
        unfold setL at hm
        rw [Finset.mem_filter] at hm
        push Not at hm
        split_ifs with hlt
        · have := hm (Finset.mem_range.2 hlt)
          rw [dite_eq_left hlt] at this
          simpa using this
        · rfl
      rw [this]
      simp [bval]

private lemma bval_xor_ofParities (L : Fin (n - 1) → Bool) (i i' : Fin n) (h : i.val ≤ i'.val) :
    bval (xor (ofParities L i) (ofParities L i')) =
      (((setL L).filter fun ℓ => i.val ≤ ℓ ∧ ℓ < i'.val).card : ZMod 2) := by
  rw [bval_xor, ofParities, ofParities, bval_prefixParity, bval_prefixParity]
  have hsplit : (setL L).filter (fun ℓ => ℓ < i'.val) =
      (setL L).filter (fun ℓ => ℓ < i.val) ∪ (setL L).filter fun ℓ => i.val ≤ ℓ ∧ ℓ < i'.val := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hl : ℓ < i.val
      · exact Or.inl ⟨h1, hl⟩
      · exact Or.inr ⟨h1, by omega, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨h1, h3⟩
  rw [hsplit, Finset.card_union_of_disjoint, Nat.cast_add, ← add_assoc, CharTwo.add_self_eq_zero,
    zero_add]
  rw [Finset.disjoint_filter]
  intro ℓ _ h1 h2
  omega

private lemma xor_eq_xor_ofParities (S : Fin n → Bool) (i i' : Fin n) :
    xor (S i) (S i') = xor (ofParities (parity S) i) (ofParities (parity S) i') := by
  rcases parity_eq_parity_iff.1 (parity_ofParities (parity S)) with h | h
  · rw [h]
  · rw [h]
    dsimp only
    cases S i <;> cases S i' <;> rfl

end Glue

/-! ## Many independent binary hypotheses -/

section Blocks

variable {J : Type*} [Fintype J] {K : ℕ}

/-- Parities under the block hypothesis `σ`: a pair in block `k` is flipped by `σ k` if it is
affected (`A`); pairs outside the blocks keep parity `false`. -/
private def blockPar (f : J → Option (Fin K)) (A : J → Bool) (σ : Fin K → Bool) (y : J) : Bool :=
  match f y with
  | some k => σ k && A y
  | none => false

/-- Regrouping of a count vector by blocks. -/
private def regroupMap (f : J → Option (Fin K)) (z : J × Bool → ℕ) (o : Option (Fin K))
    (x : {y // f y = o} × Bool) : ℕ := z (x.1.1, x.2)

omit [Fintype J] in
private lemma regroupMap_injective (f : J → Option (Fin K)) : Function.Injective (regroupMap f) :=
  fun _ _ h => funext fun k => congrFun (congrFun h (f k.1)) (⟨k.1, rfl⟩, k.2)

/-- Parities of a block in local coordinates. -/
private def fibPar (f : J → Option (Fin K)) (A : J → Bool) (o : Option (Fin K)) (b : Bool)
    (y : {y // f y = o}) : Bool := b && A y.1

/-- Affected pairs of a block. -/
private def fibSet (f : J → Option (Fin K)) (A : J → Bool) (o : Option (Fin K)) :
    Finset {y // f y = o} := Finset.univ.filter fun y => A y.1 = true

/-- Majority call of a block. -/
private def fibMaj (f : J → Option (Fin K)) (A : J → Bool) (o : Option (Fin K))
    (x : {y // f y = o} × Bool → ℕ) : Bool :=
  decide (rightCount (fibSet f A o) (fibPar f A o false) x <
    wrongCount (fibSet f A o) (fibPar f A o false) x)

omit [Fintype J] in
private lemma blockPar_some (f : J → Option (Fin K)) (A : J → Bool) (σ : Fin K → Bool) (k : Fin K) :
    (fun y : {y // f y = some k} => blockPar f A σ y.1) = fibPar f A (some k) (σ k) := by
  funext y
  simp [blockPar, fibPar, y.2]

omit [Fintype J] in
private lemma blockPar_none (f : J → Option (Fin K)) (A : J → Bool) (σ σ' : Fin K → Bool) :
    (fun y : {y // f y = none} => blockPar f A σ y.1) =
      fun y : {y // f y = none} => blockPar f A σ' y.1 := by
  funext y
  simp [blockPar, y.2]

private lemma fibSet_iff (f : J → Option (Fin K)) (A : J → Bool) (o : Option (Fin K)) {b b' : Bool}
    (hb : b ≠ b') (y : {y // f y = o}) :
    y ∈ fibSet f A o ↔ fibPar f A o b y ≠ fibPar f A o b' y := by
  simp only [fibSet, Finset.mem_filter, Finset.mem_univ, true_and, fibPar]
  cases b <;> cases b' <;> cases A y.1 <;> simp_all

private lemma rightCount_fibPar (f : J → Option (Fin K)) (A : J → Bool) (o : Option (Fin K))
    (b : Bool) (x : {y // f y = o} × Bool → ℕ) :
    rightCount (fibSet f A o) (fibPar f A o b) x = ∑ y ∈ fibSet f A o, x (y, b) := by
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [fibSet, Finset.mem_filter] at hy
  simp [fibPar, hy.2]

private lemma wrongCount_fibPar (f : J → Option (Fin K)) (A : J → Bool) (o : Option (Fin K))
    (b : Bool) (x : {y // f y = o} × Bool → ℕ) :
    wrongCount (fibSet f A o) (fibPar f A o b) x = ∑ y ∈ fibSet f A o, x (y, !b) := by
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [fibSet, Finset.mem_filter] at hy
  simp [fibPar, hy.2]

private theorem map_regroupMap (f : J → Option (Fin K)) (lam : J → ℝ≥0) (θ : ℝ) (par : J → Bool) :
    (twoLaw lam θ par).map (regroupMap f) =
      Measure.pi fun o => twoLaw (fun y : {y // f y = o} => lam y.1) θ (fun y => par y.1) := by
  simp only [twoLaw]
  exact map_regroup f _

private lemma twoLaw_singleton_eq (f : J → Option (Fin K)) (lam : J → ℝ≥0) (θ : ℝ) (par : J → Bool)
    (z : J × Bool → ℕ) :
    twoLaw lam θ par {z} = ∏ o, twoLaw (fun y : {y // f y = o} => lam y.1) θ (fun y => par y.1)
      {regroupMap f z o} := by
  have hpre : regroupMap f ⁻¹' {regroupMap f z} = {z} := by
    ext z'
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => regroupMap_injective f h, fun h => h ▸ rfl⟩
  rw [← hpre, ← Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    map_regroupMap, Measure.pi_singleton]

end Blocks

section BlocksConverse

variable {J : Type*} [Fintype J] {K : ℕ}

/-- The majority calls of all blocks. -/
private def majCall (f : J → Option (Fin K)) (A : J → Bool) (z : J × Bool → ℕ) (k : Fin K) : Bool :=
  fibMaj f A (some k) (regroupMap f z (some k))

private lemma twoLaw_blockPar_le_majCall (f : J → Option (Fin K)) (A : J → Bool) (lam : J → ℝ≥0)
    {θ : ℝ} (h0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (σ : Fin K → Bool) (z : J × Bool → ℕ) :
    twoLaw lam θ (blockPar f A σ) {z} ≤ twoLaw lam θ (blockPar f A (majCall f A z)) {z} := by
  rw [twoLaw_singleton_eq f, twoLaw_singleton_eq f]
  refine Finset.prod_le_prod fun o _ => ?_
  cases o with
  | none => rw [blockPar_none f A σ (majCall f A z)]
  | some k =>
    rw [blockPar_some, blockPar_some]
    set x := regroupMap f z (some k) with hx
    by_cases hσ : σ k = majCall f A z k
    · rw [hσ]
    have hm : majCall f A z k ≠ σ k := Ne.symm hσ
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
    refine twoLaw_real_le_of_wrong_le _ h0 hθ (fibSet f A (some k)) _ _
      (fibSet_iff f A (some k) hm) x ?_
    rw [rightCount_fibPar, wrongCount_fibPar]
    have hmaj : majCall f A z k = fibMaj f A (some k) x := rfl
    rw [hmaj]
    unfold fibMaj
    rw [rightCount_fibPar, wrongCount_fibPar]
    by_cases hlt : ∑ y ∈ fibSet f A (some k), x (y, false) <
        ∑ y ∈ fibSet f A (some k), x (y, !false)
    · rw [decide_eq_true hlt]
      exact hlt.le
    · rw [decide_eq_false hlt]
      push Not at hlt
      exact hlt

private lemma sum_twoLaw_le_majCall (f : J → Option (Fin K)) (A : J → Bool) (lam : J → ℝ≥0)
    {θ : ℝ} (h0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (g : (J × Bool → ℕ) → Fin K → Bool) :
    ∑ σ, twoLaw lam θ (blockPar f A σ) {z | g z = σ} ≤
      ∑ σ, twoLaw lam θ (blockPar f A σ) {z | majCall f A z = σ} := by
  have hcount : ∀ (F : (J × Bool → ℕ) → Fin K → Bool) (σ : Fin K → Bool),
      twoLaw lam θ (blockPar f A σ) {z | F z = σ} =
        ∑' z, (if F z = σ then twoLaw lam θ (blockPar f A σ) {z} else 0) := by
    intro F σ
    rw [← lintegral_indicator_one (Set.to_countable _).measurableSet, lintegral_countable']
    congr 1
    funext z
    by_cases h : F z = σ <;> simp [h]
  simp_rw [hcount]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
    ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_le_tsum fun z => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact twoLaw_blockPar_le_majCall f A lam h0 hθ (g z) z

private lemma twoLaw_majCall_eq (f : J → Option (Fin K)) (A : J → Bool) (lam : J → ℝ≥0) (θ : ℝ)
    (σ : Fin K → Bool) :
    twoLaw lam θ (blockPar f A σ) {z | majCall f A z = σ} =
      ∏ k, twoLaw (fun y : {y // f y = some k} => lam y.1) θ (fibPar f A (some k) (σ k))
        {x | fibMaj f A (some k) x = σ k} := by
  set s : (o : Option (Fin K)) → Set ({y // f y = o} × Bool → ℕ) := fun o =>
    match o with
    | none => Set.univ
    | some k => {x | fibMaj f A (some k) x = σ k} with hs
  have hpre : {z | majCall f A z = σ} = regroupMap f ⁻¹' Set.pi Set.univ s := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h o
      cases o with
      | none => trivial
      | some k =>
        change fibMaj f A (some k) (regroupMap f z (some k)) = σ k
        exact congrFun h k
    · intro h
      funext k
      exact h (some k)
  rw [hpre, ← Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet,
    map_regroupMap, Measure.pi_pi, Fintype.prod_option]
  simp only [hs, measure_univ, one_mul]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [blockPar_some]

/-- The lower bound on the probability of a tie. -/
private noncomputable def tieBound (θ Λ : ℝ) : ℝ :=
  exp (-(Λ * (1 - 2 * √(θ * (1 - θ))))) / (exp 4 * (Λ * √(θ * (1 - θ)) + 1))

private lemma sum_fibMaj_le (f : J → Option (Fin K)) (A : J → Bool) (lam : J → ℝ≥0) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (k : Fin K) :
    ∑ b : Bool, (twoLaw (fun y : {y // f y = some k} => lam y.1) θ (fibPar f A (some k) b)).real
        {x | fibMaj f A (some k) x = b} ≤
      2 - tieBound θ (∑ y ∈ fibSet f A (some k), (lam y.1 : ℝ)) := by
  set D := fibSet f A (some k) with hD
  have htie := le_twoLaw_tie (fun y : {y // f y = some k} => lam y.1) h0 h1 D
    (fibPar f A (some k) true)
  have htie' : tieBound θ (∑ y ∈ D, (lam y.1 : ℝ)) ≤
      (twoLaw (fun y : {y // f y = some k} => lam y.1) θ (fibPar f A (some k) true)).real
        {x | rightCount D (fibPar f A (some k) true) x =
          wrongCount D (fibPar f A (some k) true) x} :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 htie
  have hsub : {x | fibMaj f A (some k) x = true} ⊆
      {x | rightCount D (fibPar f A (some k) true) x =
        wrongCount D (fibPar f A (some k) true) x}ᶜ := by
    intro x hx hx'
    simp only [Set.mem_ofPred_eq] at hx hx'
    unfold fibMaj at hx
    rw [rightCount_fibPar, wrongCount_fibPar] at hx hx'
    simp only [decide_eq_true_eq, Bool.not_false, Bool.not_true] at hx hx'
    omega
  rw [Fintype.sum_bool]
  have h2 : (twoLaw (fun y : {y // f y = some k} => lam y.1) θ (fibPar f A (some k) false)).real
      {x | fibMaj f A (some k) x = false} ≤ 1 := measureReal_le_one
  have h3 := measureReal_mono (μ := twoLaw (fun y : {y // f y = some k} => lam y.1) θ
    (fibPar f A (some k) true)) hsub
  rw [measureReal_compl (Set.to_countable _).measurableSet, probReal_univ] at h3
  linarith

private lemma tieBound_le_one {θ Λ : ℝ} (hΛ : 0 ≤ Λ) :
    tieBound θ Λ ≤ 1 := by
  unfold tieBound
  have hr0 : 0 ≤ √(θ * (1 - θ)) := Real.sqrt_nonneg _
  have hrh : √(θ * (1 - θ)) ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [sq_nonneg (θ - 1 / 2)]
  rw [div_le_one (by positivity)]
  calc exp (-(Λ * (1 - 2 * √(θ * (1 - θ))))) ≤ 1 := by
        rw [exp_le_one_iff]
        have : 0 ≤ Λ * (1 - 2 * √(θ * (1 - θ))) := mul_nonneg hΛ (by linarith)
        linarith
    _ ≤ exp 4 * 1 := by rw [mul_one]; exact one_le_exp (by norm_num)
    _ ≤ exp 4 * (Λ * √(θ * (1 - θ)) + 1) := by gcongr; nlinarith

/-- **Many independent binary hypotheses.** For any decision rule `g`, some block hypothesis `σ`
is recovered with probability at most `(1 - t/2)^K` if every block ties with probability at
least `t`. -/
private theorem exists_blockPar_le (f : J → Option (Fin K)) (A : J → Bool) (lam : J → ℝ≥0) {θ : ℝ}
    (h0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (g : (J × Bool → ℕ) → Fin K → Bool) {t : ℝ}
    (ht : ∀ k, t ≤ tieBound θ (∑ y ∈ fibSet f A (some k), (lam y.1 : ℝ))) :
    ∃ σ, (twoLaw lam θ (blockPar f A σ)).real {z | g z = σ} ≤ (1 - t / 2) ^ K := by
  have h1 : θ ≤ 1 := by linarith
  set μ : (Fin K → Bool) → Measure (J × Bool → ℕ) := fun σ => twoLaw lam θ (blockPar f A σ)
    with hμ
  have hsum : ∑ σ, (μ σ).real {z | g z = σ} ≤ (2 - t) ^ K := by
    have hle := sum_twoLaw_le_majCall f A lam h0 hθ g
    have hprod : ∑ σ : Fin K → Bool, (μ σ).real {z | majCall f A z = σ} =
        ∏ k, ∑ b : Bool, (twoLaw (fun y : {y // f y = some k} => lam y.1) θ
          (fibPar f A (some k) b)).real {x | fibMaj f A (some k) x = b} := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [measureReal_def, hμ]
      dsimp only
      rw [twoLaw_majCall_eq, ENNReal.toReal_prod]
      rfl
    calc ∑ σ, (μ σ).real {z | g z = σ}
        = (∑ σ, μ σ {z | g z = σ}).toReal :=
          (ENNReal.toReal_sum fun σ _ => measure_ne_top _ _).symm
      _ ≤ (∑ σ, μ σ {z | majCall f A z = σ}).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun σ _ => measure_ne_top _ _) hle
      _ = ∑ σ, (μ σ).real {z | majCall f A z = σ} :=
          ENNReal.toReal_sum fun σ _ => measure_ne_top _ _
      _ = _ := hprod
      _ ≤ ∏ _k : Fin K, (2 - t) := by
          refine Finset.prod_le_prod₀ (fun k _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg)
            fun k _ => ?_
          exact (sum_fibMaj_le f A lam h0 h1 k).trans (by linarith [ht k])
      _ = (2 - t) ^ K := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  by_contra hcon
  push Not at hcon
  have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun σ _ => hcon σ
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow] at hlt
  have : (2 : ℝ) * (1 - t / 2) = 2 - t := by ring
  rw [this] at hlt
  linarith

end BlocksConverse

/-! ## The converse: many disjoint minimum-weight flips -/

section ConverseModel

variable {w : ℕ} (q : Fin w → ℝ) (n : ℕ)

/-- Spacing of the blocks. -/
private noncomputable def blkP : ℕ := insertWidth q + 2

/-- Number of blocks. -/
private noncomputable def blkK : ℕ := (n - insertWidth q) / blkP q

/-- First flipped parity of block `k`. -/
private noncomputable def blkM (k : ℕ) : ℕ := insertWidth q + k * blkP q

/-- Number of flipped parities per block: one cut, or two around a single SNP. -/
private noncomputable def blkU : ℕ := if expectedInsert q ≤ 2 then 1 else 2

/-- Parities of the block hypothesis `σ`. -/
private noncomputable def blkL (σ : Fin (blkK q n) → Bool) : Fin (n - 1) → Bool := fun ℓ =>
  decide (∃ k : Fin (blkK q n), σ k = true ∧ blkM q k ≤ ℓ.val ∧ ℓ.val < blkM q k + blkU q)

/-- Haplotype of the block hypothesis `σ`. -/
private noncomputable def blkS (σ : Fin (blkK q n) → Bool) : Fin n → Bool := ofParities (blkL q n σ)

/-- The block of a pair: the block of its start. -/
private noncomputable def blkF (y : Pair q n) : Option (Fin (blkK q n)) :=
  if h : y.1.val / blkP q < blkK q n then some ⟨_, h⟩ else none

/-- Whether a pair is flipped by its block. -/
private noncomputable def blkA (y : Pair q n) : Bool :=
  decide (0 < q y.2 ∧ Odd ((Finset.Ico (blkM q (y.1.val / blkP q))
    (blkM q (y.1.val / blkP q) + blkU q)).filter
      fun ℓ => y.1.val ≤ ℓ ∧ ℓ < y.1.val + y.2.val + 1).card)

variable {q n}

private lemma blkU_le : blkU q ≤ 2 := by
  unfold blkU
  split_ifs <;> omega

private lemma one_le_blkU : 1 ≤ blkU q := by
  unfold blkU
  split_ifs <;> omega

private lemma bval_decide_odd (c : ℕ) : bval (decide (Odd c)) = (c : ZMod 2) := by
  rcases Nat.even_or_odd c with h | h
  · rw [decide_eq_false (Nat.not_odd_iff_even.2 h)]
    obtain ⟨r, rfl⟩ := h
    simp [bval, ← two_mul, CharTwo.two_eq_zero]
  · rw [decide_eq_true h]
    obtain ⟨r, rfl⟩ := h
    simp [bval, two_mul, CharTwo.add_self_eq_zero]

private lemma bval_injective : Function.Injective bval := by
  intro a b h
  cases a <;> cases b <;> simp_all [bval]

/-- The flipped parities of `σ` met by the window of a pair are those of the pair's block. -/
private lemma setL_blkL_filter (hW : 1 ≤ insertWidth q) (σ : Fin (blkK q n) → Bool) (i j : ℕ)
    (hj : j + 1 ≤ insertWidth q) :
    (setL (blkL q n σ)).filter (fun ℓ => i ≤ ℓ ∧ ℓ < i + j + 1) =
      if h : i / blkP q < blkK q n then
        (if σ ⟨i / blkP q, h⟩ then (Finset.Ico (blkM q (i / blkP q))
          (blkM q (i / blkP q) + blkU q)).filter (fun ℓ => i ≤ ℓ ∧ ℓ < i + j + 1) else ∅)
      else ∅ := by
  have hP : blkP q = insertWidth q + 2 := rfl
  have hu1 := blkU_le (q := q)
  set k0 := i / blkP q with hk0
  have hlo : k0 * blkP q ≤ i := Nat.div_mul_le_self i _
  have hhi : i < k0 * blkP q + blkP q := by
    have := Nat.lt_div_mul_add (a := i) (b := blkP q) (by rw [hP]; omega)
    rw [← hk0] at this
    linarith
  -- membership in a block interval forces the block `k0`
  have hblock : ∀ k : ℕ, ∀ ℓ, blkM q k ≤ ℓ → ℓ < blkM q k + blkU q → i ≤ ℓ → ℓ < i + j + 1 →
      k = k0 := by
    intro k ℓ h1 h2 h3 h4
    unfold blkM at h1 h2
    rcases lt_trichotomy k k0 with hk | hk | hk
    · have := Nat.mul_le_mul_right (blkP q) (show k + 1 ≤ k0 by omega)
      rw [add_mul, one_mul] at this
      omega
    · exact hk
    · have := Nat.mul_le_mul_right (blkP q) (show k0 + 1 ≤ k by omega)
      rw [add_mul, one_mul] at this
      omega
  ext ℓ
  simp only [Finset.mem_filter, setL, Finset.mem_range]
  constructor
  · rintro ⟨⟨hℓ, hL⟩, hwin⟩
    rw [dite_eq_left hℓ] at hL
    simp only [blkL, decide_eq_true_eq] at hL
    obtain ⟨k, hk, h1, h2⟩ := hL
    have hkk := hblock k ℓ h1 h2 hwin.1 hwin.2
    have hlt : k0 < blkK q n := hkk ▸ k.2
    rw [dite_eq_left hlt]
    have hk' : (⟨k0, hlt⟩ : Fin (blkK q n)) = k := Fin.ext hkk.symm
    rw [hk', ite_eq_left hk]
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hkk ▸ h1, hkk ▸ h2⟩, hwin⟩
  · intro h
    split_ifs at h with hlt hσ
    · simp only [Finset.mem_filter, Finset.mem_Ico] at h
      obtain ⟨⟨h1, h2⟩, hwin⟩ := h
      have hℓ : ℓ < n - 1 := by
        have hk1 : (k0 + 1) * blkP q ≤ n - insertWidth q :=
          (Nat.mul_le_mul_right _ (show k0 + 1 ≤ blkK q n by omega)).trans
            (Nat.div_mul_le_self _ _)
        rw [add_mul, one_mul] at hk1
        unfold blkM at h2
        omega
      refine ⟨⟨hℓ, ?_⟩, hwin⟩
      rw [dite_eq_left hℓ]
      simp only [blkL, decide_eq_true_eq]
      exact ⟨⟨k0, hlt⟩, hσ, h1, h2⟩
    · simp at h
    · simp at h

private lemma pairParity_blkS (hW : 1 ≤ insertWidth q) (σ : Fin (blkK q n) → Bool) (y : Pair q n)
    (hy : 0 < q y.2) : pairParity q (blkS q n σ) y = blockPar (blkF q n) (blkA q n) σ y := by
  have hj := le_insertWidth hy
  have hi := y.1.isLt
  have h : y.1.val + y.2.val + 1 < n := by omega
  apply bval_injective
  unfold pairParity mateParity
  rw [dite_eq_left h, blkS, bval_xor_ofParities _ _ _ (by dsimp only; omega),
    setL_blkL_filter hW σ y.1.val y.2.val hj]
  unfold blockPar blkF
  split_ifs with hk hσ
  · simp only [blkA, hσ, Bool.true_and, hy, true_and]
    rw [bval_decide_odd]
  · simp [hσ, bval]
  · simp [bval]

private lemma twoLaw_congr_par {J : Type*} [Fintype J] (lam : J → ℝ≥0) (θ : ℝ) {par par' : J → Bool}
    (h : ∀ y, lam y ≠ 0 → par y = par' y) : twoLaw lam θ par = twoLaw lam θ par' := by
  unfold twoLaw
  refine congrArg Measure.pi (funext fun k => congrArg poissonMeasure ?_)
  unfold twoRate
  by_cases hk : lam k.1 = 0
  · rw [hk, zero_mul, zero_mul]
  · rw [h k.1 hk]

private lemma pos_of_pairRate_ne_zero (hq : IsInsertDistribution q) {c : ℝ} {y : Pair q n}
    (hy : pairRate q c n y ≠ 0) : 0 < q y.2 := by
  rcases (hq.1 y.2).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hy
    rw [pairRate, ← h, mul_zero, Real.toNNReal_zero]

private theorem twoLaw_blkS (hq : IsInsertDistribution q) (θ c : ℝ) (σ : Fin (blkK q n) → Bool) :
    twoLaw (pairRate q c n) θ (pairParity q (blkS q n σ)) =
      twoLaw (pairRate q c n) θ (blockPar (blkF q n) (blkA q n) σ) :=
  twoLaw_congr_par _ _ fun y hy =>
    pairParity_blkS (one_le_insertWidth hq) σ y (pos_of_pairRate_ne_zero hq hy)

private lemma blkM_lt (hW : 1 ≤ insertWidth q) (k : Fin (blkK q n)) : blkM q k + 1 < n - 1 := by
  have hk1 : (k.val + 1) * blkP q ≤ n - insertWidth q :=
    (Nat.mul_le_mul_right _ (show k.val + 1 ≤ blkK q n by omega)).trans (Nat.div_mul_le_self _ _)
  rw [add_mul, one_mul] at hk1
  have hP : blkP q = insertWidth q + 2 := rfl
  unfold blkM
  omega

private theorem parity_blkS_injective (hW : 1 ≤ insertWidth q) :
    Function.Injective fun σ : Fin (blkK q n) → Bool => parity (blkS q n σ) := by
  intro σ σ' h
  simp only [blkS, parity_ofParities] at h
  funext k
  have hk := congrFun h ⟨blkM q k, by have := blkM_lt hW k; omega⟩
  have key : ∀ τ : Fin (blkK q n) → Bool,
      blkL q n τ ⟨blkM q k, by have := blkM_lt hW k; omega⟩ = τ k := by
    intro τ
    have hP : blkP q = insertWidth q + 2 := rfl
    have hu := blkU_le (q := q)
    have hu1 := one_le_blkU (q := q)
    unfold blkL
    dsimp only
    by_cases hτ : τ k = true
    · rw [hτ, decide_eq_true]
      exact ⟨k, hτ, le_rfl, by omega⟩
    · rw [Bool.not_eq_true] at hτ
      rw [hτ, decide_eq_false]
      rintro ⟨k', hk', h1, h2⟩
      have hkk : k' = k := by
        unfold blkM at h1 h2
        rcases lt_trichotomy k'.val k.val with hl | hl | hl
        · have := Nat.mul_le_mul_right (blkP q) (show k'.val + 1 ≤ k.val by omega)
          rw [add_mul, one_mul] at this
          omega
        · exact Fin.ext hl
        · have := Nat.mul_le_mul_right (blkP q) (show k.val + 1 ≤ k'.val by omega)
          rw [add_mul, one_mul] at this
          omega
      rw [hkk, hτ] at hk'
      exact Bool.false_ne_true hk'
  rw [← key σ, ← key σ', hk]

private lemma filter_Ico_window (m u i j : ℕ) :
    (Finset.Ico m (m + u)).filter (fun ℓ => i ≤ ℓ ∧ ℓ < i + j + 1) =
      Finset.Ico (max m i) (min (m + u) (i + j + 1)) := by
  ext ℓ
  simp only [Finset.mem_filter, Finset.mem_Ico]
  omega

private lemma val_mem_of_blkA (k : Fin (blkK q n)) (j : Fin w)
    (i : Fin (n - insertWidth q)) (hf : blkF q n (i, j) = some k) (ha : blkA q n (i, j) = true) :
    i.val ∈ (if blkU q = 1 then Finset.Icc (blkM q k - j.val) (blkM q k)
      else ({blkM q k - j.val, blkM q k + 1} : Finset ℕ)) := by
  have hdiv : i.val / blkP q = k.val := by
    unfold blkF at hf
    split_ifs at hf with h
    · simp only [Option.some.injEq] at hf
      exact congrArg Fin.val hf
  simp only [blkA, hdiv, decide_eq_true_eq] at ha
  obtain ⟨_, hodd⟩ := ha
  rw [filter_Ico_window, Nat.card_Ico] at hodd
  have hu := blkU_le (q := q)
  have hu1 := one_le_blkU (q := q)
  have h1 : min (blkM q k + blkU q) (i.val + j.val + 1) - max (blkM q k) i.val = 1 := by
    obtain ⟨r, hr⟩ := hodd
    omega
  split_ifs with hu'
  · rw [Finset.mem_Icc]
    omega
  · rw [Finset.mem_insert, Finset.mem_singleton]
    omega

private lemma card_blkA_le (k : Fin (blkK q n)) (j : Fin w) :
    (Finset.univ.filter fun i : Fin (n - insertWidth q) =>
      blkF q n (i, j) = some k ∧ blkA q n (i, j) = true).card ≤
      if blkU q = 1 then j.val + 1 else 2 := by
  set T : Finset ℕ := if blkU q = 1 then Finset.Icc (blkM q k - j.val) (blkM q k)
    else ({blkM q k - j.val, blkM q k + 1} : Finset ℕ) with hT
  have hsub : (Finset.univ.filter fun i : Fin (n - insertWidth q) =>
      blkF q n (i, j) = some k ∧ blkA q n (i, j) = true).map Fin.valEmbedding ⊆ T := by
    intro x hx
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply] at hx
    obtain ⟨i, ⟨hf, ha⟩, rfl⟩ := hx
    exact val_mem_of_blkA k j i hf ha
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map] at hcard
  refine hcard.trans ?_
  rw [hT]
  split_ifs with hu
  · rw [Nat.card_Icc]
    omega
  · exact Finset.card_le_two

private lemma pairRate_le (hq : IsInsertDistribution q) (c : ℝ) (y : Pair q n) :
    (pairRate q c n y : ℝ) ≤ max (kappa q c n) 0 * q y.2 := by
  rw [pairRate, Real.coe_toNNReal']
  refine max_le ?_ (mul_nonneg (le_max_right _ _) (hq.1 _))
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hq.1 _)

private theorem sum_fibSet_pairRate_le (hq : IsInsertDistribution q) (c : ℝ) (k : Fin (blkK q n)) :
    ∑ y ∈ fibSet (blkF q n) (blkA q n) (some k), (pairRate q c n y.1 : ℝ) ≤
      max (kappa q c n) 0 * min (expectedInsert q) 2 := by
  have h1 : ∑ y ∈ fibSet (blkF q n) (blkA q n) (some k), (pairRate q c n y.1 : ℝ) =
      ∑ y with blkF q n y = some k ∧ blkA q n y = true, (pairRate q c n y : ℝ) :=
    sum_subtype_filter (fun y => blkF q n y = some k) (fun y => blkA q n y = true)
      (fun y => (pairRate q c n y : ℝ))
  have h2 : ∑ y : Pair q n with blkF q n y = some k ∧ blkA q n y = true, q y.2 =
      ∑ j : Fin w, q j * ((Finset.univ.filter fun i : Fin (n - insertWidth q) =>
        blkF q n (i, j) = some k ∧ blkA q n (i, j) = true).card : ℝ) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hκ := le_max_right (kappa q c n) 0
  rw [h1]
  calc ∑ y with blkF q n y = some k ∧ blkA q n y = true, (pairRate q c n y : ℝ)
      ≤ ∑ y with blkF q n y = some k ∧ blkA q n y = true, max (kappa q c n) 0 * q y.2 :=
        Finset.sum_le_sum fun y _ => pairRate_le hq c y
    _ = max (kappa q c n) 0 * ∑ j : Fin w, q j * ((Finset.univ.filter
          fun i : Fin (n - insertWidth q) =>
            blkF q n (i, j) = some k ∧ blkA q n (i, j) = true).card : ℝ) := by
        rw [← Finset.mul_sum, h2]
    _ ≤ max (kappa q c n) 0 *
          ∑ j : Fin w, q j * ((if blkU q = 1 then j.val + 1 else 2 : ℕ) : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hκ
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_blkA_le k j) (hq.1 j)
    _ = max (kappa q c n) 0 * min (expectedInsert q) 2 := by
        congr 1
        unfold blkU
        by_cases hE : expectedInsert q ≤ 2
        · simp only [hE, ite_true, min_eq_left hE]
          unfold expectedInsert
          rfl
        · simp only [hE, ite_false, show (2 : ℕ) ≠ 1 by norm_num]
          rw [min_eq_right (by linarith), ← Finset.sum_mul, hq.2]
          norm_num

private lemma tieBound_antitone {θ Λ Λ' : ℝ} (hΛ : 0 ≤ Λ) (hle : Λ ≤ Λ') :
    tieBound θ Λ' ≤ tieBound θ Λ := by
  unfold tieBound
  have hr0 : 0 ≤ √(θ * (1 - θ)) := Real.sqrt_nonneg _
  have hrh : √(θ * (1 - θ)) ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [sq_nonneg (θ - 1 / 2)]
  have hβ : 0 ≤ 1 - 2 * √(θ * (1 - θ)) := by linarith
  refine div_le_div₀ (exp_pos _).le ?_ (by positivity) ?_
  · exact exp_le_exp.2 (by nlinarith)
  · gcongr

/-- **Too little coverage fails.** -/
private theorem eventually_not_insertSuffices (hq : IsInsertDistribution q) {p c ε : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hcβ : max c 0 * min (expectedInsert q) 2 * (1 - 2 * √(theta p * (1 - theta p))) < 1)
    (hε : ε < 1) : ∀ᶠ n in atTop, ¬ InsertSuffices q p c n ε := by
  set θ := theta p with hθdef
  have ht0 : 0 ≤ θ := theta_nonneg' hp0 hp1
  have hth : θ ≤ 1 / 2 := theta_le_half' p
  set r := √(θ * (1 - θ)) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrh : r ≤ 1 / 2 := by
    rw [hr, Real.sqrt_le_left (by norm_num)]
    nlinarith [sq_nonneg (θ - 1 / 2)]
  set β := 1 - 2 * r with hβ
  have hβ0 : 0 ≤ β := by linarith
  set C := max c 0 with hC
  have hC0 : 0 ≤ C := le_max_right _ _
  set dd := min (expectedInsert q) 2 with hdd
  have hdd0 : 0 ≤ dd := by
    rw [hdd]
    refine le_min ?_ (by norm_num)
    unfold expectedInsert
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hq.1 j) (by positivity)
  set δ := 1 - C * dd * β with hδ
  have hδ0 : 0 < δ := by linarith
  set W := insertWidth q with hW
  have hW1 : 1 ≤ W := one_le_insertWidth hq
  set P := blkP q with hP
  have hP' : P = W + 2 := rfl
  set M := 2 * C * dd * r + 1 with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ 2 * C * dd * r := by positivity
    linarith
  set C2 := (δ / 2) ^ 2 / (8 * P * exp 4 * M) with hC2
  have hC20 : 0 < C2 := by
    have : (0 : ℝ) < P := by rw [hP']; positivity
    positivity
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hN : ∀ᶠ n : ℕ in atTop, 2 * (W + P) + 2 * W / δ ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [(hlog.const_mul_atTop hC20).eventually_gt_atTop (-Real.log (1 - ε)),
    hlog.eventually_ge_atTop 1, hN] with n hn hlogn hnbig
  rintro ⟨est, hest⟩
  set y := Real.log n with hy
  have hWδ : 0 ≤ 2 * (W : ℝ) / δ := by positivity
  have hn2 : (2 : ℝ) * (W + P) ≤ n := by linarith
  have hWn : 2 * W + 2 * P ≤ n := by exact_mod_cast (show ((2 * W + 2 * P : ℕ) : ℝ) ≤ n by
    push_cast; linarith)
  have hPpos : (0 : ℝ) < P := by rw [hP']; positivity
  set a : ℝ := ((n - W : ℕ) : ℝ) with ha
  have ha_eq : a = n - W := by rw [ha, Nat.cast_sub (by omega)]
  have ha2 : (n : ℝ) / 2 ≤ a := by
    rw [ha_eq]
    have : (W : ℝ) ≤ n / 2 := by
      have : (0 : ℝ) ≤ P := hPpos.le
      linarith
    linarith
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℝ) < 2 * (W + P) := by positivity
    linarith
  have hapos : 0 < a := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hκ : max (kappa q c n) 0 ≤ C * (n / a) * y := by
    have h1 : 0 ≤ (n : ℝ) / a * y := by positivity
    refine max_le ?_ (by positivity)
    have : kappa q c n = c * ((n : ℝ) / a * y) := by
      unfold kappa
      rw [← ha]
      ring
    rw [this, show C * (n / a) * y = C * ((n : ℝ) / a * y) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) h1
  have hna2 : (n : ℝ) / a ≤ 2 := by
    rw [div_le_iff₀ hapos]
    linarith
  have hnaδ : (1 - δ) * ((n : ℝ) / a) ≤ 1 - δ / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hapos, ha_eq]
    have hWle : (W : ℝ) ≤ δ / 2 * n := by
      have : 2 * (W : ℝ) / δ ≤ n := by
        have : (0 : ℝ) ≤ 2 * (W + P) := by positivity
        linarith
      rw [div_le_iff₀ hδ0] at this
      linarith
    have hδ1 : δ ≤ 1 := by
      have : 0 ≤ C * dd * β := by positivity
      linarith
    nlinarith
  set Λ0 := max (kappa q c n) 0 * dd with hΛ0def
  have hΛ0 : 0 ≤ Λ0 := by positivity
  set t := tieBound θ Λ0 with htdef
  have hΛβ : Λ0 * β ≤ (1 - δ / 2) * y := by
    calc Λ0 * β ≤ C * (n / a) * y * dd * β := by
          rw [hΛ0def]
          gcongr
      _ = (1 - δ) * ((n : ℝ) / a) * y := by rw [hδ]; ring
      _ ≤ (1 - δ / 2) * y := mul_le_mul_of_nonneg_right hnaδ hy0
  have hΛr : Λ0 * r + 1 ≤ M * y := by
    calc Λ0 * r + 1 ≤ C * (n / a) * y * dd * r + 1 := by
          rw [hΛ0def]
          gcongr
      _ ≤ C * 2 * y * dd * r + 1 := by gcongr
      _ ≤ M * y := by
          rw [hM]
          have : 0 ≤ 2 * C * dd * r := by positivity
          nlinarith
  have ht_lb : exp (-((1 - δ / 2) * y)) / (exp 4 * (M * y)) ≤ t := by
    rw [htdef, tieBound]
    refine div_le_div₀ (exp_pos _).le (exp_le_exp.2 (by linarith)) (by positivity) ?_
    gcongr
  have ht0' : 0 ≤ t := by
    rw [htdef, tieBound]
    positivity
  have ht1 : t ≤ 1 := tieBound_le_one hΛ0
  set K := blkK q n with hKdef
  have hK : (n : ℝ) / (2 * P) ≤ K := by
    have h1 := Nat.lt_div_mul_add (a := n - W) (b := P) (by omega)
    have h1' : ((n - W : ℕ) : ℝ) < K * P + P := by
      rw [hKdef, blkK]
      exact_mod_cast h1
    rw [← ha, ha_eq] at h1'
    rw [div_le_iff₀ (by positivity)]
    have h2 : (n : ℝ) ≤ 2 * ((K : ℝ) * P) := by linarith
    calc (n : ℝ) ≤ 2 * ((K : ℝ) * P) := h2
      _ = K * (2 * P) := by ring
  -- the block bound
  obtain ⟨σ, hσ⟩ := exists_blockPar_le (blkF q n) (blkA q n) (pairRate q c n) ht0 hth
    (fun z => if h : ∃ σ', parity (blkS q n σ') = parity (est ((flatEquiv q n).symm z))
      then h.choose else fun _ => false)
    (fun k => tieBound_antitone (Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _)
      (sum_fibSet_pairRate_le hq c k))
  have hsucc := hest (blkS q n σ)
  rw [insertObsLaw_eq_map q hp0 hp1, measureReal_def, Measure.map_apply
    (MeasurableEquiv.measurable _) (Set.to_countable _).measurableSet, twoLaw_blkS hq] at hsucc
  have hsub : (flatEquiv q n).symm ⁻¹' {ω | parity (est ω) = parity (blkS q n σ)} ⊆
      {z | (if h : ∃ σ', parity (blkS q n σ') = parity (est ((flatEquiv q n).symm z))
        then h.choose else fun _ => false) = σ} := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
    have hex : ∃ σ', parity (blkS q n σ') = parity (est ((flatEquiv q n).symm z)) := ⟨σ, hz.symm⟩
    rw [dite_eq_left hex]
    exact parity_blkS_injective hW1 (hex.choose_spec.trans hz)
  have hle := measureReal_mono
    (μ := twoLaw (pairRate q c n) (theta p) (blockPar (blkF q n) (blkA q n) σ)) hsub
  have h1 : 1 - ε ≤ (1 - t / 2) ^ K := hsucc.trans (hle.trans hσ)
  -- asymptotics
  have hpow : (1 - t / 2) ^ K ≤ exp (-(K * t / 2)) := by
    calc (1 - t / 2) ^ K ≤ exp (-(t / 2)) ^ K :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(t / 2))]) _
      _ = exp (-(K * t / 2)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have hnexp : (n : ℝ) = exp y := (Real.exp_log hnpos).symm
  have hexp2 : ((δ / 2) * y) ^ 2 / 2 ≤ exp ((δ / 2) * y) := by
    have := Real.pow_div_factorial_le_exp ((δ / 2) * y) (by positivity) 2
    simpa using this
  have hbig : C2 * y ≤ K * t / 2 := by
    have hyp : 0 < y := by linarith
    calc C2 * y = ((δ / 2) * y) ^ 2 / 2 / (4 * P * exp 4 * M * y) := by
          rw [hC2]
          field_simp
          ring
      _ ≤ exp ((δ / 2) * y) / (4 * P * exp 4 * M * y) := by gcongr
      _ = (n : ℝ) / (2 * P) * (exp (-((1 - δ / 2) * y)) / (exp 4 * (M * y))) / 2 := by
          rw [hnexp]
          have : exp ((δ / 2) * y) = exp y * exp (-((1 - δ / 2) * y)) := by
            rw [← exp_add]
            congr 1
            ring
          rw [this]
          field_simp
          ring
      _ ≤ K * t / 2 := by
          gcongr
  have hfin : exp (-(K * t / 2)) < 1 - ε := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < 1 - ε), exp_lt_exp]
    linarith
  linarith

end ConverseModel

/-! ## Clusters of a flip pattern -/

section Clusters

variable (W : ℕ)

/-- Candidate first clusters starting at `s`. -/
private def cand (N s : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Ico s N).powerset).filter fun C => s ∈ C ∧ ∀ c ∈ C, c < s + W * C.card

/-- `k` is followed by a gap of length `W` in `V`. -/
private def IsGap (V : Finset ℕ) (k : ℕ) : Prop := ∀ v ∈ V, ¬ (k < v ∧ v < k + W)

private instance (V : Finset ℕ) : DecidablePred (IsGap W V) := fun k => by
  unfold IsGap
  infer_instance

/-- The first gap point of `V` (`0` for the empty set). -/
private noncomputable def gapPt (V : Finset ℕ) : ℕ :=
  if h : (V.filter (IsGap W V)).Nonempty then (V.filter (IsGap W V)).min' h else 0

variable {W}

private lemma span_lt (C : Finset ℕ) (s : ℕ) (hs : s ∈ C) (hmin : ∀ c ∈ C, s ≤ c) (g : ℕ)
    (hsucc : ∀ k ∈ C, k < g → ∃ v ∈ C, k < v ∧ v < k + W) (hW : 1 ≤ W) :
    ∀ c ∈ C, c ≤ g → c < s + W * (C.filter (· ≤ c)).card := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro hc hcg
    by_cases hcs : c = s
    · subst hcs
      have : 1 ≤ (C.filter (· ≤ c)).card :=
        Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨hc, le_rfl⟩⟩
      nlinarith
    · have hsc : s < c := lt_of_le_of_ne (hmin c hc) (Ne.symm hcs)
      set B := C.filter (· < c) with hB
      have hBne : B.Nonempty := ⟨s, Finset.mem_filter.2 ⟨hs, hsc⟩⟩
      set k := B.max' hBne with hk
      have hkB : k ∈ B := Finset.max'_mem _ _
      have hkC : k ∈ C := (Finset.mem_filter.1 hkB).1
      have hkc : k < c := (Finset.mem_filter.1 hkB).2
      obtain ⟨v, hvC, hkv, hvk⟩ := hsucc k hkC (lt_of_lt_of_le hkc hcg)
      have hcv : c ≤ v := by
        by_contra hlt
        push Not at hlt
        have : v ∈ B := Finset.mem_filter.2 ⟨hvC, hlt⟩
        have := Finset.le_max' B v this
        omega
      have ihk := ih k hkc hkC (by omega)
      have hcard : (C.filter (· ≤ k)).card + 1 ≤ (C.filter (· ≤ c)).card := by
        have hsub : insert c (C.filter (· ≤ k)) ⊆ C.filter (· ≤ c) := by
          intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact Finset.mem_filter.2 ⟨hc, le_rfl⟩
          · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
            exact Finset.mem_filter.2 ⟨h1, by omega⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp; omega)] at this
        exact this
      have : W * ((C.filter (· ≤ k)).card + 1) ≤ W * (C.filter (· ≤ c)).card :=
        Nat.mul_le_mul_left _ hcard
      rw [mul_add, mul_one] at this
      omega

private lemma gapPt_spec (V : Finset ℕ) (hV : V.Nonempty) :
    gapPt W V ∈ V ∧ IsGap W V (gapPt W V) ∧ ∀ k ∈ V, k < gapPt W V → ¬ IsGap W V k := by
  have hne : (V.filter (IsGap W V)).Nonempty := by
    refine ⟨V.max' hV, Finset.mem_filter.2 ⟨Finset.max'_mem _ _, ?_⟩⟩
    intro v hv ⟨h1, _⟩
    exact absurd (Finset.le_max' V v hv) (not_le.2 h1)
  have hg : gapPt W V = (V.filter (IsGap W V)).min' hne := by
    unfold gapPt
    rw [dite_eq_left hne]
  have hmem := Finset.min'_mem _ hne
  rw [← hg] at hmem
  refine ⟨(Finset.mem_filter.1 hmem).1, (Finset.mem_filter.1 hmem).2, fun k hk hlt hgap => ?_⟩
  have := Finset.min'_le _ k (Finset.mem_filter.2 ⟨hk, hgap⟩)
  rw [← hg] at this
  omega

private lemma first_cluster (hW : 1 ≤ W) {V : Finset ℕ} {s N : ℕ} (hV : V ⊆ Finset.Ico s N)
    (hs : s ∈ V) :
    V.filter (· ≤ gapPt W V) ∈ cand W N s ∧ V.filter (gapPt W V < ·) ⊆ Finset.Ico (s + 1) N ∧
      (∀ c ∈ V.filter (· ≤ gapPt W V), ∀ d ∈ V.filter (gapPt W V < ·), c + W ≤ d) := by
  obtain ⟨hgV, hgap, hmin⟩ := gapPt_spec (W := W) V ⟨s, hs⟩
  set g := gapPt W V with hg
  have hsg : s ≤ g := (Finset.mem_Ico.1 (hV hgV)).1
  have hsep : ∀ c ∈ V.filter (· ≤ g), ∀ d ∈ V.filter (g < ·), c + W ≤ d := by
    intro c hc d hd
    obtain ⟨-, hcg⟩ := Finset.mem_filter.1 hc
    obtain ⟨hdV, hgd⟩ := Finset.mem_filter.1 hd
    have := hgap d hdV
    push Not at this
    have := this hgd
    omega
  refine ⟨?_, ?_, hsep⟩
  · rw [cand, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨(Finset.filter_subset _ _).trans hV, Finset.mem_filter.2 ⟨hs, hsg⟩, ?_⟩
    intro c hc
    have hspan := span_lt (W := W) (V.filter (· ≤ g)) s (Finset.mem_filter.2 ⟨hs, hsg⟩)
      (fun c hc => (Finset.mem_Ico.1 (hV (Finset.mem_filter.1 hc).1)).1) g ?_ hW c hc
      (Finset.mem_filter.1 hc).2
    · have hle : ((V.filter (· ≤ g)).filter (· ≤ c)).card ≤ (V.filter (· ≤ g)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have : W * ((V.filter (· ≤ g)).filter (· ≤ c)).card ≤ W * (V.filter (· ≤ g)).card :=
        Nat.mul_le_mul_left _ hle
      omega
    · intro k hk hkg
      obtain ⟨hkV, -⟩ := Finset.mem_filter.1 hk
      have hng := hmin k hkV hkg
      unfold IsGap at hng
      push Not at hng
      obtain ⟨v, hvV, hkv, hvk⟩ := hng
      refine ⟨v, Finset.mem_filter.2 ⟨hvV, ?_⟩, hkv, hvk⟩
      by_contra hvg
      push Not at hvg
      have := hgap v hvV
      push Not at this
      have := this hvg
      omega
  · intro d hd
    obtain ⟨hdV, hgd⟩ := Finset.mem_filter.1 hd
    have := hV hdV
    rw [Finset.mem_Ico] at this ⊢
    omega


private lemma filter_le_union_filter_lt (V : Finset ℕ) (g : ℕ) :
    V.filter (· ≤ g) ∪ V.filter (g < ·) = V := by
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  · intro h
    by_cases hx : x ≤ g
    · exact Or.inl ⟨h, hx⟩
    · exact Or.inr ⟨h, by omega⟩

/-- **Cluster recursion.** For an additive weight across gaps of length `W`, the sum of
`exp (-F V)` over the subsets of `[0, N)` is at most `∏_s (1 + A_s)`, where `A_s` sums over the
candidate first clusters starting at `s`. -/
private theorem sum_powerset_le_prod (hW : 1 ≤ W) (F : Finset ℕ → ℝ) (hF0 : F ∅ = 0)
    (hadd : ∀ C D : Finset ℕ, (∀ c ∈ C, ∀ d ∈ D, c + W ≤ d) → F (C ∪ D) = F C + F D) (N : ℕ) :
    ∑ V ∈ (Finset.range N).powerset, exp (-F V) ≤
      ∏ s ∈ Finset.range N, (1 + ∑ C ∈ cand W N s, exp (-F C)) := by
  set G : ℕ → ℝ := fun s => ∑ V ∈ (Finset.Ico s N).powerset, exp (-F V) with hG
  set A : ℕ → ℝ := fun s => ∑ C ∈ cand W N s, exp (-F C) with hA
  have hA0 : ∀ s, 0 ≤ A s := fun s => Finset.sum_nonneg fun _ _ => (exp_pos _).le
  have hG0 : ∀ s, 0 ≤ G s := fun s => Finset.sum_nonneg fun _ _ => (exp_pos _).le
  have hstep : ∀ s, s < N → G s ≤ (1 + A s) * G (s + 1) := by
    intro s hsN
    have hins : Finset.Ico s N = insert s (Finset.Ico (s + 1) N) :=
      (Finset.insert_Ico_add_one_left_eq_Ico hsN).symm
    have hnot : s ∉ Finset.Ico (s + 1) N := by simp
    rw [hG]
    dsimp only
    rw [hins, Finset.sum_powerset_insert hnot]
    -- the sets containing `s`
    set Φ : Finset ℕ → Finset ℕ × Finset ℕ := fun V' =>
      ((insert s V').filter (· ≤ gapPt W (insert s V')),
        (insert s V').filter (gapPt W (insert s V') < ·)) with hΦ
    have hdec : ∀ V' ∈ (Finset.Ico (s + 1) N).powerset,
        Φ V' ∈ cand W N s ×ˢ (Finset.Ico (s + 1) N).powerset ∧
          exp (-F (insert s V')) = exp (-F (Φ V').1) * exp (-F (Φ V').2) := by
      intro V' hV'
      rw [Finset.mem_powerset] at hV'
      have hsub : insert s V' ⊆ Finset.Ico s N := by
        rw [hins]
        exact Finset.insert_subset_insert _ hV'
      obtain ⟨h1, h2, h3⟩ := first_cluster (W := W) hW hsub (Finset.mem_insert_self s V')
      refine ⟨Finset.mem_product.2 ⟨h1, Finset.mem_powerset.2 h2⟩, ?_⟩
      rw [← exp_add, ← neg_add, ← hadd _ _ h3, filter_le_union_filter_lt]
    have hinj : Set.InjOn Φ ((Finset.Ico (s + 1) N).powerset : Set (Finset ℕ)) := by
      intro V₁ h₁ V₂ h₂ h
      have e : ∀ V' : Finset ℕ, insert s V' = (Φ V').1 ∪ (Φ V').2 := fun V' =>
        (filter_le_union_filter_lt _ _).symm
      have h12 : insert s V₁ = insert s V₂ := by rw [e V₁, e V₂, h]
      have n1 : s ∉ V₁ := fun hs => by
        have := Finset.mem_powerset.1 (Finset.mem_coe.1 h₁) hs
        simp at this
      have n2 : s ∉ V₂ := fun hs => by
        have := Finset.mem_powerset.1 (Finset.mem_coe.1 h₂) hs
        simp at this
      rw [← Finset.erase_insert n1, ← Finset.erase_insert n2, h12]
    have hsum : ∑ V' ∈ (Finset.Ico (s + 1) N).powerset, exp (-F (insert s V')) ≤
        A s * G (s + 1) := by
      calc ∑ V' ∈ (Finset.Ico (s + 1) N).powerset, exp (-F (insert s V'))
          = ∑ V' ∈ (Finset.Ico (s + 1) N).powerset, exp (-F (Φ V').1) * exp (-F (Φ V').2) :=
            Finset.sum_congr rfl fun V' hV' => (hdec V' hV').2
        _ = ∑ p ∈ (Finset.Ico (s + 1) N).powerset.image Φ, exp (-F p.1) * exp (-F p.2) :=
            (Finset.sum_image (f := fun p : Finset ℕ × Finset ℕ => exp (-F p.1) * exp (-F p.2))
              hinj).symm
        _ ≤ ∑ p ∈ cand W N s ×ˢ (Finset.Ico (s + 1) N).powerset, exp (-F p.1) * exp (-F p.2) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
            intro p hp
            obtain ⟨V', hV', rfl⟩ := Finset.mem_image.1 hp
            exact (hdec V' hV').1
        _ = A s * G (s + 1) := by
            rw [Finset.sum_product, hA, hG, Finset.sum_mul_sum]
    linarith
  have hind : ∀ k, k ≤ N → G (N - k) ≤ ∏ t ∈ Finset.Ico (N - k) N, (1 + A t) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [hG, hF0]
    | succ k ih =>
      intro hk
      have hlt : N - (k + 1) < N := by omega
      have hs1 : N - (k + 1) + 1 = N - k := by omega
      have hins : Finset.Ico (N - (k + 1)) N = insert (N - (k + 1)) (Finset.Ico (N - k) N) := by
        rw [← hs1]
        exact (Finset.insert_Ico_add_one_left_eq_Ico hlt).symm
      rw [hins, Finset.prod_insert (by rw [Finset.mem_Ico]; omega)]
      calc G (N - (k + 1)) ≤ (1 + A (N - (k + 1))) * G (N - (k + 1) + 1) := hstep _ hlt
        _ = (1 + A (N - (k + 1))) * G (N - k) := by rw [hs1]
        _ ≤ _ := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith [hA0 (N - (k + 1))])
  have := hind N le_rfl
  rw [Nat.sub_self] at this
  simpa only [hG, hA, Finset.range_eq_Ico] using this

private lemma sum_range_pow_exp_le (W : ℕ) {b β γ x : ℝ} (hβ : 0 < β)
    (hx0 : 0 ≤ x) (hx : (2 : ℝ) ^ W * exp (-(x * β / 2)) ≤ 1 / 2) (M : ℕ) :
    ∑ r ∈ Finset.range M, (2 : ℝ) ^ (W * r) * exp (-(x * max b (β * r - γ))) ≤
      ((⌈2 * (b + γ) / β⌉₊ : ℝ) * 2 ^ (W * ⌈2 * (b + γ) / β⌉₊) + 2) * exp (-(x * b)) := by
  set r0 := ⌈2 * (b + γ) / β⌉₊ with hr0
  have hterm : ∀ r ∈ Finset.range M, (2 : ℝ) ^ (W * r) * exp (-(x * max b (β * r - γ))) ≤
      (if r < r0 then (2 : ℝ) ^ (W * r0) else (1 / 2) ^ r) * exp (-(x * b)) := by
    intro r _
    split_ifs with hr
    · refine mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hr.le))
        (exp_le_exp.2 ?_) (exp_pos _).le (by positivity)
      have := le_max_left b (β * r - γ)
      nlinarith
    · push Not at hr
      have hr' : 2 * (b + γ) / β ≤ r := (Nat.le_ceil _).trans (by exact_mod_cast hr)
      have hβr : 2 * (b + γ) ≤ β * r := by
        rw [div_le_iff₀ hβ] at hr'
        linarith
      have hmax : b + β * r / 2 ≤ max b (β * r - γ) :=
        le_max_of_le_right (by linarith)
      calc (2 : ℝ) ^ (W * r) * exp (-(x * max b (β * r - γ)))
          ≤ (2 : ℝ) ^ (W * r) * exp (-(x * (b + β * r / 2))) :=
            mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) (by positivity)
        _ = ((2 : ℝ) ^ W * exp (-(x * β / 2))) ^ r * exp (-(x * b)) := by
            rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul, mul_assoc, ← exp_add]
            congr 2
            ring
        _ ≤ (1 / 2) ^ r * exp (-(x * b)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx r) (exp_pos _).le
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  rw [Finset.sum_ite]
  have h1 : ∑ r ∈ (Finset.range M).filter (· < r0), (2 : ℝ) ^ (W * r0) ≤
      (r0 : ℝ) * 2 ^ (W * r0) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : ((Finset.range M).filter (· < r0)).card ≤ r0 := by
      calc ((Finset.range M).filter (· < r0)).card ≤ (Finset.range r0).card := by
            refine Finset.card_le_card fun r hr => ?_
            rw [Finset.mem_filter] at hr
            exact Finset.mem_range.2 hr.2
        _ = r0 := Finset.card_range _
    exact_mod_cast this
  have h2 : ∑ r ∈ (Finset.range M).filter (fun r => ¬ r < r0), (1 / 2 : ℝ) ^ r ≤ 2 := by
    calc ∑ r ∈ (Finset.range M).filter (fun r => ¬ r < r0), (1 / 2 : ℝ) ^ r
        ≤ ∑ r ∈ Finset.range M, (1 / 2 : ℝ) ^ r :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity
      _ ≤ 2 := by
          have := sum_geometric_two_le M
          simpa using this
  linarith

/-- The candidate clusters starting at `s` with weight at least `max b (β |C| - γ)` contribute at
most a constant times `exp (-x b)`. -/
private lemma sum_cand_le {W N s : ℕ} (w0 : Finset ℕ → ℝ) {b β γ x : ℝ} (hβ : 0 < β)
    (hx0 : 0 ≤ x) (hx : (2 : ℝ) ^ W * exp (-(x * β / 2)) ≤ 1 / 2)
    (hw0 : ∀ C ∈ cand W N s, max b (β * C.card - γ) ≤ w0 C) :
    ∑ C ∈ cand W N s, exp (-(x * w0 C)) ≤
      ((⌈2 * (b + γ) / β⌉₊ : ℝ) * 2 ^ (W * ⌈2 * (b + γ) / β⌉₊) + 2) * exp (-(x * b)) := by
  refine le_trans ?_ (sum_range_pow_exp_le W hβ hx0 hx (N + 1))
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (N + 1))]
  · refine Finset.sum_le_sum fun r _ => ?_
    calc ∑ C ∈ (cand W N s).filter (fun C => C.card = r), exp (-(x * w0 C))
        ≤ ∑ C ∈ (cand W N s).filter (fun C => C.card = r), exp (-(x * max b (β * r - γ))) := by
          refine Finset.sum_le_sum fun C hC => exp_le_exp.2 ?_
          obtain ⟨hC, hr⟩ := Finset.mem_filter.1 hC
          have := hw0 C hC
          rw [hr] at this
          nlinarith
      _ = ((cand W N s).filter (fun C => C.card = r)).card *
            exp (-(x * max b (β * r - γ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (W * r) * exp (-(x * max b (β * r - γ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
          have hsub : (cand W N s).filter (fun C => C.card = r) ⊆
              (Finset.Ico s (s + W * r)).powerset := by
            intro C hC
            obtain ⟨hC, hr⟩ := Finset.mem_filter.1 hC
            rw [cand, Finset.mem_filter, Finset.mem_powerset] at hC
            rw [Finset.mem_powerset]
            intro c hc
            rw [Finset.mem_Ico]
            exact ⟨(Finset.mem_Ico.1 (hC.1 hc)).1, hr ▸ hC.2.2 c hc⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_powerset, Nat.card_Ico, Nat.add_sub_cancel_left] at this
          exact_mod_cast this
  · intro C hC
    rw [cand, Finset.mem_filter, Finset.mem_powerset] at hC
    have := Finset.card_le_card hC.1
    rw [Nat.card_Ico] at this
    exact Finset.mem_range.2 (by omega)

end Clusters

/-! ## Weights of flip patterns on the finite chromosome -/

section Weight

variable {w : ℕ} {q : Fin w → ℝ} {n : ℕ}

variable (q n) in
/-- Weight of a parity-flip pattern `V`: the total stream weight of the pairs whose parity it
changes. -/
private noncomputable def wtN (V : Finset ℕ) : ℝ :=
  ∑ y : Pair q n,
    if (polyOf V * insertGenerator (y.2.val + 1)).coeff (y.1.val + y.2.val) ≠ 0 then q y.2 else 0

private lemma polyOf_empty : polyOf ∅ = 0 := by simp [polyOf]

private lemma wtN_empty : wtN q n ∅ = 0 := by
  simp [wtN, polyOf_empty]

private lemma wtN_nonneg (hq : IsInsertDistribution q) (V : Finset ℕ) : 0 ≤ wtN q n V :=
  Finset.sum_nonneg fun y _ => by split_ifs <;> [exact hq.1 _; exact le_rfl]

private lemma exists_mem_of_coeff_ne_zero {V : Finset ℕ} {s t : ℕ}
    (h : (polyOf V * insertGenerator s).coeff t ≠ 0) : ∃ ℓ ∈ V, ℓ ≤ t ∧ t < ℓ + s := by
  rw [coeff_polyOf_mul] at h
  by_contra hne
  push Not at hne
  apply h
  rw [Finset.card_eq_zero.2]
  · simp
  · rw [Finset.filter_eq_empty_iff]
    intro ℓ hℓ ⟨h1, h2⟩
    exact absurd h2 (not_lt.2 (hne ℓ hℓ h1))

private lemma polyOf_union {C D : Finset ℕ} (h : Disjoint C D) : polyOf
    (C ∪ D) = polyOf C + polyOf D := by
  unfold polyOf
  rw [Finset.sum_union h]

private lemma wtN_union (hq : IsInsertDistribution q) {C D : Finset ℕ}
    (hsep : ∀ c ∈ C, ∀ d ∈ D, c + insertWidth q ≤ d) :
    wtN q n (C ∪ D) = wtN q n C + wtN q n D := by
  have hW := one_le_insertWidth hq
  have hdisj : Disjoint C D := by
    rw [Finset.disjoint_left]
    intro x hxC hxD
    have := hsep x hxC x hxD
    omega
  unfold wtN
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases (hq.1 y.2).lt_or_eq with hqy | hqy
  · have hj := le_insertWidth hqy
    rw [polyOf_union hdisj, add_mul, coeff_add]
    set a := (polyOf C * insertGenerator (y.2.val + 1)).coeff (y.1.val + y.2.val)
    set b := (polyOf D * insertGenerator (y.2.val + 1)).coeff (y.1.val + y.2.val)
    have hab : a = 0 ∨ b = 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨ℓ, hℓ, h1, h2⟩ := exists_mem_of_coeff_ne_zero hcon.1
      obtain ⟨ℓ', hℓ', h1', h2'⟩ := exists_mem_of_coeff_ne_zero hcon.2
      have := hsep ℓ hℓ ℓ' hℓ'
      omega
    rcases hab with ha | hb
    · rw [ha, zero_add]
      simp
    · rw [hb, add_zero]
      simp
  · simp [← hqy]

private lemma wtN_eq (V : Finset ℕ) : wtN q n V = ∑ j : Fin w, q j *
    ((Finset.univ.filter fun i : Fin (n - insertWidth q) =>
      (polyOf V * insertGenerator (j.val + 1)).coeff (i.val + j.val) ≠ 0).card : ℝ) := by
  unfold wtN
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter]
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma hammingWeight_le_card_add {V : Finset ℕ} (hV : V ⊆ Finset.range (n - 1)) (j : Fin w)
    (hj : j.val + 1 ≤ insertWidth q) (hn : insertWidth q ≤ n) :
    hammingWeight (polyOf V * insertGenerator (j.val + 1)) ≤
      (Finset.univ.filter fun i : Fin (n - insertWidth q) =>
        (polyOf V * insertGenerator (j.val + 1)).coeff (i.val + j.val) ≠ 0).card +
          2 * insertWidth q := by
  set F := Finset.univ.filter fun i : Fin (n - insertWidth q) =>
    (polyOf V * insertGenerator (j.val + 1)).coeff (i.val + j.val) ≠ 0 with hF
  have hsub : (polyOf V * insertGenerator (j.val + 1)).support ⊆
      F.image (fun i => i.val + j.val) ∪ Finset.range j.val ∪
        Finset.Ico (n - insertWidth q + j.val) (n - 1 + j.val) := by
    intro t ht
    rw [mem_support_iff] at ht
    obtain ⟨ℓ, hℓ, h1, h2⟩ := exists_mem_of_coeff_ne_zero ht
    have hℓn := Finset.mem_range.1 (hV hℓ)
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    by_cases htj : t < j.val
    · exact Or.inl (Or.inr htj)
    by_cases hta : t < n - insertWidth q + j.val
    · refine Or.inl (Or.inl ⟨⟨t - j.val, by omega⟩, ?_, by simp; omega⟩)
      rw [hF, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only
      rw [show t - j.val + j.val = t by omega]
      exact ht
    · exact Or.inr ⟨by omega, by omega⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (F.image (fun i => i.val + j.val) ∪ Finset.range j.val)
    (Finset.Ico (n - insertWidth q + j.val) (n - 1 + j.val))
  have h3 := Finset.card_union_le (F.image (fun i => i.val + j.val)) (Finset.range j.val)
  have h4 := Finset.card_image_le (s := F) (f := fun i => i.val + j.val)
  rw [Finset.card_range] at h3
  rw [Nat.card_Ico] at h2
  unfold hammingWeight
  omega

private lemma hammingWeight_le_card_of_interior {V : Finset ℕ}
    (hint : ∀ ℓ ∈ V, insertWidth q - 1 ≤ ℓ ∧ ℓ < n - insertWidth q) (j : Fin w)
    (hj : j.val + 1 ≤ insertWidth q) :
    hammingWeight (polyOf V * insertGenerator (j.val + 1)) ≤
      (Finset.univ.filter fun i : Fin (n - insertWidth q) =>
        (polyOf V * insertGenerator (j.val + 1)).coeff (i.val + j.val) ≠ 0).card := by
  set F := Finset.univ.filter fun i : Fin (n - insertWidth q) =>
    (polyOf V * insertGenerator (j.val + 1)).coeff (i.val + j.val) ≠ 0 with hF
  have hsub : (polyOf V * insertGenerator (j.val + 1)).support ⊆
      F.image (fun i => i.val + j.val) := by
    intro t ht
    rw [mem_support_iff] at ht
    obtain ⟨ℓ, hℓ, h1, h2⟩ := exists_mem_of_coeff_ne_zero ht
    have := hint ℓ hℓ
    rw [Finset.mem_image]
    refine ⟨⟨t - j.val, by omega⟩, ?_, by simp; omega⟩
    rw [hF, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only
    rw [show t - j.val + j.val = t by omega]
    exact ht
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma averagedWeight_le_wtN (hq : IsInsertDistribution q) {V : Finset ℕ}
    (hint : ∀ ℓ ∈ V, insertWidth q - 1 ≤ ℓ ∧ ℓ < n - insertWidth q) :
    averagedWeight q (polyOf V) ≤ wtN q n V := by
  rw [wtN_eq, averagedWeight]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases (hq.1 j).lt_or_eq with hqj | hqj
  · refine mul_le_mul_of_nonneg_left ?_ (hq.1 j)
    exact_mod_cast hammingWeight_le_card_of_interior hint j (le_insertWidth hqj)
  · rw [← hqj, zero_mul, zero_mul]

private lemma averagedWeight_sub_le_wtN (hq : IsInsertDistribution q) (hn : insertWidth q ≤ n)
    {V : Finset ℕ} (hV : V ⊆ Finset.range (n - 1)) :
    averagedWeight q (polyOf V) - 2 * insertWidth q ≤ wtN q n V := by
  rw [wtN_eq, averagedWeight, show (2 * insertWidth q : ℝ) = ∑ j, q j * (2 * insertWidth q) by
    rw [← Finset.sum_mul, hq.2, one_mul], ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases (hq.1 j).lt_or_eq with hqj | hqj
  · rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (hq.1 j)
    have := hammingWeight_le_card_add hV j (le_insertWidth hqj) hn
    rw [sub_le_iff_le_add]
    exact_mod_cast this
  · rw [← hqj]
    simp

private lemma wtN_ge_semi (hq : IsInsertDistribution q) {V : Finset ℕ} (hne : V.Nonempty)
    (hV : V ⊆ Finset.range (n - 1)) {j : Fin w} (hjW : j.val + 1 = insertWidth q)
    (h : insertWidth q - 1 ≤ V.min' hne ∨ V.max' hne < n - insertWidth q) :
    q j ≤ wtN q n V := by
  have hW := one_le_insertWidth hq
  have key : ∀ (i : Fin (n - insertWidth q)),
      (polyOf V * insertGenerator (j.val + 1)).coeff (i.val + j.val) ≠ 0 → q j ≤ wtN q n V := by
    intro i hi
    unfold wtN
    calc q j = if (polyOf V * insertGenerator ((i, j).2.val + 1)).coeff
          ((i, j).1.val + (i, j).2.val) ≠ 0 then q (i, j).2 else 0 := by
          simp only
          rw [ite_eq_left hi]
      _ ≤ _ := Finset.single_le_sum (f := fun y : Pair q n =>
          if (polyOf V * insertGenerator (y.2.val + 1)).coeff (y.1.val + y.2.val) ≠ 0 then q y.2
          else 0) (fun y _ => by split_ifs <;> [exact hq.1 _; exact le_rfl])
          (Finset.mem_univ (i, j))
  rcases h with hmin | hmax
  · have hm := Finset.min'_mem V hne
    have hmn := Finset.mem_range.1 (hV hm)
    refine key ⟨V.min' hne - j.val, by omega⟩ ?_
    simp only
    rw [show V.min' hne - j.val + j.val = V.min' hne by omega, coeff_polyOf_mul]
    have : V.filter (fun ℓ => ℓ ≤ V.min' hne ∧ V.min' hne < ℓ + (j.val + 1)) = {V.min' hne} := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hℓ, h1, -⟩
        exact le_antisymm h1 (Finset.min'_le V ℓ hℓ)
      · rintro rfl
        exact ⟨hm, le_rfl, by omega⟩
    rw [this, Finset.card_singleton, Nat.cast_one]
    exact one_ne_zero
  · have hm := Finset.max'_mem V hne
    refine key ⟨V.max' hne, hmax⟩ ?_
    simp only
    rw [coeff_polyOf_mul]
    have : V.filter (fun ℓ => ℓ ≤ V.max' hne + j.val ∧ V.max' hne + j.val < ℓ + (j.val + 1)) =
        {V.max' hne} := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hℓ, -, h2⟩
        exact le_antisymm (Finset.le_max' V ℓ hℓ) (by omega)
      · rintro rfl
        exact ⟨hm, by omega, by omega⟩
    rw [this, Finset.card_singleton, Nat.cast_one]
    exact one_ne_zero

end Weight

/-! ## Achievability: maximum likelihood -/

section Achievability

variable {w : ℕ} {q : Fin w → ℝ} {n : ℕ}

private lemma bval_pairParity (S : Fin n → Bool) (y : Pair q n) (hy : 0 < q y.2) :
    bval (pairParity q S y) =
      (polyOf (setL (parity S)) * insertGenerator (y.2.val + 1)).coeff (y.1.val + y.2.val) := by
  have hj := le_insertWidth hy
  have hi := y.1.isLt
  have h : y.1.val + y.2.val + 1 < n := by omega
  unfold pairParity mateParity
  rw [dite_eq_left h, xor_eq_xor_ofParities, bval_xor_ofParities _ _ _ (by dsimp only; omega),
    coeff_polyOf_mul]
  congr 2
  refine Finset.filter_congr fun ℓ _ => ?_
  dsimp only
  omega

private lemma pairParity_ne_iff (S T : Fin n → Bool) (y : Pair q n) (hy : 0 < q y.2) :
    pairParity q S y ≠ pairParity q T y ↔
      (polyOf (symmDiff (setL (parity S)) (setL (parity T))) *
        insertGenerator (y.2.val + 1)).coeff (y.1.val + y.2.val) ≠ 0 := by
  rw [ne_iff_bval_add_ne_zero, bval_pairParity S y hy, bval_pairParity T y hy, polyOf_symmDiff,
    add_mul, coeff_add]

private lemma pairParity_ofParities_parity (S : Fin n → Bool) :
    pairParity q (ofParities (parity S)) = pairParity q S := by
  funext y
  unfold pairParity mateParity
  split_ifs with h
  · exact (xor_eq_xor_ofParities S _ _).symm
  · rfl

private lemma sum_pairRate_eq (hq : IsInsertDistribution q) (c : ℝ) (S T : Fin n → Bool) :
    ∑ y ∈ Finset.univ.filter (fun y => pairParity q S y ≠ pairParity q T y),
        (pairRate q c n y : ℝ) =
      max (kappa q c n) 0 * wtN q n (symmDiff (setL (parity S)) (setL (parity T))) := by
  rw [wtN, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hr : (pairRate q c n y : ℝ) = max (kappa q c n) 0 * q y.2 := by
    rw [pairRate, Real.coe_toNNReal', max_mul_of_nonneg _ _ (hq.1 _), zero_mul]
  rcases (hq.1 y.2).lt_or_eq with hqy | hqy
  · by_cases hd : pairParity q S y ≠ pairParity q T y
    · rw [ite_eq_left hd, ite_eq_left ((pairParity_ne_iff S T y hqy).1 hd), hr]
    · rw [ite_eq_right hd, ite_eq_right (fun h => hd ((pairParity_ne_iff S T y hqy).2 h)), mul_zero]
  · rw [hr, ← hqy]
    simp

private lemma mem_setL {L : Fin (n - 1) → Bool} (ℓ : Fin (n - 1)) : ℓ.val ∈ setL L ↔ L ℓ = true
    := by
  simp [setL, ℓ.isLt]

private lemma setL_injective : Function.Injective (setL (n := n)) := by
  intro L L' h
  funext ℓ
  have h1 := mem_setL (L := L) ℓ
  have h2 := mem_setL (L := L') ℓ
  rw [h] at h1
  cases hL : L ℓ <;> cases hL' : L' ℓ <;> simp_all

private lemma setL_subset (L : Fin (n - 1) → Bool) : setL L ⊆ Finset.range (n - 1) :=
  Finset.filter_subset _ _

variable (q) in
/-- Likelihood of the parities `L`. -/
private noncomputable def lik (p c : ℝ) (n : ℕ) (L : Fin (n - 1) → Bool) : Measure
    (Pair q n × Bool → ℕ) :=
  twoLaw (pairRate q c n) (theta p) (pairParity q (ofParities L))

private instance (p c : ℝ) (n : ℕ) (L : Fin (n - 1) → Bool) : IsProbabilityMeasure (lik q p c n L)
    := by
  unfold lik
  infer_instance

variable (q) in
/-- A maximum-likelihood parity vector. -/
private noncomputable def mlL (p c : ℝ) (n : ℕ) (z : Pair q n × Bool → ℕ) : Fin (n - 1) → Bool :=
  (Finset.univ.exists_max_image (fun L => (lik q p c n L).real {z}) Finset.univ_nonempty).choose

private lemma mlL_spec (p c : ℝ) (z : Pair q n × Bool → ℕ) (L : Fin (n - 1) → Bool) :
    (lik q p c n L).real {z} ≤ (lik q p c n (mlL q p c n z)).real {z} :=
  (Finset.univ.exists_max_image (fun L => (lik q p c n L).real {z})
    Finset.univ_nonempty).choose_spec.2 L (Finset.mem_univ _)

variable (q) in
/-- The maximum-likelihood assembler. -/
private noncomputable def mlEst (p c : ℝ) (n : ℕ) (ω : InsertObservation q n) : Fin n → Bool :=
  ofParities (mlL q p c n (flatEquiv q n ω))

/-- **Union bound for the maximum-likelihood assembler.** -/
private theorem one_sub_le_mlEst (hq : IsInsertDistribution q) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : p ≠ 1 / 2) (c : ℝ) (S : Fin n → Bool) :
    1 - ∑ V ∈ (Finset.range (n - 1)).powerset.filter (· ≠ ∅),
        exp (-(max (kappa q c n) 0 * (1 - 2 * √(theta p * (1 - theta p))) * wtN q n V)) ≤
      (insertObsLaw q p c n S).real {ω | parity (mlEst q p c n ω) = parity S} := by
  set L := parity S with hL
  set β := 1 - 2 * √(theta p * (1 - theta p)) with hβ
  have ht0 := theta_nonneg' hp0 hp1
  have htl := theta_lt_half' hp
  have hνL : lik q p c n L = twoLaw (pairRate q c n) (theta p) (pairParity q S) := by
    rw [lik, hL, pairParity_ofParities_parity]
  -- success in flat coordinates
  have hsucc : (insertObsLaw q p c n S).real {ω | parity (mlEst q p c n ω) = parity S} =
      (lik q p c n L).real {z | mlL q p c n z = L} := by
    rw [insertObsLaw_eq_map q hp0 hp1, measureReal_def, Measure.map_apply
      (MeasurableEquiv.measurable _) (Set.to_countable _).measurableSet, hνL, measureReal_def]
    congr 2
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, mlEst, MeasurableEquiv.apply_symm_apply,
      parity_ofParities]
    exact Iff.rfl
  rw [hsucc]
  -- the failure set
  have hfail : {z | mlL q p c n z = L}ᶜ ⊆ ⋃ L' ∈ Finset.univ.erase L,
      {z | (lik q p c n L).real {z} ≤ (lik q p c n L').real {z}} := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hz
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨mlL q p c n z, hz, mlL_spec p c z L⟩
  have hterm : ∀ L' ∈ Finset.univ.erase L,
      (lik q p c n L).real {z | (lik q p c n L).real {z} ≤ (lik q p c n L').real {z}} ≤
        exp (-(max (kappa q c n) 0 * β * wtN q n (symmDiff (setL L) (setL L')))) := by
    intro L' _
    have h := twoLaw_le_alt_le (pairRate q c n) ht0 htl
      (Finset.univ.filter fun y => pairParity q (ofParities L) y ≠ pairParity q (ofParities L') y)
      (pairParity q (ofParities L)) (pairParity q (ofParities L')) (fun y => by simp)
    rw [sum_pairRate_eq hq c, parity_ofParities, parity_ofParities] at h
    refine ENNReal.toReal_le_of_le_ofReal (exp_pos _).le ?_
    rw [show max (kappa q c n) 0 * β * wtN q n (symmDiff (setL L) (setL L')) =
      max (kappa q c n) 0 * wtN q n (symmDiff (setL L) (setL L')) * β by ring]
    exact h
  have hbound : (lik q p c n L).real {z | mlL q p c n z = L}ᶜ ≤
      ∑ L' ∈ Finset.univ.erase L,
        exp (-(max (kappa q c n) 0 * β * wtN q n (symmDiff (setL L) (setL L')))) :=
    (measureReal_mono hfail (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum hterm))
  have hreindex : ∑ L' ∈ Finset.univ.erase L,
        exp (-(max (kappa q c n) 0 * β * wtN q n (symmDiff (setL L) (setL L')))) ≤
      ∑ V ∈ (Finset.range (n - 1)).powerset.filter (· ≠ ∅),
        exp (-(max (kappa q c n) 0 * β * wtN q n V)) := by
    have hinj : Set.InjOn (fun L' => symmDiff (setL L) (setL L'))
        (Finset.univ.erase L : Set (Fin (n - 1) → Bool)) := by
      intro L₁ _ L₂ _ h
      exact setL_injective (symmDiff_right_injective (setL L) h)
    rw [← Finset.sum_image (f := fun V => exp (-(max (kappa q c n) 0 * β * wtN q n V))) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => (exp_pos _).le
    intro V hV
    obtain ⟨L', hL', rfl⟩ := Finset.mem_image.1 hV
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨(symmDiff_le_sup (a := setL L) (b := setL L')).trans
      (Finset.union_subset (setL_subset L) (setL_subset L')), ?_⟩
    intro h0
    rw [← Finset.bot_eq_empty, symmDiff_eq_bot] at h0
    exact (Finset.mem_erase.1 hL').1 (setL_injective h0).symm
  rw [measureReal_compl (Set.to_countable _).measurableSet, probReal_univ] at hbound
  have : ∀ V : Finset ℕ, exp (-(max (kappa q c n) 0 * β * wtN q n V)) =
      exp (-(max (kappa q c n) 0 * (1 - 2 * √(theta p * (1 - theta p))) * wtN q n V)) := by
    intro V
    rw [hβ]
  simp_rw [this] at hreindex
  linarith

private lemma one_le_expectedInsert (hq : IsInsertDistribution q) : 1 ≤ expectedInsert q := by
  unfold expectedInsert
  calc (1 : ℝ) = ∑ j, q j * 1 := by simp [hq.2]
    _ ≤ ∑ j, q j * ((j.val + 1 : ℕ) : ℝ) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by simp) (hq.1 j)

private lemma lin_wtN (hq : IsInsertDistribution q) {β' : ℝ}
    (hlin : ∀ u : Polynomial (ZMod 2), β' * u.support.card ≤ averagedWeight q u)
    (hn : insertWidth q ≤ n) {C : Finset ℕ} (hC : C ⊆ Finset.range (n - 1)) :
    β' * C.card - 2 * (insertWidth q : ℝ) ≤ wtN q n C := by
  have := hlin (polyOf C)
  rw [support_polyOf] at this
  have := averagedWeight_sub_le_wtN hq hn hC (n := n)
  linarith

private lemma cand_card_of_ge {W N s : ℕ} {C : Finset ℕ} (hC : C ∈ cand W N s) {ℓ : ℕ} (hℓ : ℓ ∈ C)
    :
    ℓ - s < W * C.card := by
  rw [cand, Finset.mem_filter, Finset.mem_powerset] at hC
  have := hC.2.2 ℓ hℓ
  have := (Finset.mem_Ico.1 (hC.1 hℓ)).1
  omega

private lemma cand_sub {W N s : ℕ} {C : Finset ℕ} (hC : C ∈ cand W N s) : C ⊆ Finset.Ico s N := by
  rw [cand, Finset.mem_filter, Finset.mem_powerset] at hC
  exact hC.1

private lemma cand_min' {W N s : ℕ} {C : Finset ℕ} (hC : C ∈ cand W N s) (hne : C.Nonempty) :
    C.min' hne = s := by
  rw [cand, Finset.mem_filter, Finset.mem_powerset] at hC
  refine le_antisymm (Finset.min'_le _ _ hC.2.1) (Finset.le_min' _ _ _ fun c hc => ?_)
  exact (Finset.mem_Ico.1 (hC.1 hc)).1

/-- Deep clusters weigh at least the averaged free distance. -/
private lemma wtN_ge_deep (hq : IsInsertDistribution q) {β' : ℝ} (hβ' : 0 < β')
    (hlin : ∀ u : Polynomial (ZMod 2), β' * u.support.card ≤ averagedWeight q u)
    (hn : insertWidth q ≤ n) {s : ℕ} (hs : insertWidth q - 1 ≤ s)
    (hR : s + (insertWidth q * ⌈(min (expectedInsert q) 2 + 2 * (insertWidth q : ℝ)) / β'⌉₊ +
      insertWidth q) ≤ n - insertWidth q) {C : Finset ℕ} (hC : C ∈ cand (insertWidth q) (n - 1) s) :
    max (min (expectedInsert q) 2) (β' * C.card - 2 * (insertWidth q : ℝ)) ≤ wtN q n C := by
  have hsub := cand_sub hC
  have hCr : C ⊆ Finset.range (n - 1) := hsub.trans fun x hx => by
    rw [Finset.mem_Ico] at hx
    exact Finset.mem_range.2 hx.2
  have hlin' := lin_wtN hq hlin hn hCr
  refine max_le ?_ hlin'
  by_cases hint : ∀ ℓ ∈ C, insertWidth q - 1 ≤ ℓ ∧ ℓ < n - insertWidth q
  · have hne : C ≠ ∅ := by
      rw [cand, Finset.mem_filter] at hC
      exact Finset.ne_empty_of_mem hC.2.1
    have hpoly : polyOf C ≠ 0 := by
      intro h0
      have := support_polyOf C
      rw [h0, support_zero] at this
      exact hne this.symm
    exact (min_le_averagedWeight hq hpoly).trans (averagedWeight_le_wtN hq hint)
  · push Not at hint
    obtain ⟨ℓ, hℓ, hℓ'⟩ := hint
    have hsℓ := (Finset.mem_Ico.1 (hsub hℓ)).1
    have hℓa : n - insertWidth q ≤ ℓ := hℓ' (by omega)
    have hlt := cand_card_of_ge hC hℓ
    set r1 := ⌈(min (expectedInsert q) 2 + 2 * (insertWidth q : ℝ)) / β'⌉₊ with hr1
    have hcard : r1 ≤ C.card := by
      by_contra hcon
      push Not at hcon
      have : insertWidth q * C.card ≤ insertWidth q * r1 := Nat.mul_le_mul_left _ hcon.le
      omega
    have h1 : (min (expectedInsert q) 2 + 2 * (insertWidth q : ℝ)) / β' ≤ C.card :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 hcard)
    rw [div_le_iff₀ hβ'] at h1
    linarith

/-- Every cluster weighs at least the weight of the widest stream, once `n` is large. -/
private lemma wtN_ge_bdry (hq : IsInsertDistribution q) {β' : ℝ} (hβ' : 0 < β')
    (hlin : ∀ u : Polynomial (ZMod 2), β' * u.support.card ≤ averagedWeight q u)
    {j : Fin w} (hjW : j.val + 1 = insertWidth q)
    (hn : 2 * insertWidth q + insertWidth q * ⌈(q j + 2 * (insertWidth q : ℝ)) / β'⌉₊ ≤ n)
    {s : ℕ} {C : Finset ℕ} (hC : C ∈ cand (insertWidth q) (n - 1) s) :
    max (q j) (β' * C.card - 2 * (insertWidth q : ℝ)) ≤ wtN q n C := by
  have hsub := cand_sub hC
  have hCr : C ⊆ Finset.range (n - 1) := hsub.trans fun x hx => by
    rw [Finset.mem_Ico] at hx
    exact Finset.mem_range.2 hx.2
  have hlin' := lin_wtN hq hlin (by omega) hCr
  refine max_le ?_ hlin'
  have hsC : s ∈ C := by
    rw [cand, Finset.mem_filter] at hC
    exact hC.2.1
  have hne : C.Nonempty := ⟨s, hsC⟩
  by_cases h : insertWidth q - 1 ≤ C.min' hne ∨ C.max' hne < n - insertWidth q
  · exact wtN_ge_semi hq hne hCr hjW h
  · push Not at h
    obtain ⟨h1, h2⟩ := h
    rw [cand_min' hC hne] at h1
    have hlt := cand_card_of_ge hC (Finset.max'_mem C hne)
    set r2 := ⌈(q j + 2 * (insertWidth q : ℝ)) / β'⌉₊ with hr2
    have hcard : r2 ≤ C.card := by
      by_contra hcon
      push Not at hcon
      have : insertWidth q * C.card ≤ insertWidth q * r2 := Nat.mul_le_mul_left _ hcon.le
      omega
    have h3 : (q j + 2 * (insertWidth q : ℝ)) / β' ≤ C.card :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 hcard)
    rw [div_le_iff₀ hβ'] at h3
    linarith

private lemma card_not_deep (W R0 n : ℕ) :
    ((Finset.range (n - 1)).filter fun s => ¬ (W - 1 ≤ s ∧ s + R0 ≤ n - W)).card ≤ 2 * W + R0 := by
  have hsub : (Finset.range (n - 1)).filter (fun s => ¬ (W - 1 ≤ s ∧ s + R0 ≤ n - W)) ⊆
      Finset.range (W - 1) ∪ Finset.Ico (n - W + 1 - R0) (n - 1) := by
    intro s hs
    rw [Finset.mem_filter, Finset.mem_range] at hs
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_range, Nat.card_Ico]
  omega

/-- **Enough coverage suffices.** -/
private theorem eventually_insertSuffices (hq : IsInsertDistribution q) (hcode : NonCatastrophic q)
    {p c ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : p ≠ 1 / 2) (hc : 0 < c)
    (hcβ : 1 < c * min (expectedInsert q) 2 * (1 - 2 * √(theta p * (1 - theta p))))
    (hε : 0 < ε) : ∀ᶠ n in atTop, InsertSuffices q p c n ε := by
  set β := 1 - 2 * √(theta p * (1 - theta p)) with hβ
  set dd := min (expectedInsert q) 2 with hdd
  have hdd1 : 1 ≤ dd := le_min (one_le_expectedInsert hq) (by norm_num)
  have hβ0 : 0 < β := by
    by_contra h
    push Not at h
    have : c * dd * β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  set W := insertWidth q with hW
  have hW1 : 1 ≤ W := one_le_insertWidth hq
  obtain ⟨β', hβ', hlin⟩ := exists_mul_card_le_averagedWeight hq hcode
  obtain ⟨jW, hqW, hjW⟩ := exists_insertWidth hq
  set qW := q jW with hqWdef
  set γ : ℝ := 2 * (W : ℝ) with hγ
  have hγ0 : 0 ≤ γ := by positivity
  set K1 : ℝ := (⌈2 * (dd + γ) / β'⌉₊ : ℝ) * 2 ^ (W * ⌈2 * (dd + γ) / β'⌉₊) + 2 with hK1
  set K2 : ℝ := (⌈2 * (qW + γ) / β'⌉₊ : ℝ) * 2 ^ (W * ⌈2 * (qW + γ) / β'⌉₊) + 2 with hK2
  have hK10 : 0 ≤ K1 := by positivity
  have hK20 : 0 ≤ K2 := by positivity
  set R0 := W * ⌈(dd + 2 * (W : ℝ)) / β'⌉₊ + W with hR0
  set r2 := ⌈(qW + 2 * (W : ℝ)) / β'⌉₊ with hr2
  set δ := c * dd * β - 1 with hδ
  have hδ0 : 0 < δ := by linarith
  set x0 : ℝ := 2 * ((W + 1) * Real.log 2) / β' with hx0
  set L1 := Real.log (1 + ε) with hL1
  have hL10 : 0 < L1 := Real.log_pos (by linarith)
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim1 : Tendsto (fun n : ℕ => K1 * exp (-(δ * Real.log n))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hlog.const_mul_atTop hδ0)).const_mul K1
    simpa using this
  have hcqW : 0 < c * β * qW := by positivity
  have hlim2 : Tendsto (fun n : ℕ => (2 * W + R0 : ℕ) * K2 * exp (-(c * β * qW * Real.log n)))
      atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hlog.const_mul_atTop hcqW)).const_mul ((2 * W + R0 : ℕ) * K2)
    simpa using this
  filter_upwards [hlim1.eventually (ge_mem_nhds (half_pos hL10)),
    hlim2.eventually (ge_mem_nhds (half_pos hL10)),
    (hlog.const_mul_atTop (show 0 < c * β by positivity)).eventually_ge_atTop x0,
    hlog.eventually_ge_atTop 1,
    eventually_ge_atTop (2 * W + W * r2 + 1)] with n hn1 hn2 hnx hlogn hnbig
  refine ⟨mlEst q p c n, fun S => ?_⟩
  have hml := one_sub_le_mlEst hq hp0 hp1 hp c S (n := n)
  set y := Real.log n with hy
  have hy1 : 1 ≤ y := hlogn
  have hnW : W < n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- the scale `x`
  set κ := kappa q c n with hκ
  have hapos : (0 : ℝ) < ((n - W : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - W by omega)
  have hκy : c * y ≤ κ := by
    rw [hκ, kappa, le_div_iff₀ hapos]
    have : ((n - W : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n W
    have : 0 ≤ c * y := by positivity
    nlinarith
  have hκ0 : 0 ≤ κ := le_trans (by positivity) hκy
  rw [max_eq_left hκ0] at hml
  set x := κ * β with hxdef
  have hx : c * β * y ≤ x := by
    rw [hxdef]
    nlinarith
  have hx0' : 0 ≤ x := by positivity
  have hxβ : (2 : ℝ) ^ W * exp (-(x * β' / 2)) ≤ 1 / 2 := by
    have hxx0 : x0 ≤ x := hnx.trans hx
    have h1 : (W + 1) * Real.log 2 ≤ x * β' / 2 := by
      rw [hx0, div_le_iff₀ hβ'] at hxx0
      linarith
    have h2 : (2 : ℝ) ^ W * exp (-(x * β' / 2)) ≤ 2 ^ W * exp (-((W + 1) * Real.log 2)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (by positivity)
    refine h2.trans (le_of_eq ?_)
    rw [show -((W + 1 : ℝ) * Real.log 2) = Real.log ((2 : ℝ) ^ (W + 1))⁻¹ by
      rw [Real.log_inv, Real.log_pow]; push_cast; ring, Real.exp_log (by positivity), pow_succ]
    field_simp
  -- the sum over nonempty patterns
  set f : Finset ℕ → ℝ := fun V => exp (-(x * wtN q n V)) with hf
  have hsplit : ∑ V ∈ (Finset.range (n - 1)).powerset.filter (· ≠ ∅), f V =
      ∑ V ∈ (Finset.range (n - 1)).powerset, f V - 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n - 1)).powerset (· ≠ ∅) f]
    have : (Finset.range (n - 1)).powerset.filter (fun V => ¬ V ≠ ∅) = {∅} := by
      ext V
      simp only [Finset.mem_filter, Finset.mem_powerset, not_not, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl
        exact ⟨Finset.empty_subset _, rfl⟩
    rw [this, Finset.sum_singleton, hf]
    simp [wtN_empty]
  have hprod := sum_powerset_le_prod (W := W) hW1 (fun V => x * wtN q n V) (by simp [wtN_empty])
    (fun C D hsep => by rw [wtN_union hq hsep, mul_add]) (n - 1)
  -- per-start bounds
  have hA : ∀ s ∈ Finset.range (n - 1), ∑ C ∈ cand W (n - 1) s, exp (-(x * wtN q n C)) ≤
      if W - 1 ≤ s ∧ s + R0 ≤ n - W then K1 * exp (-(x * dd)) else K2 * exp (-(x * qW)) := by
    intro s _
    split_ifs with hs
    · exact sum_cand_le (wtN q n) hβ' hx0' hxβ
        fun C hC => wtN_ge_deep hq hβ' hlin hnW.le hs.1 hs.2 hC
    · exact sum_cand_le (wtN q n) hβ' hx0' hxβ
        fun C hC => wtN_ge_bdry hq hβ' hlin hjW
          (by convert (show 2 * W + W * r2 ≤ n by omega) using 2) hC
  have hsumA : ∑ s ∈ Finset.range (n - 1), ∑ C ∈ cand W (n - 1) s, exp (-(x * wtN q n C)) ≤
      L1 := by
    refine (Finset.sum_le_sum hA).trans ?_
    rw [Finset.sum_ite]
    have hdeep : ∑ s ∈ (Finset.range (n - 1)).filter (fun s => W - 1 ≤ s ∧ s + R0 ≤ n - W),
        K1 * exp (-(x * dd)) ≤ n * K1 * exp (-(x * dd)) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc (n : ℝ)]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hK10 (exp_pos _).le)
      have := Finset.card_le_card (Finset.filter_subset (fun s => W - 1 ≤ s ∧ s + R0 ≤ n - W)
        (Finset.range (n - 1)))
      rw [Finset.card_range] at this
      exact_mod_cast this.trans (Nat.sub_le n 1)
    have hbd : ∑ s ∈ (Finset.range (n - 1)).filter (fun s => ¬ (W - 1 ≤ s ∧ s + R0 ≤ n - W)),
        K2 * exp (-(x * qW)) ≤ (2 * W + R0 : ℕ) * K2 * exp (-(x * qW)) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc ((2 * W + R0 : ℕ) : ℝ)]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hK20 (exp_pos _).le)
      exact_mod_cast card_not_deep W R0 n
    have hdeep' : (n : ℝ) * K1 * exp (-(x * dd)) ≤ K1 * exp (-(δ * y)) := by
      have hnexp : (n : ℝ) = exp y := (Real.exp_log hnpos).symm
      rw [hnexp, mul_comm (exp y), mul_assoc, ← exp_add]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hK10
      have h2 : c * β * y * dd ≤ x * dd := mul_le_mul_of_nonneg_right hx (by positivity)
      have h3 : δ * y = c * β * y * dd - y := by rw [hδ]; ring
      linarith
    have hbd' : ((2 * W + R0 : ℕ) : ℝ) * K2 * exp (-(x * qW)) ≤
        ((2 * W + R0 : ℕ) : ℝ) * K2 * exp (-(c * β * qW * y)) := by
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
      have h2 : c * β * y * qW ≤ x * qW := mul_le_mul_of_nonneg_right hx hqW.le
      have h3 : c * β * qW * y = c * β * y * qW := by ring
      linarith
    linarith
  have hexp : ∏ s ∈ Finset.range (n - 1), (1 + ∑ C ∈ cand W (n - 1) s, exp (-(x * wtN q n C))) ≤
      1 + ε := by
    calc ∏ s ∈ Finset.range (n - 1), (1 + ∑ C ∈ cand W (n - 1) s, exp (-(x * wtN q n C)))
        ≤ ∏ s ∈ Finset.range (n - 1), exp (∑ C ∈ cand W (n - 1) s, exp (-(x * wtN q n C))) :=
          Finset.prod_le_prod₀ (fun s _ => by positivity)
            fun s _ => by linarith [Real.add_one_le_exp (∑ C ∈ cand W (n - 1) s,
              exp (-(x * wtN q n C)))]
      _ = exp (∑ s ∈ Finset.range (n - 1), ∑ C ∈ cand W (n - 1) s, exp (-(x * wtN q n C))) :=
          (Real.exp_sum _ _).symm
      _ ≤ exp L1 := exp_le_exp.2 hsumA
      _ = 1 + ε := Real.exp_log (by linarith)
  have : ∑ V ∈ (Finset.range (n - 1)).powerset.filter (· ≠ ∅), f V ≤ ε := by
    rw [hsplit]
    linarith
  rw [hf] at this
  simp only [hxdef] at this
  linarith

end Achievability

/-! ## Assembly -/

section Assembly

private lemma informationFactor_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : p ≠ 1 / 2) :
    informationFactor p = 1 - 2 * √(theta p * (1 - theta p)) := by
  have ht0 := theta_nonneg' hp0 hp1
  have htl := theta_lt_half' hp
  unfold informationFactor
  split_ifs with h
  · rw [h]
    simp
  · rw [exp_neg_halfDivergence (lt_of_le_of_ne ht0 (Ne.symm h)) (by linarith)]

private lemma informationFactor_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : p ≠ 1 / 2) :
    0 < informationFactor p := by
  have ht0 := theta_nonneg' hp0 hp1
  have htl := theta_lt_half' hp
  rw [informationFactor_eq hp0 hp1 hp]
  have : √(theta p * (1 - theta p)) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith
  linarith

private theorem isOptimalInsertCoverage_min {w : ℕ} {q : Fin w → ℝ} (hq : IsInsertDistribution q)
    (hcode : NonCatastrophic q) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : p ≠ 1 / 2) :
    IsOptimalInsertCoverage q p (1 / (min (expectedInsert q) 2 * informationFactor p)) := by
  intro ε hε0 hε1
  have hIF := informationFactor_pos hp0 hp1 hp
  have hdd : 0 < min (expectedInsert q) 2 :=
    lt_of_lt_of_le one_pos (le_min (one_le_expectedInsert hq) (by norm_num))
  rw [informationFactor_eq hp0 hp1 hp] at hIF ⊢
  set β := 1 - 2 * √(theta p * (1 - theta p)) with hβ
  set dd := min (expectedInsert q) 2 with hdddef
  set c := 1 / (dd * β) with hcdef
  have hc : c * dd * β = 1 := by
    rw [hcdef]
    field_simp
  have hc0 : 0 < c := by positivity
  refine ⟨eventually_not_insertSuffices hq hp0 hp1 ?_ hε1,
    eventually_insertSuffices hq hcode hp0 hp1 hp (by positivity) ?_ hε0⟩
  · rcases le_or_gt (c - ε) 0 with h | h
    · rw [max_eq_right h]
      simp
    · rw [max_eq_left h.le]
      have : 0 < ε * dd * β := by positivity
      nlinarith
  · have : 0 < ε * dd * β := by positivity
    nlinarith

private lemma isInsertDistribution_uniformWeights {w : ℕ} (hw : 0 < w) :
    IsInsertDistribution (uniformWeights w) := by
  refine ⟨fun _ => by unfold uniformWeights; positivity, ?_⟩
  simp only [uniformWeights, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private lemma nonCatastrophic_uniformWeights {w : ℕ} (hw : 0 < w) : NonCatastrophic
    (uniformWeights w) := by
  unfold NonCatastrophic
  rw [Ideal.eq_top_iff_one]
  refine Ideal.subset_span ⟨⟨0, hw⟩, by unfold uniformWeights; positivity, ?_⟩
  simp [insertGenerator]

private lemma expectedInsert_uniformWeights (w : ℕ) (hw : 0 < w) :
    expectedInsert (uniformWeights w) = ((w : ℝ) + 1) / 2 := by
  unfold expectedInsert uniformWeights
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => (((j + 1 : ℕ)) : ℝ)) w]
  have hsum : ∀ m : ℕ, ∑ j ∈ Finset.range m, (((j + 1 : ℕ)) : ℝ) = m * (m + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [hsum]
  have : (w : ℝ) ≠ 0 := by positivity
  field_simp

end Assembly

/-- **Optimal haplotype-assembly coverage via convolutional-code free distance.**
For a valid allele-error probability other than `1/2`, uniform separations `1, 2`
have threshold `(2/3) / (1 - exp (-D(theta)))`. For `w ≥ 3`, the encoder has free
distance `2w`, and uniform separations `1, …, w` have threshold
`w / (d_free (1 - exp (-D(theta)))) = (1/2) / (1 - exp (-D(theta)))`.
For any finite separation distribution with non-catastrophic supported generators,
the minimum averaged output weight is `min {E[W], 2}` and the coverage threshold is
its reciprocal times `1 / (1 - exp (-D(theta)))`. The minimum is attained.
The coverage lies between one half and one times `1 / informationFactor p`, the
adjacent-SNP threshold with the same endpoint convention, so the improvement is at
most a factor of two.

The probability restrictions and finite positive width make the sampling model valid.
The uninformative error rate `p = 1/2` is excluded; noiseless endpoints `p = 0, 1`
use `exp (-D(0)) = 0` through `informationFactor`. Finite inputs include their full
termination tails. Starts and separations are independent on the common valid-start
range; `insertWidth` uses the largest supported separation, allowing trailing zero weights.
The prerequisite supplies parity reconstruction and the error and divergence functions;
its unproved wanted statement is not assumed.

The positivity hypothesis `_hw` is unused: it follows from `hq`, since the weights of `q` sum
to one.

Source: G. M. Kamath, E. Şaşoğlu and D. Tse, *Optimal haplotype assembly from
high-throughput mate-pair reads*, arXiv:1502.01975 (2015),
https://doi.org/10.48550/arXiv.1502.01975, Section 4, Theorems 4.1, 4.3 and 4.5,
Lemmas 4.2 and 4.4, and Section 5. -/
theorem optimal_coverage_convolutional_code (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : p ≠ 1 / 2) :
    IsOptimalInsertCoverage (uniformWeights 2) p ((2 / 3) / informationFactor p) ∧
    (∀ (w : ℕ) (hw : 3 ≤ w),
      freeDistance w = 2 * w ∧
      IsOptimalInsertCoverage (uniformWeights w) p
        ((w : ℝ) / ((freeDistance w : ℝ) * informationFactor p)) ∧
      (w : ℝ) / ((freeDistance w : ℝ) * informationFactor p) =
        (1 / 2) / informationFactor p) ∧
    (∀ (w : ℕ) (q : Fin w → ℝ) (_hw : 0 < w)
      (hq : IsInsertDistribution q) (hcode : NonCatastrophic q),
      IsLeast {d | ∃ u : Polynomial (ZMod 2), u ≠ 0 ∧ d = averagedWeight q u}
        (min (expectedInsert q) 2) ∧
      averagedFreeDistance q = min (expectedInsert q) 2 ∧
      IsOptimalInsertCoverage q p (1 / (averagedFreeDistance q * informationFactor p)) ∧
      1 / (averagedFreeDistance q * informationFactor p) =
        1 / (min (expectedInsert q) 2 * informationFactor p) ∧
      (1 / informationFactor p) / 2 ≤ 1 / (averagedFreeDistance q * informationFactor p) ∧
      1 / (averagedFreeDistance q * informationFactor p) ≤ 1 / informationFactor p) := by
  have hIF := informationFactor_pos hp0 hp1 hp
  refine ⟨?_, fun w hw => ?_, fun w q _ hq hcode => ?_⟩
  · have h := isOptimalInsertCoverage_min
      (isInsertDistribution_uniformWeights (by norm_num : 0 < 2))
      (nonCatastrophic_uniformWeights (by norm_num : 0 < 2)) hp0 hp1 hp
    rw [expectedInsert_uniformWeights 2 (by norm_num), min_eq_left (by norm_num)] at h
    have e : (2 / 3 : ℝ) / informationFactor p =
        1 / ((((2 : ℕ) : ℝ) + 1) / 2 * informationFactor p) := by
      field_simp
      norm_num
    rw [e]
    exact h
  · have hfd := freeDistance_eq hw
    have heq : (w : ℝ) / ((freeDistance w : ℝ) * informationFactor p) =
        (1 / 2) / informationFactor p := by
      rw [hfd]
      have : (w : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    refine ⟨hfd, ?_, heq⟩
    have h := isOptimalInsertCoverage_min (isInsertDistribution_uniformWeights (by omega : 0 < w))
      (nonCatastrophic_uniformWeights (by omega : 0 < w)) hp0 hp1 hp
    have h3 : (3 : ℝ) ≤ w := by exact_mod_cast hw
    rw [expectedInsert_uniformWeights w (by omega), min_eq_right (by linarith)] at h
    have e : (1 / 2 : ℝ) / informationFactor p = 1 / (2 * informationFactor p) := by
      field_simp
    rw [heq, e]
    exact h
  · have hfree := averagedFreeDistance_eq hq
    have hdd1 : 1 ≤ min (expectedInsert q) 2 := le_min (one_le_expectedInsert hq) (by norm_num)
    have hdd2 : min (expectedInsert q) 2 ≤ 2 := min_le_right _ _
    refine ⟨isLeast_averagedWeight hq, hfree, ?_, by rw [hfree], ?_, ?_⟩
    · rw [hfree]
      exact isOptimalInsertCoverage_min hq hcode hp0 hp1 hp
    · rw [hfree, div_div, one_div_le_one_div (by positivity) (by positivity)]
      nlinarith
    · rw [hfree, one_div_le_one_div (by positivity) hIF]
      nlinarith

end WantedExt.Biology.HaplotypeAssemblyConvolutionalCoverageWanted
