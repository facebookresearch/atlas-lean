/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.Spectrometry.IsotopePatterns
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Folding isotope peak masses

A finite law assigns a nominal shift and an exact mass to the same outcome. Recording two
polynomials, for probability and for the first moment on each nominal-mass fiber, allows us to
fold independent laws without dividing at missing peaks. Only the final readout divides.
`Molecule.peak_eq` identifies that readout with the finite conditional expectation;
`Molecule.folding_recurrence` computes it for the product law. The algorithmic bounds count
coefficient-pair contributions on stored prefix tables, treating scalar arithmetic as unit cost.

Source: S. Böcker, M. C. Letzel, Z. Lipták and A. Pervukhin, *SIRIUS: decomposing isotope
patterns for metabolite identification*, Bioinformatics 25 (2009), 218–224, §§2, 3.3, Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.Bioinformatics.IsotopePeakFolding

open Polynomial Finset Chemistry.Spectrometry

noncomputable section

/-- A finite joint law of nominal shift and exact mass, relative to a lightest nominal mass.
Source: Böcker et al., §2. -/
structure Molecule (Ω : Type*) [Fintype Ω] where
  /-- The lightest nominal mass. -/
  base : ℕ
  /-- Excess nominal mass over the lightest isotope composition. -/
  shift : Ω → ℕ
  /-- A lightest composition is present in the outcome space. -/
  light : ∃ x, shift x = 0
  /-- The exact mass of an outcome, in atomic mass units. -/
  mass : Ω → ℝ
  /-- The probability of each elementary outcome. -/
  weight : Ω → ℝ
  /-- Outcome probabilities are nonnegative. -/
  nonneg : ∀ x, 0 ≤ weight x
  /-- The finite law has total probability one. -/
  total : ∑ x, weight x = 1

/-- The nominal mass of an outcome is the baseline plus its shift (Böcker et al., §2). -/
def Molecule.nominal {Ω : Type*} [Fintype Ω] (A : Molecule Ω) (x : Ω) : ℕ := A.base + A.shift x

/-- Independent union: multiply the outcome probabilities and add both masses
(Böcker et al., §3.3). -/
def Molecule.join {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ] (A : Molecule Ω) (B : Molecule Ψ) :
    Molecule (Ω × Ψ) where
  base := A.base + B.base
  shift z := A.shift z.1 + B.shift z.2
  light := by
    obtain ⟨a, ha⟩ := A.light
    obtain ⟨b, hb⟩ := B.light
    exact ⟨(a, b), by simp [ha, hb]⟩
  mass z := A.mass z.1 + B.mass z.2
  weight z := A.weight z.1 * B.weight z.2
  nonneg z := mul_nonneg (A.nonneg z.1) (B.nonneg z.2)
  total := by simp only [Fintype.sum_prod_type, ← mul_sum, B.total, mul_one, A.total]

/-- Nominal masses add outcome by outcome under independent union (Böcker et al., §3.3). -/
theorem Molecule.nominal_join {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ]
    (A : Molecule Ω) (B : Molecule Ψ) (z : Ω × Ψ) :
    (A.join B).nominal z = A.nominal z.1 + B.nominal z.2 := by
  simp only [nominal, join]
  omega

/-- The nominal `+k` event of a union is partitioned by the unique split `i, k - i` of
its two nominal peaks (Böcker et al., §3.3, proof of Theorem 1). -/
theorem Molecule.nominal_join_peak_iff {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ]
    (A : Molecule Ω) (B : Molecule Ψ) (z : Ω × Ψ) (k : ℕ) :
    (A.join B).nominal z = A.base + B.base + k ↔
      ∃! i : ℕ, i ≤ k ∧ A.nominal z.1 = A.base + i ∧ B.nominal z.2 = B.base + (k - i) := by
  simp only [nominal, join, Nat.add_left_cancel_iff]
  constructor
  · intro h
    exact ⟨A.shift z.1, ⟨by omega, rfl, by omega⟩, fun _ hi => hi.2.1.symm⟩
  · rintro ⟨i, ⟨hi, ha, hb⟩, _⟩
    omega

/-- A normalized, finite isotope pattern in probability and probability-weighted mass
coordinates. An absent peak carries no first moment. Source: Böcker et al., §3.3. -/
@[ext] structure Pattern where
  /-- The coefficient at shift `k` is its probability. -/
  prob : ℝ[X]
  /-- The coefficient at shift `k` is its unnormalized exact-mass moment. -/
  moment : ℝ[X]
  /-- Peak probabilities are nonnegative. -/
  nonneg : ∀ k, 0 ≤ prob.coeff k
  /-- The generating polynomial at one sums all peak probabilities. -/
  total : prob.eval 1 = 1
  /-- A zero-probability peak has zero unnormalized moment. -/
  nullMoment : ∀ k, prob.coeff k = 0 → moment.coeff k = 0

/-- The mean exact mass at a peak, with value zero at an absent peak (Böcker et al., §2). -/
def Pattern.mean (P : Pattern) (k : ℕ) : ℝ := P.moment.coeff k / P.prob.coeff k

/-- The probability times the mean is the first moment, including at absent peaks.
Source: Böcker et al., §3.3, with the zero-peak convention. -/
theorem Pattern.prob_mul_mean (P : Pattern) (k : ℕ) :
    P.prob.coeff k * P.mean k = P.moment.coeff k := by
  by_cases h : P.prob.coeff k = 0
  · simp [h, P.nullMoment k h]
  · simp [mean, h, mul_div_cancel₀]

/-- The isotope pattern of a finite law, formed by grouping weights and weighted exact masses
by their nominal shifts (Böcker et al., §§2, 3.3). -/
def Molecule.pattern {Ω : Type*} [Fintype Ω] (A : Molecule Ω) : Pattern where
  prob := atomPattern univ A.weight A.shift
  moment := atomPattern univ (fun x => A.weight x * A.mass x) A.shift
  nonneg k := by rw [coeff_atomPattern]; exact sum_nonneg fun x _ => A.nonneg x
  total := by simpa [atomPattern, eval_finsetSum] using A.total
  nullMoment k h := by
    rw [coeff_atomPattern] at h ⊢
    have hz := (sum_eq_zero_iff_of_nonneg fun x _ => A.nonneg x).mp h
    exact sum_eq_zero fun x hx => by rw [hz x hx, zero_mul]

/-- Probability and mean at shift `k` are the probability of the nominal-mass event and the
finite conditional expectation of exact mass there, totalized to zero on a null event.
Source: Böcker et al., §2. -/
theorem Molecule.peak_eq {Ω : Type*} [Fintype Ω] (A : Molecule Ω) (k : ℕ) :
    let s := univ.filter fun x => A.nominal x = A.base + k
    A.pattern.prob.coeff k = ∑ x ∈ s, A.weight x ∧
    A.pattern.mean k = (∑ x ∈ s, A.weight x * A.mass x) / (∑ x ∈ s, A.weight x) := by
  simp [pattern, Pattern.mean, coeff_atomPattern, nominal]

/-- On a rectangle of two positive-probability peaks, the conditional mean exact mass of the
independent union is the sum of the two conditional means (Böcker et al., §3.3, Theorem 1). -/
theorem Molecule.mean_on_peak_pair {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ]
    (A : Molecule Ω) (B : Molecule Ψ) (i j : ℕ)
    (hi : 0 < A.pattern.prob.coeff i) (hj : 0 < B.pattern.prob.coeff j) :
    let s := univ.filter fun x => A.nominal x = A.base + i
    let t := univ.filter fun y => B.nominal y = B.base + j
    (∑ z ∈ s ×ˢ t, (A.join B).weight z * (A.join B).mass z) /
        (∑ z ∈ s ×ˢ t, (A.join B).weight z) = A.pattern.mean i + B.pattern.mean j := by
  intro s t
  obtain ⟨ha, hma⟩ := A.peak_eq i
  obtain ⟨hb, hmb⟩ := B.peak_eq j
  change A.pattern.prob.coeff i = ∑ x ∈ s, A.weight x at ha
  change B.pattern.prob.coeff j = ∑ y ∈ t, B.weight y at hb
  rw [ha] at hi
  rw [hb] at hj
  have den : (∑ z ∈ s ×ˢ t, (A.join B).weight z) =
      (∑ x ∈ s, A.weight x) * ∑ y ∈ t, B.weight y := by rw [sum_product, sum_mul_sum]; rfl
  have num : (∑ z ∈ s ×ˢ t, (A.join B).weight z * (A.join B).mass z) =
      (∑ x ∈ s, A.weight x * A.mass x) * (∑ y ∈ t, B.weight y) +
      (∑ x ∈ s, A.weight x) * (∑ y ∈ t, B.weight y * B.mass y) := by
    rw [sum_product, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ => by dsimp [join]; ring
  rw [den, num, hma, hmb]
  change _ = (∑ x ∈ s, A.weight x * A.mass x) / (∑ x ∈ s, A.weight x) +
    (∑ y ∈ t, B.weight y * B.mass y) / (∑ y ∈ t, B.weight y)
  field_simp [hi.ne', hj.ne']

private theorem coeff_product (p q : ℝ[X]) (k : ℕ) :
    (p * q).coeff k = ∑ i ∈ range (k + 1), p.coeff i * q.coeff (k - i) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Fold two isotope patterns in probability and first-moment coordinates
(Böcker et al., §3.3, Theorem 1). -/
def Pattern.fold (P Q : Pattern) : Pattern where
  prob := P.prob * Q.prob
  moment := P.moment * Q.prob + P.prob * Q.moment
  nonneg k := by
    rw [coeff_product]
    exact sum_nonneg fun i _ => mul_nonneg (P.nonneg i) (Q.nonneg _)
  total := by simp [P.total, Q.total]
  nullMoment k h := by
    rw [coeff_product] at h
    have hz := (sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (P.nonneg i) (Q.nonneg _)).mp h
    rw [coeff_add, coeff_product, coeff_product, ← sum_add_distrib]
    refine sum_eq_zero fun i hi => ?_
    rcases mul_eq_zero.mp (hz i hi) with hp | hq
    · simp [hp, P.nullMoment i hp]
    · simp [hq, Q.nullMoment _ hq]

/-- The probability at shift `k` is the convolution of peak probabilities, and its mean is the
weighted average of the pairwise sums of means when that probability is positive.
Source: Böcker et al., §3.3, Theorem 1. -/
theorem Pattern.folding_recurrence (P Q : Pattern) (k : ℕ) :
    (P.fold Q).prob.coeff k = ∑ i ∈ range (k + 1), P.prob.coeff i * Q.prob.coeff (k - i) ∧
    (0 < (P.fold Q).prob.coeff k → (P.fold Q).mean k = (1 / (P.fold Q).prob.coeff k) *
      ∑ i ∈ range (k + 1),
        P.prob.coeff i * Q.prob.coeff (k - i) * (P.mean i + Q.mean (k - i))) := by
  refine ⟨coeff_product _ _ _, fun _ => ?_⟩
  change ((P.moment * Q.prob + P.prob * Q.moment).coeff k) / (P.fold Q).prob.coeff k = _
  rw [coeff_add, coeff_product, coeff_product, ← sum_add_distrib, div_eq_inv_mul, one_div]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← P.prob_mul_mean i, ← Q.prob_mul_mean (k - i)]
  ring

private theorem atomPattern_product {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ]
    (a : Ω → ℝ) (b : Ψ → ℝ) (d : Ω → ℕ) (e : Ψ → ℕ) :
    atomPattern univ (fun z : Ω × Ψ => a z.1 * b z.2) (fun z => d z.1 + e z.2) =
      atomPattern univ a d * atomPattern univ b e := by
  simp only [atomPattern, Fintype.sum_prod_type, sum_mul_sum, map_mul, pow_add]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- Projecting an independent product law onto its nominal peaks gives precisely the fold,
for both the probabilities and the first moments. Source: Böcker et al., §3.3, Theorem 1. -/
theorem Molecule.pattern_join {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ]
    (A : Molecule Ω) (B : Molecule Ψ) : (A.join B).pattern = A.pattern.fold B.pattern := by
  apply Pattern.ext
  · exact atomPattern_product _ _ _ _
  · let d := fun z : Ω × Ψ => A.shift z.1 + B.shift z.2
    change atomPattern univ (fun z : Ω × Ψ => _ * _ * (_ + _)) d = _
    calc _ = atomPattern univ (fun z : Ω × Ψ => A.weight z.1 * A.mass z.1 * B.weight z.2) d +
          atomPattern univ (fun z : Ω × Ψ => A.weight z.1 * (B.weight z.2 * B.mass z.2)) d := by
            simp only [atomPattern, ← sum_add_distrib]
            refine sum_congr rfl fun z _ => ?_
            rw [← add_mul, ← map_add]
            congr 2
            ring
      _ = _ := by
        dsimp only [d]
        rw [atomPattern_product (fun x => A.weight x * A.mass x) B.weight,
          atomPattern_product A.weight (fun y => B.weight y * B.mass y)]
        rfl

/-- The peak probability and conditional mean of the independent union obey both folding
recurrences of Böcker et al., §3.3, Theorem 1. -/
theorem Molecule.folding_recurrence {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ]
    (A : Molecule Ω) (B : Molecule Ψ) (k : ℕ) :
    (A.join B).pattern.prob.coeff k =
        ∑ i ∈ range (k + 1), A.pattern.prob.coeff i * B.pattern.prob.coeff (k - i) ∧
    (0 < (A.join B).pattern.prob.coeff k → (A.join B).pattern.mean k =
      (1 / (A.join B).pattern.prob.coeff k) * ∑ i ∈ range (k + 1),
        A.pattern.prob.coeff i * B.pattern.prob.coeff (k - i) *
          (A.pattern.mean i + B.pattern.mean (k - i))) := by
  rw [A.pattern_join B]
  exact A.pattern.folding_recurrence B.pattern k

/-- Folding isotope patterns is commutative (from Böcker et al., §3.3). -/
theorem Pattern.fold_comm (P Q : Pattern) : P.fold Q = Q.fold P := by
  apply Pattern.ext <;> dsimp [fold] <;> ring

/-- Folding isotope patterns is associative, including at missing peaks
(from Böcker et al., §3.3). -/
theorem Pattern.fold_assoc (P Q R : Pattern) : (P.fold Q).fold R = P.fold (Q.fold R) := by
  apply Pattern.ext <;> dsimp [fold] <;> ring

/-- The empty molecule has probability one at shift zero and zero exact mass
(empty-sum convention in Böcker et al., §2). -/
def Pattern.unit : Pattern where
  prob := 1
  moment := 0
  nonneg k := by rw [coeff_one]; split <;> simp
  total := by simp
  nullMoment := by simp

/-- The empty molecule is a two-sided identity for folding (from Böcker et al., §3.3). -/
theorem Pattern.fold_unit (P : Pattern) : P.fold .unit = P ∧ Pattern.unit.fold P = P := by
  have h : P.fold .unit = P := by apply Pattern.ext <;> simp [fold, unit]
  exact ⟨h, (fold_comm _ _).trans h⟩

/-- The pattern of `n` independent copies of an atom (Böcker et al., §3.3). -/
def Pattern.copies (P : Pattern) : ℕ → Pattern
  | 0 => .unit
  | n + 1 => (P.copies n).fold P

/-- Counts add when folding independent copies of one atom (Böcker et al., §3.3). -/
theorem Pattern.copies_add (P : Pattern) (m n : ℕ) :
    P.copies (m + n) = (P.copies m).fold (P.copies n) := by
  induction n with
  | zero => exact (fold_unit _).1.symm
  | succ n ih =>
    change (P.copies (m + n)).fold P = (P.copies m).fold ((P.copies n).fold P)
    rw [ih, fold_assoc]

/-- Doubling a count squares the pattern; an odd count folds in one more atom
(Böcker et al., §3.3). -/
theorem Pattern.copies_double (P : Pattern) (n : ℕ) :
    P.copies (2 * n) = (P.copies n).fold (P.copies n) ∧
    P.copies (2 * n + 1) = ((P.copies n).fold (P.copies n)).fold P := by
  simp [two_mul, copies, copies_add]

/-- Probabilities and totalized peak means determine a pattern (first-moment coordinates in
Böcker et al., §3.3). -/
theorem Pattern.eq_of_peaks {P Q : Pattern} (hp : ∀ k, P.prob.coeff k = Q.prob.coeff k)
    (hm : ∀ k, P.mean k = Q.mean k) : P = Q := by
  apply Pattern.ext
  · ext k
    exact hp k
  · ext k
    rw [← P.prob_mul_mean, ← Q.prob_mul_mean, hp, hm]

/-- A two-isotope atom with nominal shifts zero and one, light probability `p`, and
exact masses `x` and `y` (Böcker et al., §3.3). -/
def binaryAtom (N : ℕ) (p x y : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : Molecule (Fin 2) where
  base := N
  shift := Fin.val
  light := ⟨0, rfl⟩
  mass := ![x, y]
  weight := ![p, 1 - p]
  nonneg i := by fin_cases i <;> simp [hp, hp']
  total := by simp [Fin.sum_univ_two]

private theorem prob_copies (P : Pattern) (l : ℕ) : (P.copies l).prob = P.prob ^ l := by
  induction l with
  | zero => simp [Pattern.copies, Pattern.unit]
  | succ l ih => simp [Pattern.copies, Pattern.fold, pow_succ, ih]

/-- For `l` independent copies of a two-isotope atom the `k`th probability is binomial,
including the zero coefficients above `l`. Source: Böcker et al., §3.3. -/
theorem binary_copies_prob (N : ℕ) (p x y : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (l k : ℕ) :
    (((binaryAtom N p x y hp hp').pattern.copies l).prob.coeff k) =
      l.choose k * p ^ (l - k) * (1 - p) ^ k := by
  rw [prob_copies]
  simpa [binaryAtom, Molecule.pattern, atomPattern, Fin.sum_univ_two, twoIsotopePattern] using
    coeff_twoIsotopePattern_mul p (1 - p) (d := 1) one_pos l k

/-- Successive two-isotope peak probabilities obey the ratio update when the monoisotope
probability is positive. It also gives zero beyond the last peak. Source: Böcker et al., §3.3. -/
theorem binary_copies_ratio (N : ℕ) (p x y : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (l k : ℕ) :
    let r := ((binaryAtom N p x y hp.le hp').pattern.copies l).prob.coeff
    r (k + 1) = r k * ((l - k : ℕ) / (k + 1 : ℝ)) * ((1 - p) / p) := by
  dsimp only
  rw [binary_copies_prob, binary_copies_prob]
  by_cases h : k < l
  · have hc : l.choose (k + 1) * (k + 1) = l.choose k * (l - k) := Nat.choose_succ_right_eq l k
    have hc' : (l.choose (k + 1) : ℝ) = (l.choose k : ℝ) * (l - k : ℕ) / (k + 1 : ℝ) := by
      apply (eq_div_iff (by positivity)).2
      exact_mod_cast hc
    have he : p ^ (l - k) = p ^ (l - (k + 1)) * p := by
      rw [← pow_succ, show l - (k + 1) + 1 = l - k by omega]
    rw [hc', he, pow_succ (1 - p)]
    field_simp [hp.ne']
  · simp [Nat.choose_eq_zero_of_lt (show l < k + 1 by omega),
      Nat.sub_eq_zero_of_le (by omega : l ≤ k)]

/-- Starting at `p ^ l`, take `K` successive binomial ratio steps; return the next probability
and the first `K` probabilities in reverse order (Böcker et al., §3.3). -/
def ratioPrefix (l : ℕ) (p : ℝ) : ℕ → ℝ × List ℝ
  | 0 => (p ^ l, [])
  | k + 1 =>
    let prev := ratioPrefix l p k
    (prev.1 * ((l - k : ℕ) / (k + 1 : ℝ)) * ((1 - p) / p), prev.1 :: prev.2)

/-- With `p > 0`, `K` constant-work ratio updates after initialization give the first `K`
probabilities in reverse order, and the probability at `K` (Böcker et al., §3.3). -/
theorem ratioPrefix_correct (N : ℕ) (p x y : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (l K : ℕ) :
    let r := ((binaryAtom N p x y hp.le hp').pattern.copies l).prob.coeff
    ratioPrefix l p K = (r K, (List.range K).reverse.map r) := by
  dsimp only
  induction K with
  | zero => simp [ratioPrefix, binary_copies_prob]
  | succ k ih =>
    rw [ratioPrefix, ih, binary_copies_ratio N p x y hp hp' l k, List.range_succ]
    simp

/-- The first `K` peaks stored as (probability, unnormalized moment) pairs, without
renormalization. Source: Böcker et al., §3.3, truncated folding. -/
def Pattern.prefix (P : Pattern) (K : ℕ) : Vector (ℝ × ℝ) K :=
  Vector.ofFn fun k => (P.prob.coeff k, P.moment.coeff k)

/-- Read a truncated peak table, extending it by zero probability and zero first moment
outside its prefix (truncation convention for Böcker et al., §3.3). -/
def entry {K : ℕ} (v : Vector (ℝ × ℝ) K) (k : ℕ) : ℝ × ℝ :=
  if h : k < K then v[k] else (0, 0)

private theorem entry_prefix (P : Pattern) {k K : ℕ} (h : k < K) :
    entry (P.prefix K) k = (P.prob.coeff k, P.moment.coeff k) := by
  simp [entry, h, Pattern.prefix]

/-- Fold two truncated tables by accumulating the probability and first moment together
for each split of each retained index. Source: Böcker et al., §3.3, Theorem 1. -/
def foldPrefix {K : ℕ} (a b : Vector (ℝ × ℝ) K) : Vector (ℝ × ℝ) K :=
  Vector.ofFn fun k => ∑ i ∈ range (k.val + 1),
    let u := entry a i
    let v := entry b (k.val - i)
    (u.1 * v.1, u.2 * v.1 + u.1 * v.2)

/-- Folding the two `K`-peak prefixes gives exactly the prefix of the full fold, including
all first moments, without renormalization (Böcker et al., §3.3). -/
theorem foldPrefix_correct (P Q : Pattern) (K : ℕ) :
    foldPrefix (P.prefix K) (Q.prefix K) = (P.fold Q).prefix K := by
  ext j hj : 1
  simp only [foldPrefix, Pattern.prefix, Vector.getElem_ofFn]
  change (∑ i ∈ range (j + 1),
    ((entry (P.prefix K) i).1 * (entry (Q.prefix K) (j - i)).1,
     (entry (P.prefix K) i).2 * (entry (Q.prefix K) (j - i)).1 +
       (entry (P.prefix K) i).1 * (entry (Q.prefix K) (j - i)).2)) = _
  have h := sum_congr (s₁ := range (j + 1)) rfl fun i hi => by
    have hi' := mem_range.mp hi
    have h₁ := entry_prefix P (by omega : i < K)
    have h₂ := entry_prefix Q (by omega : j - i < K)
    exact congrArg₂ (fun u v : ℝ × ℝ => (u.1 * v.1, u.2 * v.1 + u.1 * v.2)) h₁ h₂
  rw [h]
  change _ = ((P.prob * Q.prob).coeff j, (P.moment * Q.prob + P.prob * Q.moment).coeff j)
  apply Prod.ext
  · change (AddMonoidHom.fst ℝ ℝ) _ = _
    rw [map_sum, coeff_product]
    rfl
  · change (AddMonoidHom.snd ℝ ℝ) _ = (P.moment * Q.prob + P.prob * Q.moment).coeff j
    rw [map_sum, coeff_add, coeff_product, coeff_product, ← sum_add_distrib]
    rfl

/-- The number of coefficient splits visited by one `K`-peak fold. Each contributes to both
coordinates in constant arithmetic work. Source: Böcker et al., §3.3. -/
def prefixWork (K : ℕ) : ℕ := ∑ k ∈ range K, (range (k + 1)).card

/-- One fold over the first `K` peaks visits at most `K²` coefficient pairs, for probability
and mass combined (Böcker et al., §3.3). -/
theorem prefixWork_le (K : ℕ) : prefixWork K ≤ K ^ 2 := by
  calc prefixWork K ≤ ∑ _ ∈ range K, K := by
        exact sum_le_sum fun k hk => by simpa using mem_range.mp hk
    _ = K ^ 2 := by simp [sq]

/-- Binary powering with an explicit count of calls to the binary operation; one square and
at most one extra multiplication per digit (Böcker et al., §3.3). -/
def squareAndMultiply {α : Type*} (op : α → α → α) (u a : α) (n : ℕ) : α × ℕ :=
  if h : n = 0 then (u, 0) else
    let half := squareAndMultiply op u a (n / 2)
    let square := op half.1 half.1
    if n % 2 = 0 then (square, half.2 + 1) else (op square a, half.2 + 2)
termination_by n
decreasing_by omega

/-- Square-and-multiply using only truncated folds returns the first `K` peaks of `n`
independent copies, with their first moments (Böcker et al., §3.3). -/
theorem squareAndMultiply_correct (P : Pattern) (K n : ℕ) :
    (squareAndMultiply foldPrefix (Pattern.unit.prefix K) (P.prefix K) n).1 =
      (P.copies n).prefix K := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [squareAndMultiply]
    split_ifs with hz he
    · subst n; rfl
    · simp only [ih (n / 2) (by omega), foldPrefix_correct, ← (P.copies_double _).1]
      rw [show 2 * (n / 2) = n by omega]
    · simp only [ih (n / 2) (by omega), foldPrefix_correct, ← (P.copies_double _).2]
      rw [show 2 * (n / 2) + 1 = n by omega]

private theorem binary_calls_le {α : Type*} (op : α → α → α) (u a : α) (n : ℕ) :
    (squareAndMultiply op u a n).2 ≤ 2 * (n.log2 + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp [squareAndMultiply]
    · norm_num [squareAndMultiply]
    · have ht := ih ((n + 2) / 2) (by omega)
      have hl : (n + 2).log2 = ((n + 2) / 2).log2 + 1 := by
        rw [Nat.log2_def]
        simp
      change (squareAndMultiply op u a (n + 2)).2 ≤ 2 * ((n + 2).log2 + 1)
      rw [hl, squareAndMultiply, dite_eq_right (by omega : n + 2 ≠ 0)]
      split <;> dsimp only <;> omega

/-- For `n` copies, square-and-multiply visits at most `2 (⌊log₂ n⌋ + 1) K²` coefficient
pairs for both coordinates combined, with `log₂ 0 = 0` (Böcker et al., §3.3). -/
theorem squareAndMultiply_work (P : Pattern) (K n : ℕ) :
    (squareAndMultiply foldPrefix (Pattern.unit.prefix K) (P.prefix K) n).2 * prefixWork K ≤
      2 * (n.log2 + 1) * K ^ 2 :=
  Nat.mul_le_mul (binary_calls_le _ _ _ _) (prefixWork_le K)

/-- Fold a list of per-element patterns with their multiplicities already accounted for;
the empty list represents the empty molecule (Böcker et al., §3.3). -/
def assemble (groups : List Pattern) : Pattern := groups.foldr Pattern.fold Pattern.unit

/-- A molecule with its own finite outcome type, for products of distinct element groups
(Böcker et al., §3.3). -/
structure GroupLaw where
  /-- The elementary outcomes of this group. -/
  Outcome : Type
  /-- The outcome type is finite. -/
  [finite : Fintype Outcome]
  /-- The joint law of the two masses on these outcomes. -/
  law : Molecule Outcome

attribute [instance] GroupLaw.finite

/-- The product law over a list of independent groups, adding nominal and exact masses.
The empty product is the deterministic zero-mass outcome. Source: Böcker et al., §§2, 3.3. -/
def independentGroups : List GroupLaw → GroupLaw
  | [] => ⟨Unit, ⟨0, fun _ => 0, ⟨(), rfl⟩, fun _ => 0, fun _ => 1,
      fun _ => zero_le_one, by simp⟩⟩
  | g :: gs =>
    let rest := independentGroups gs
    ⟨g.Outcome × rest.Outcome, g.law.join rest.law⟩

/-- The pattern computed from the product law of independently sampled element groups equals
the fold of their individual patterns (Böcker et al., §3.3). -/
theorem independentGroups_pattern (groups : List GroupLaw) :
    (independentGroups groups).law.pattern = assemble (groups.map fun g => g.law.pattern) := by
  induction groups with
  | nil =>
    apply Pattern.ext
    · change atomPattern (univ : Finset Unit) (fun _ => (1 : ℝ)) (fun _ => 0) = 1
      simp [atomPattern]
    · change atomPattern (univ : Finset Unit) (fun _ => (1 : ℝ) * 0) (fun _ => 0) = 0
      simp [atomPattern]
  | cons g gs ih =>
    change (g.law.join (independentGroups gs).law).pattern =
      g.law.pattern.fold (assemble (gs.map fun h => h.law.pattern))
    rw [Molecule.pattern_join, ih]

/-- Independent sampling of `n` identical atoms has the pattern given by iterated folding
(Böcker et al., §3.3). -/
theorem independentGroups_replicate (g : GroupLaw) (n : ℕ) :
    (independentGroups (List.replicate n g)).law.pattern = g.law.pattern.copies n := by
  rw [independentGroups_pattern]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change g.law.pattern.fold (assemble ((List.replicate n g).map _)) =
      (g.law.pattern.copies n).fold g.law.pattern
    rw [ih, Pattern.fold_comm]

/-- Folding the per-element prefix tables yields exactly the prefix of the assembled
molecular pattern (Böcker et al., §3.3). -/
theorem assemble_prefix (groups : List Pattern) (K : ℕ) :
    (groups.map (Pattern.prefix · K)).foldr foldPrefix (Pattern.unit.prefix K) =
      (assemble groups).prefix K := by
  induction groups with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.foldr_cons, ih, foldPrefix_correct]
    rfl

/-- The list fold of `n` per-element tables visits at most `n K²` coefficient pairs,
computing both probabilities and first moments (Böcker et al., §3.3). -/
theorem assemble_work (groups : List Pattern) (K : ℕ) :
    groups.length * prefixWork K ≤ groups.length * K ^ 2 :=
  Nat.mul_le_mul_left _ (prefixWork_le K)

end

end Domains.Biology.Bioinformatics.IsotopePeakFolding
