/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.Probability.ProbabilityMassFunction.MapBind
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clone-size-indexed progenitor counts and an exact Luria–Delbrück law

A progenitor cell divides into two progenitors (PP), a progenitor and a differentiated cell (PD)
or two differentiated cells (DD) with probabilities `a`, `b`, `c`, where `a, b, c ≥ 0` and
`a + b + c = 1`; differentiated cells never divide. Indexed by the clone size `n` (each division
adds one cell), the number of progenitors is a lattice walk with up, flat and down steps of
probabilities `a`, `b`, `c`, started at one progenitor and stopped at `0`. `P_{n,k}` is the
probability that the clone has `k` progenitors when it has `n` cells.

In a growing clone started from one non-mutant cell, a uniformly chosen cell divides. A mutant
gives two mutants, and a non-mutant gives a mutant daughter with probability `μ₁` (otherwise two
non-mutants, with probability `μ₀ = 1 - μ₁`). `p^{(k)}_m` is the probability of `m` mutants
among `k` cells.

## Main definitions

* `DivisionProbs`: the probabilities `a`, `b`, `c`.
* `DivisionProbs.cloneLaw`: the clone state after `j` divisions, a probability mass function on
  `Option ℕ` (`some k` for `j + 1` cells with `k` progenitors, `none` for a stopped clone).
* `DivisionProbs.progenitorProb n k = P_{n,k}`.
* `ballotDiff m i = binom(m, i) - binom(m, i - 1)`.
* `mutantLaw`, `mutantProb k m = p^{(k)}_m` and `mutantMean k = E^{(k)}_1`.

## Main results

For progenitor division probabilities `a, b, c ≥ 0` with `a + b + c = 1`:

* `progenitorProb_eq_sum`: for `k ≥ 1`, `P_{n,k}` is a ballot-weighted sum of path weights;
* `progenitorProb_zero_eq_sum`: `P_{n,0}` is a weighted Motzkin number;
* `hasSum_absorption_genFun`: for `a > 0` and `0 ≤ t < 1`,
  `G(t) = ∑_n P_{n,0} t^n = (1 - bt - √((bt - 1)^2 - 4act^2)) / (2a)`;
* `hasSum_bivariate_genFun`: for `a > 0`, `0 ≤ t < 1`, `|x| ≤ 1` and
  `x - tc - tbx - tax^2 ≠ 0`, the closed form of `F(x,t) = ∑_{n,k} P_{n,k} x^k t^n`;
* `hasSum_absorption_prob`: for `a > 0`, `G(1) = ∑_n P_{n,0} = min a c / a`;
* `progenitorProb_zero_of_a_eq_zero`, `hasSum_absorption_genFun_of_a_eq_zero` and
  `hasSum_absorption_prob_of_a_eq_zero`: for `a = 0`, `P_{n,0} = b^{n-2} c` when `n ≥ 2`,
  `G(t) = ct^2 / (1 - bt)` when `|bt| < 1`, and `G(1) = 1` when `c > 0`;
* `hasSum_absorption_prob_of_b_eq_one`: for `b = 1`, `G(1) = 0`.

For a mutation probability `μ₁ ∈ [0, 1]`:

* `mutantProb_one`, `mutantProb_eq` and `mutantProb_zero_eq`: `p^{(1)}_0 = 1`, and the exact
  Luria–Delbrück recursion for clone sizes `k ≥ 2`;
* `mutantMean_eq`: `E^{(k)}_1 = μ₁ ∑_{u=1}^{k-1} ∏_{r=k-u+1}^{k-1} (1 + μ₀ / r)`.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Section 2 (Theorems 2.1 and 2.2, Corollaries 2.1
and 2.2) and Section 3 (Theorems 3.1 and 3.3), with the numbering of the preprint.
-/

@[expose] public section

open Finset Filter Topology
open scoped ENNReal NNReal

namespace Domains.Biology.CancerGenomics.CloneSizeIndexed

/-- **Progenitor division probabilities.** A progenitor cell divides into two progenitors (PP)
with probability `a`, into a progenitor and a differentiated cell (PD) with probability `b`, and
into two differentiated cells (DD) with probability `c`, where `a, b, c ≥ 0` and `a + b + c = 1`.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Section 2. -/
structure DivisionProbs where
  /-- The probability `a` of a PP division. -/
  a : ℝ
  /-- The probability `b` of a PD division. -/
  b : ℝ
  /-- The probability `c` of a DD division. -/
  c : ℝ
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b
  c_nonneg : 0 ≤ c
  add_add_eq_one : a + b + c = 1

namespace DivisionProbs

variable (D : DivisionProbs)

/-- **Mass function of one division.** For a clone with `k + 1` progenitors, `divisionMass k`
puts mass `a` on the state `some (k + 2)`, mass `b` on `some (k + 1)` and mass `c` on `some k`,
and mass `0` on every other state.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Section 2. -/
noncomputable def divisionMass (k : ℕ) (x : Option ℕ) : ℝ≥0∞ :=
  (if x = some (k + 2) then ENNReal.ofReal D.a else 0) +
    (if x = some (k + 1) then ENNReal.ofReal D.b else 0) +
      (if x = some k then ENNReal.ofReal D.c else 0)

/-- **One division of a clone.** `divisionStep k` is the probability mass function
`divisionMass k` on the states `some (k + 2)`, `some (k + 1)` and `some k`.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Section 2. -/
noncomputable def divisionStep (k : ℕ) : PMF (Option ℕ) :=
  PMF.ofFinset (D.divisionMass k) {some (k + 2), some (k + 1), some k}
    (by
      have h : ENNReal.ofReal D.a + ENNReal.ofReal D.b + ENNReal.ofReal D.c = 1 := by
        rw [← ENNReal.ofReal_add D.a_nonneg D.b_nonneg,
          ← ENNReal.ofReal_add (add_nonneg D.a_nonneg D.b_nonneg) D.c_nonneg,
          D.add_add_eq_one, ENNReal.ofReal_one]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      simp only [divisionMass, ↓reduceIte, Option.some.injEq, Nat.add_left_cancel_iff,
        OfNat.ofNat_ne_one, add_zero, Nat.add_eq_left, OfNat.ofNat_ne_zero, OfNat.one_ne_ofNat,
        zero_add, one_ne_zero, Nat.left_eq_add]
      rw [← h]
      ring)
    (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [divisionMass, hx.1, hx.2.1, hx.2.2])

/-- **Clone step.** A clone in state `some (k + 1)` (it has `k + 1` progenitors) moves by
`divisionStep k`. A clone in state `some 0` (fully differentiated, so it no longer grows) or in
state `none` moves to `none`.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Section 2. -/
noncomputable def cloneStep (D : DivisionProbs) : Option ℕ → PMF (Option ℕ)
  | some (k + 1) => D.divisionStep k
  | _ => PMF.pure none

/-- **Clone state after `j` divisions.** `cloneLaw 0` is the point mass at `some 1` (one
progenitor) and `cloneLaw (j + 1) = (cloneLaw j).bind cloneStep`. The state `some k` records a
clone of `j + 1` cells with `k` progenitors, and the state `none` records a clone that stopped
with fewer than `j + 1` cells.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Section 2. -/
noncomputable def cloneLaw (D : DivisionProbs) : ℕ → PMF (Option ℕ)
  | 0 => PMF.pure (some 1)
  | j + 1 => (cloneLaw D j).bind D.cloneStep

/-- **Progenitor counts indexed by clone size.** `progenitorProb (n + 1) k` is the mass of the
state `some k` under `cloneLaw n`, as a real number; it encodes the probability `P_{n+1,k}` that
the clone has `k` progenitors when it has `n + 1` cells. The value at `n = 0` is `0`.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Section 2. -/
noncomputable def progenitorProb (D : DivisionProbs) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, k => (D.cloneLaw n (some k)).toReal

end DivisionProbs

/-- **Ballot difference.** `ballotDiff m i = binom(m, i) - binom(m, i - 1)` as a real number,
with the convention `binom(m, -1) = 0`, so `ballotDiff m 0 = 1`.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Theorem 2.1. -/
noncomputable def ballotDiff (m i : ℕ) : ℝ :=
  (m.choose i : ℝ) - if i = 0 then 0 else (m.choose (i - 1) : ℝ)

private theorem toReal_bind_eq_sum {α β : Type*} (p : PMF α) (g : α → PMF β) (b : β)
    (S : Finset α) (h : ∀ a ∉ S, g a b = 0) :
    ((p.bind g) b).toReal = ∑ a ∈ S, (p a).toReal * (g a b).toReal := by
  rw [PMF.bind_apply, tsum_eq_sum (s := S) (fun a ha => by simp [h a ha]),
    ENNReal.toReal_sum (fun a _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp_rw [ENNReal.toReal_mul]

namespace DivisionProbs

variable (D : DivisionProbs)

private theorem cloneStep_some_succ (k : ℕ) (x : Option ℕ) :
    D.cloneStep (some (k + 1)) x = D.divisionMass k x := by
  simp [cloneStep, divisionStep, PMF.ofFinset_apply]

private theorem progenitorProb_nonneg (n k : ℕ) : 0 ≤ D.progenitorProb n k := by
  rcases n with _ | n
  · simp [progenitorProb]
  · exact ENNReal.toReal_nonneg

private theorem progenitorProb_one (k : ℕ) :
    D.progenitorProb 1 k = if k = 1 then 1 else 0 := by
  simp only [progenitorProb, cloneLaw, PMF.pure_apply, Option.some.injEq]
  split_ifs <;> simp

private theorem progenitorProb_succ_succ (j m : ℕ) :
    D.progenitorProb (j + 1 + 1) (m + 1) =
      (if m = 0 then 0 else D.a * D.progenitorProb (j + 1) m) +
        D.b * D.progenitorProb (j + 1) (m + 1) + D.c * D.progenitorProb (j + 1) (m + 1 + 1) := by
  change (D.cloneLaw (j + 1) (some (m + 1))).toReal = _
  rw [cloneLaw.eq_2, toReal_bind_eq_sum _ _ _ {some m, some (m + 1), some (m + 2)}]
  · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    rw [cloneStep_some_succ, cloneStep_some_succ]
    rcases m with _ | m
    · simp [cloneStep, divisionMass, progenitorProb, D.b_nonneg, D.c_nonneg]
      ring
    · rw [cloneStep_some_succ]
      simp [divisionMass, progenitorProb, D.a_nonneg, D.b_nonneg, D.c_nonneg,
        show m + 2 ≠ m by omega]
      ring
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rcases x with _ | _ | k
    · simp [cloneStep]
    · simp [cloneStep]
    · rw [cloneStep_some_succ]
      have h1 : ¬m + 1 = k + 2 := fun h => hx.1 (by congr 1; omega)
      have h2 : ¬m + 1 = k + 1 := fun h => hx.2.1 (by congr 1; omega)
      have h3 : ¬m + 1 = k := fun h => hx.2.2 (by congr 1; omega)
      simp only [divisionMass, Option.some.injEq, h1, h2, h3, ↓reduceIte, add_zero]

private theorem progenitorProb_succ_zero (j : ℕ) :
    D.progenitorProb (j + 1 + 1) 0 = D.c * D.progenitorProb (j + 1) 1 := by
  change (D.cloneLaw (j + 1) (some 0)).toReal = _
  rw [cloneLaw.eq_2, toReal_bind_eq_sum _ _ _ {some 1}]
  · rw [Finset.sum_singleton, cloneStep_some_succ]
    simp [divisionMass, progenitorProb, D.c_nonneg]
    ring
  · intro x hx
    simp only [Finset.mem_singleton] at hx
    rcases x with _ | _ | k
    · simp [cloneStep]
    · simp [cloneStep]
    · rw [cloneStep_some_succ]
      have h1 : ¬0 = k + 2 := by omega
      have h2 : ¬0 = k + 1 := by omega
      have h3 : ¬0 = k := fun h => hx (by rw [← h])
      simp only [divisionMass, Option.some.injEq, h1, h2, h3, ↓reduceIte, add_zero]

private theorem progenitorProb_zero_one : D.progenitorProb 1 0 = 0 := by
  simp [progenitorProb_one]

/-- The weighted path term of the closed form, in division-count indexing. -/
private noncomputable def term (j κ i : ℕ) : ℝ :=
  (j.choose (κ + 2 * i) : ℝ) * ballotDiff (κ + 2 * i) i * D.a ^ (κ + i) *
    D.b ^ (j - (κ + 2 * i)) * D.c ^ i

private theorem term_eq_zero {j κ i : ℕ} (h : j < κ + 2 * i) : D.term j κ i = 0 := by
  simp [term, Nat.choose_eq_zero_of_lt h]

private theorem sum_term_eq {j κ M : ℕ} (hM : j + 1 ≤ M) :
    ∑ i ∈ range M, D.term j κ i = ∑ i ∈ range (j + 1), D.term j κ i := by
  symm
  refine Finset.sum_subset (Finset.range_subset_range.2 hM) fun i _ hi => ?_
  simp only [Finset.mem_range, not_lt] at hi
  exact D.term_eq_zero (by omega)

private theorem ballotDiff_succ (L i : ℕ) :
    ballotDiff (L + 1) i = ballotDiff L i + if i = 0 then 0 else ballotDiff L (i - 1) := by
  rcases i with _ | i
  · simp [ballotDiff]
  · rcases i with _ | i
    · simp [ballotDiff, Nat.choose_succ_succ']
    · simp only [ballotDiff, Nat.choose_succ_succ', Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, add_tsub_cancel_right]
      push_cast
      ring

private theorem ballotDiff_odd (i : ℕ) : ballotDiff (2 * i + 1) (i + 1) = 0 := by
  simp [ballotDiff, Nat.choose_symm_half]

private theorem choose_mul_pow_sub (j L : ℕ) :
    (j.choose (L + 1) : ℝ) * D.b ^ (j - L) =
      D.b * ((j.choose (L + 1) : ℝ) * D.b ^ (j - (L + 1))) := by
  by_cases h : L + 1 ≤ j
  · rw [show j - L = (j - (L + 1)) + 1 by omega, pow_succ]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

private theorem ballotDiff_zero (L : ℕ) : ballotDiff L 0 = 1 := by
  simp [ballotDiff]

private theorem choose_succ_cast (j L : ℕ) :
    ((j + 1).choose (L + 1) : ℝ) = j.choose L + j.choose (L + 1) := by
  rw [Nat.choose_succ_succ']
  push_cast
  ring

private theorem ballotDiff_succ_succ (L i : ℕ) :
    ballotDiff (L + 1) (i + 1) = ballotDiff L (i + 1) + ballotDiff L i := by
  rw [ballotDiff_succ]
  simp

private theorem term_succ (j κ i : ℕ) :
    D.term (j + 1) κ i = D.b * D.term j κ i + (if κ = 0 then 0 else D.a * D.term j (κ - 1) i) +
      (if i = 0 then 0 else D.c * D.term j (κ + 1) (i - 1)) := by
  rcases κ with _ | κ <;> rcases i with _ | i
  · simp [term, ballotDiff, pow_succ]
    ring
  · have hL0 : 2 * (i + 1) = 2 * i + 1 + 1 := by ring
    have hL1 : 1 + 2 * i = 2 * i + 1 := by ring
    have hE : j + 1 - (2 * i + 1 + 1) = j - (2 * i + 1) := by omega
    have hb := D.choose_mul_pow_sub j (2 * i + 1)
    simp only [term, zero_add, hL0, hL1, hE, ↓reduceIte, Nat.succ_ne_zero,
      add_tsub_cancel_right]
    rw [choose_succ_cast, ballotDiff_succ_succ (2 * i + 1) i, ballotDiff_odd]
    linear_combination (ballotDiff (2 * i + 1) i * D.a ^ (i + 1) * D.c ^ (i + 1)) * hb
  · have hE : j + 1 - (κ + 1) = j - κ := by omega
    have hb := D.choose_mul_pow_sub j κ
    simp only [term, mul_zero, add_zero, hE, choose_succ_cast, ballotDiff_zero, ↓reduceIte,
      Nat.succ_ne_zero, add_tsub_cancel_right, pow_zero]
    linear_combination (D.a ^ (κ + 1)) * hb
  · have hL1 : κ + 1 + 2 * (i + 1) = κ + 2 * (i + 1) + 1 := by ring
    have hL2 : κ + 1 + 1 + 2 * i = κ + 2 * (i + 1) := by ring
    have hE : j + 1 - (κ + 2 * (i + 1) + 1) = j - (κ + 2 * (i + 1)) := by omega
    have hb := D.choose_mul_pow_sub j (κ + 2 * (i + 1))
    simp only [term, hL1, hL2, hE, choose_succ_cast, ballotDiff_succ_succ, ↓reduceIte,
      Nat.succ_ne_zero, add_tsub_cancel_right]
    linear_combination ((ballotDiff (κ + 2 * (i + 1)) (i + 1) + ballotDiff (κ + 2 * (i + 1)) i) *
      D.a ^ (κ + 1 + (i + 1)) * D.c ^ (i + 1)) * hb

private theorem progenitorProb_succ_eq (j κ : ℕ) :
    D.progenitorProb (j + 1) (κ + 1) = ∑ i ∈ range (j + 1), D.term j κ i := by
  induction j generalizing κ with
  | zero =>
    rcases κ with _ | κ
    · simp [progenitorProb_one, term, ballotDiff]
    · simp [progenitorProb_one, term]
  | succ j ih =>
    have hb : ∑ x ∈ range (j + 2), D.b * D.term j κ x =
        D.b * ∑ i ∈ range (j + 1), D.term j κ i := by
      rw [← Finset.mul_sum, D.sum_term_eq (by omega)]
    have ha : ∑ x ∈ range (j + 2), (if κ = 0 then 0 else D.a * D.term j (κ - 1) x) =
        if κ = 0 then 0 else D.a * ∑ i ∈ range (j + 1), D.term j (κ - 1) i := by
      split_ifs
      · simp
      · rw [← Finset.mul_sum, D.sum_term_eq (by omega)]
    have hc : ∑ x ∈ range (j + 2), (if x = 0 then 0 else D.c * D.term j (κ + 1) (x - 1)) =
        D.c * ∑ i ∈ range (j + 1), D.term j (κ + 1) i := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp
    rw [progenitorProb_succ_succ, Finset.sum_congr rfl fun i _ => D.term_succ j κ i,
      Finset.sum_add_distrib, Finset.sum_add_distrib, hb, ha, hc, ← ih κ, ← ih (κ + 1)]
    rcases κ with _ | κ
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, add_tsub_cancel_right]
      rw [← ih κ]
      ring

/-- **Clone-size-indexed progenitor counts (Theorem 2.1 of Roshan, Jones and Greenman).** For
progenitor division probabilities `a, b, c ≥ 0` with `a + b + c = 1`, every clone size `n` and
every progenitor count `k ≥ 1`, `P_{n,k}` is the sum over `0 ≤ i ≤ ⌊(n-k)/2⌋` of
`binom(n-1, k+2i-1) (binom(k+2i-1, i) - binom(k+2i-1, i-1)) a^{k+i-1} b^{n-k-2i} c^i`.
The index set is written `range ((n + 2 - k) / 2)`, which is empty when `n < k`, and
`binom(m, -1) = 0`.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Theorem 2.1. -/
theorem progenitorProb_eq_sum {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    D.progenitorProb n k = ∑ i ∈ range ((n + 2 - k) / 2),
      ((n - 1).choose (k + 2 * i - 1) : ℝ) * ballotDiff (k + 2 * i - 1) i *
        D.a ^ (k + i - 1) * D.b ^ (n - k - 2 * i) * D.c ^ i := by
  obtain ⟨κ, rfl⟩ : ∃ κ, k = κ + 1 := ⟨k - 1, by omega⟩
  rcases n with _ | j
  · rw [show (0 + 2 - (κ + 1)) / 2 = 0 by omega]
    simp [progenitorProb]
  · rw [D.progenitorProb_succ_eq]
    have hterm : ∀ i, ((j + 1 - 1).choose (κ + 1 + 2 * i - 1) : ℝ) *
        ballotDiff (κ + 1 + 2 * i - 1) i * D.a ^ (κ + 1 + i - 1) *
          D.b ^ (j + 1 - (κ + 1) - 2 * i) * D.c ^ i = D.term j κ i := by
      intro i
      rw [show j + 1 - 1 = j by omega, show κ + 1 + 2 * i - 1 = κ + 2 * i by omega,
        show κ + 1 + i - 1 = κ + i by omega,
        show j + 1 - (κ + 1) - 2 * i = j - (κ + 2 * i) by omega]
      rfl
    simp_rw [hterm]
    refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi => ?_).symm
    simp only [Finset.mem_range, not_lt] at hi
    exact D.term_eq_zero (by omega)

/-- **Fully differentiated clones (Corollary 2.1 of Roshan, Jones and Greenman).** For
progenitor division probabilities `a, b, c ≥ 0` with `a + b + c = 1` and every clone size `n`,
the probability `P_{n,0}` that a clone of size `n` is fully differentiated is the weighted
Motzkin number given by the sum over `0 ≤ i ≤ ⌊(n-2)/2⌋` of
`binom(n-2, 2i) (binom(2i, i) - binom(2i, i-1)) a^i b^{n-2-2i} c^{i+1}`. The index set is
written `range (n / 2)`, which is empty for `n ≤ 1`, and `binom(m, -1) = 0`.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Corollary 2.1. -/
theorem progenitorProb_zero_eq_sum (n : ℕ) :
    D.progenitorProb n 0 = ∑ i ∈ range (n / 2),
      ((n - 2).choose (2 * i) : ℝ) * ballotDiff (2 * i) i * D.a ^ i * D.b ^ (n - 2 - 2 * i) *
        D.c ^ (i + 1) := by
  rcases n with _ | _ | j
  · simp [progenitorProb]
  · simp [progenitorProb_zero_one]
  · rw [D.progenitorProb_succ_zero, D.progenitorProb_succ_eq, Finset.mul_sum]
    have hterm : ∀ i, D.c * D.term j 0 i = ((j + 2 - 2).choose (2 * i) : ℝ) *
        ballotDiff (2 * i) i * D.a ^ i * D.b ^ (j + 2 - 2 - 2 * i) * D.c ^ (i + 1) := by
      intro i
      simp only [term, zero_add, show j + 2 - 2 = j by omega, pow_succ]
      ring
    simp_rw [hterm]
    refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi => ?_).symm
    simp only [Finset.mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-! ### Generating functions -/

/-- Weighted progenitor mass `∑_{k ≥ 1} P_{j+1,k} x^k` of a clone of `j + 1` cells. -/
private noncomputable def aliveSum (j : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (j + 1), D.progenitorProb (j + 1) (k + 1) * x ^ (k + 1)

private theorem progenitorProb_eq_zero_of_lt {j k : ℕ} (h : j + 1 < k) :
    D.progenitorProb (j + 1) k = 0 := by
  induction j generalizing k with
  | zero =>
    rw [progenitorProb_one]
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    omega
  | succ j ih =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [progenitorProb_succ_succ, ih (k := m + 1) (by omega), ih (k := m + 1 + 1) (by omega)]
    split_ifs
    · simp
    · rw [ih (k := m) (by omega)]
      simp

private theorem progenitorProb_zero_zero : D.progenitorProb 0 0 = 0 := rfl

private theorem sum_range_eq_aliveSum (j : ℕ) (x : ℝ) {M : ℕ} (hM : j + 1 ≤ M) :
    ∑ k ∈ range M, D.progenitorProb (j + 1) (k + 1) * x ^ (k + 1) = D.aliveSum j x := by
  refine (Finset.sum_subset (Finset.range_subset_range.2 hM) fun k _ hk => ?_).symm
  simp only [Finset.mem_range, not_lt] at hk
  rw [D.progenitorProb_eq_zero_of_lt (by omega), zero_mul]

private theorem aliveSum_succ (j : ℕ) (x : ℝ) :
    x * (D.aliveSum (j + 1) x + D.progenitorProb (j + 1 + 1) 0) =
      (D.a * x ^ 2 + D.b * x + D.c) * D.aliveSum j x := by
  have h2 := D.sum_range_eq_aliveSum j x (M := j + 2) (by omega)
  have h3 := D.sum_range_eq_aliveSum j x (M := j + 3) (by omega)
  rw [Finset.sum_range_succ'] at h3
  simp only [zero_add, pow_one] at h3
  have hL : D.aliveSum (j + 1) x = ∑ k ∈ range (j + 2),
      ((if k = 0 then 0 else D.a * D.progenitorProb (j + 1) k) * x ^ (k + 1) +
        D.b * (D.progenitorProb (j + 1) (k + 1) * x ^ (k + 1)) +
        D.c * D.progenitorProb (j + 1) (k + 1 + 1) * x ^ (k + 1)) := by
    unfold aliveSum
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [progenitorProb_succ_succ]
    ring
  have hA : ∑ k ∈ range (j + 2),
      (if k = 0 then 0 else D.a * D.progenitorProb (j + 1) k) * x ^ (k + 1) =
        D.a * x * D.aliveSum j x := by
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_mul, add_zero, aliveSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hC : x * ∑ k ∈ range (j + 2),
      D.c * D.progenitorProb (j + 1) (k + 1 + 1) * x ^ (k + 1) =
        D.c * ∑ k ∈ range (j + 2), D.progenitorProb (j + 1) (k + 1 + 1) * x ^ (k + 1 + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hL, Finset.sum_add_distrib, Finset.sum_add_distrib, hA, ← Finset.mul_sum, h2,
    progenitorProb_succ_zero]
  linear_combination hC + D.c * h3

private theorem aliveSum_one_add (j : ℕ) :
    D.aliveSum j 1 + ∑ i ∈ range (j + 1), D.progenitorProb (i + 1) 0 = 1 := by
  induction j with
  | zero => simp [aliveSum, progenitorProb_one]
  | succ j ih =>
    have h := D.aliveSum_succ j 1
    rw [Finset.sum_range_succ]
    simp only [one_pow, mul_one, one_mul, D.add_add_eq_one] at h
    linarith

private theorem aliveSum_nonneg (j : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ D.aliveSum j x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (D.progenitorProb_nonneg _ _) (pow_nonneg hx _)

private theorem sum_absorption_le (j : ℕ) :
    ∑ i ∈ range (j + 1), D.progenitorProb (i + 1) 0 ≤ 1 := by
  have h1 := D.aliveSum_one_add j
  have h2 := D.aliveSum_nonneg j zero_le_one
  linarith

private theorem abs_aliveSum_le (j : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |D.aliveSum j x| ≤ 1 := by
  calc |D.aliveSum j x|
      ≤ ∑ k ∈ range (j + 1), |D.progenitorProb (j + 1) (k + 1) * x ^ (k + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (j + 1), D.progenitorProb (j + 1) (k + 1) * 1 ^ (k + 1) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_of_nonneg (D.progenitorProb_nonneg _ _), abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx _)
          (D.progenitorProb_nonneg _ _)
    _ = D.aliveSum j 1 := rfl
    _ ≤ 1 := by
        have h1 := D.aliveSum_one_add j
        have h2 : 0 ≤ ∑ i ∈ range (j + 1), D.progenitorProb (i + 1) 0 :=
          Finset.sum_nonneg fun _ _ => D.progenitorProb_nonneg _ _
        linarith

private theorem absorption_term_eq_zero {t : ℝ} (h : D.c * t = 0) (n : ℕ) :
    D.progenitorProb n 0 * t ^ n = 0 := by
  rcases n with _ | _ | j
  · simp [progenitorProb_zero_zero]
  · simp [progenitorProb_zero_one]
  · rw [progenitorProb_succ_zero, pow_succ]
    linear_combination (D.progenitorProb (j + 1) 1 * t ^ (j + 1)) * h

/-- **Generating function of fully differentiated clones (Corollary 2.2 of Roshan, Jones and
Greenman).** For progenitor division probabilities `a, b, c ≥ 0` with `a + b + c = 1` and
`a > 0`, and for `0 ≤ t < 1`, the series `G(t) = ∑_n P_{n,0} t^n` converges to
`(1 - bt - √((bt - 1)^2 - 4act^2)) / (2a)`.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Corollary 2.2. -/
theorem hasSum_absorption_genFun (ha : 0 < D.a) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun n => D.progenitorProb n 0 * t ^ n)
      ((1 - D.b * t - √((D.b * t - 1) ^ 2 - 4 * D.a * D.c * t ^ 2)) / (2 * D.a)) := by
  have hab := D.add_add_eq_one
  have hA := D.a_nonneg
  have hB := D.b_nonneg
  have hCc := D.c_nonneg
  set Δ := (D.b * t - 1) ^ 2 - 4 * D.a * D.c * t ^ 2 with hΔ
  set g := (1 - D.b * t - √Δ) / (2 * D.a) with hg
  have hbt : 0 < 1 - D.b * t := by nlinarith
  have huv : (D.a + D.c) * t ≤ 1 - D.b * t := by
    have : (D.a + D.c) * t = t - D.b * t := by
      rw [show D.a + D.c = 1 - D.b by linarith]
      ring
    linarith
  have hv0 : 0 ≤ (D.a + D.c) * t := mul_nonneg (add_nonneg hA hCc) ht0
  have hΔ0 : 0 ≤ Δ := by
    nlinarith [pow_le_pow_left₀ hv0 huv 2, sq_nonneg ((D.a - D.c) * t)]
  have hs2 : √Δ ^ 2 = Δ := Real.sq_sqrt hΔ0
  have hs0 : 0 ≤ √Δ := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le (mul_nonneg hCc ht0) with hct | hct
  · -- `c t = 0`: every term vanishes and `g = 0`.
    have hΔ' : Δ = (1 - D.b * t) ^ 2 := by
      rw [hΔ]
      linear_combination (-4 * D.a * t) * hct.symm
    have hg0 : g = 0 := by
      rw [hg, hΔ', Real.sqrt_sq hbt.le]
      simp
    rw [hg0]
    convert hasSum_zero with n
    exact D.absorption_term_eq_zero hct.symm n
  · have hc : 0 < D.c := pos_of_mul_pos_left hct ht0
    have htp : 0 < t := pos_of_mul_pos_right hct hCc
    have hslt : √Δ < 1 - D.b * t := by
      rw [show 1 - D.b * t = √((1 - D.b * t) ^ 2) from (Real.sqrt_sq hbt.le).symm]
      exact Real.sqrt_lt_sqrt hΔ0
        (by rw [hΔ]; nlinarith [mul_pos (mul_pos ha hc) (mul_pos htp htp)])
    have hgpos : 0 < g := div_pos (by linarith) (by linarith)
    have hgle : g ≤ t := by
      have h1 : 1 - D.b * t - 2 * D.a * t ≤ √Δ := by
        refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
        rw [hΔ]
        nlinarith [mul_nonneg (mul_nonneg hA ht0) (sub_nonneg.2 ht1.le)]
      rw [hg, div_le_iff₀ (by linarith)]
      linarith
    have hquad : D.a * g ^ 2 - (1 - D.b * t) * g + D.c * t ^ 2 = 0 := by
      rw [hg]
      field_simp
      linear_combination hs2
    set X := g / t with hX
    have hXpos : 0 < X := div_pos hgpos htp
    have hXle : X ≤ 1 := (div_le_one htp).2 hgle
    have hgX : g = X * t := by
      rw [hX, div_mul_cancel₀ g htp.ne']
    have hkey : (D.a * X ^ 2 + D.b * X + D.c) * t = X := by
      have h' : t * ((D.a * X ^ 2 + D.b * X + D.c) * t - X) = 0 := by
        rw [hgX] at hquad
        linear_combination hquad
      rcases mul_eq_zero.1 h' with h' | h'
      · exact absurd h' htp.ne'
      · linarith
    -- the telescoping identity
    have hstep : ∀ j, D.aliveSum j X * t ^ (j + 1) =
        D.aliveSum (j + 1) X * t ^ (j + 1 + 1) +
          D.progenitorProb (j + 1 + 1) 0 * t ^ (j + 1 + 1) := by
      intro j
      have h := D.aliveSum_succ j X
      have h0 : X * (D.aliveSum (j + 1) X * t ^ (j + 1 + 1) +
          D.progenitorProb (j + 1 + 1) 0 * t ^ (j + 1 + 1) - D.aliveSum j X * t ^ (j + 1)) = 0 := by
        linear_combination t ^ (j + 1 + 1) * h + (D.aliveSum j X * t ^ (j + 1)) * hkey
      rcases mul_eq_zero.1 h0 with h0 | h0
      · exact absurd h0 hXpos.ne'
      · linarith
    have hpartial : ∀ j, ∑ n ∈ range (j + 2), D.progenitorProb n 0 * t ^ n =
        g - D.aliveSum j X * t ^ (j + 1) := by
      intro j
      induction j with
      | zero =>
        have h11 : D.progenitorProb 1 1 = 1 := by simp [progenitorProb_one]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, aliveSum, zero_add, h11,
          D.progenitorProb_zero_one, progenitorProb_zero_zero, pow_one, pow_zero, zero_mul,
          one_mul]
        linear_combination -hgX
      | succ j ih =>
        rw [Finset.sum_range_succ, ih, hstep j]
        ring
    have hU : Tendsto (fun j => D.aliveSum j X * t ^ (j + 1)) atTop (𝓝 0) := by
      have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht1).comp (tendsto_add_atTop_nat 1)
      refine squeeze_zero (fun j => mul_nonneg (D.aliveSum_nonneg j hXpos.le) (pow_nonneg ht0 _))
        (fun j => ?_) ht
      have h1 : D.aliveSum j X ≤ 1 :=
        le_trans (le_abs_self _) (D.abs_aliveSum_le j (by rw [abs_of_pos hXpos]; exact hXle))
      calc D.aliveSum j X * t ^ (j + 1) ≤ 1 * t ^ (j + 1) :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg ht0 _)
        _ = (fun n => t ^ n) (j + 1) := by simp
    refine (hasSum_iff_tendsto_nat_of_nonneg
      (fun n => mul_nonneg (D.progenitorProb_nonneg _ _) (pow_nonneg ht0 _)) g).2 ?_
    refine (Filter.tendsto_add_atTop_iff_nat 2).1 ?_
    simp_rw [hpartial]
    simpa using (tendsto_const_nhds (x := g)).sub hU

/-- **Bivariate generating function (Theorem 2.2 of Roshan, Jones and Greenman).** For progenitor
division probabilities `a, b, c ≥ 0` with `a + b + c = 1` and `a > 0`, for `0 ≤ t < 1`, `|x| ≤ 1`
and `x - tc - tbx - tax^2 ≠ 0`, the series `F(x,t) = ∑_n ∑_{k=0}^n P_{n,k} x^k t^n` converges
to `G + x (2tax - 1 + bt + √((bt - 1)^2 - 4act^2)) / (2a (x - tc - tbx - tax^2))`, where
`G = (1 - bt - √((bt - 1)^2 - 4act^2)) / (2a)`.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Theorem 2.2. -/
theorem hasSum_bivariate_genFun (ha : 0 < D.a) {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hx : |x| ≤ 1) (hK : x - t * D.c - t * D.b * x - t * D.a * x ^ 2 ≠ 0) :
    HasSum (fun n => ∑ k ∈ range (n + 1), D.progenitorProb n k * x ^ k * t ^ n)
      ((1 - D.b * t - √((D.b * t - 1) ^ 2 - 4 * D.a * D.c * t ^ 2)) / (2 * D.a) +
        x * (2 * t * D.a * x - 1 + D.b * t + √((D.b * t - 1) ^ 2 - 4 * D.a * D.c * t ^ 2)) /
          (2 * D.a * (x - t * D.c - t * D.b * x - t * D.a * x ^ 2))) := by
  set s := √((D.b * t - 1) ^ 2 - 4 * D.a * D.c * t ^ 2) with hs
  set g := (1 - D.b * t - s) / (2 * D.a) with hg
  have hG : HasSum (fun n => D.progenitorProb n 0 * t ^ n) g :=
    D.hasSum_absorption_genFun ha ht0 ht1
  set A : ℕ → ℝ := fun j => D.aliveSum j x * t ^ (j + 1) with hAdef
  have hAbound : ∀ j, ‖A j‖ ≤ t * t ^ j := fun j => by
    simp only [hAdef, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht0]
    calc |D.aliveSum j x| * t ^ (j + 1) ≤ 1 * t ^ (j + 1) :=
          mul_le_mul_of_nonneg_right (D.abs_aliveSum_le j hx) (pow_nonneg ht0 _)
      _ = t * t ^ j := by ring
  have hAsum : Summable A :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one ht0 ht1).mul_left t) hAbound
  set 𝒜 := ∑' j, A j with h𝒜
  have hA : HasSum A 𝒜 := hAsum.hasSum
  have hA0 : A 0 = x * t := by
    simp [hAdef, aliveSum, progenitorProb_one]
  have hA1 : HasSum (fun j => A (j + 1)) (𝒜 - x * t) := by
    have := (hasSum_nat_add_iff' 1).2 hA
    rwa [Finset.sum_range_one, hA0] at this
  have hG2 : HasSum (fun j => D.progenitorProb (j + 1 + 1) 0 * t ^ (j + 1 + 1)) g := by
    have := (hasSum_nat_add_iff' 2).2 hG
    simpa [Finset.sum_range_succ, progenitorProb_zero_zero, D.progenitorProb_zero_one] using this
  have hL := (hA1.add hG2).mul_left x
  have hR : HasSum (fun j => x * (A (j + 1) + D.progenitorProb (j + 1 + 1) 0 * t ^ (j + 1 + 1)))
      (t * (D.a * x ^ 2 + D.b * x + D.c) * 𝒜) := by
    convert hA.mul_left (t * (D.a * x ^ 2 + D.b * x + D.c)) using 1
    funext j
    simp only [hAdef]
    linear_combination t ^ (j + 1 + 1) * D.aliveSum_succ j x
  have hv := hL.unique hR
  have h𝒜eq : 𝒜 = x * (x * t - g) / (x - t * D.c - t * D.b * x - t * D.a * x ^ 2) := by
    rw [eq_div_iff hK]
    linear_combination hv
  have hF1 : HasSum (fun j => D.progenitorProb (j + 1) 0 * t ^ (j + 1)) g := by
    have := (hasSum_nat_add_iff' 1).2 hG
    simpa [progenitorProb_zero_zero] using this
  have hsucc : HasSum (fun j => ∑ k ∈ range (j + 1 + 1),
      D.progenitorProb (j + 1) k * x ^ k * t ^ (j + 1)) (g + 𝒜) := by
    convert hF1.add hA using 1
    funext j
    simp only [hAdef, aliveSum]
    rw [Finset.sum_range_succ', Finset.sum_mul]
    simp only [pow_zero, mul_one]
    ring
  have hfin : HasSum (fun n => ∑ k ∈ range (n + 1), D.progenitorProb n k * x ^ k * t ^ n)
      (g + 𝒜) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simpa [progenitorProb_zero_zero] using hsucc
  convert hfin using 1
  rw [h𝒜eq, hg]
  field_simp
  ring

/-- **Probability of eventual full differentiation (Corollary 2.2 of Roshan, Jones and
Greenman).** For progenitor division probabilities `a, b, c ≥ 0` with `a + b + c = 1` and
`a > 0`, the absorption probabilities sum to `G(1) = ∑_n P_{n,0} = min a c / a`.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Corollary 2.2. -/
theorem hasSum_absorption_prob (ha : 0 < D.a) :
    HasSum (fun n => D.progenitorProb n 0) (min D.a D.c / D.a) := by
  have hle : ∀ N, ∑ n ∈ range N, D.progenitorProb n 0 ≤ 1 := by
    intro N
    rcases N with _ | N
    · simp
    · rw [Finset.sum_range_succ', progenitorProb_zero_zero, add_zero]
      rcases N with _ | N
      · simp
      · exact D.sum_absorption_le N
  have hsum : Summable fun n => D.progenitorProb n 0 :=
    summable_of_sum_range_le (fun n => D.progenitorProb_nonneg n 0) hle
  have hl := hsum.hasSum
  have hAbel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hl.tendsto_sum_nat
  set gfun : ℝ → ℝ := fun t =>
    (1 - D.b * t - √((D.b * t - 1) ^ 2 - 4 * D.a * D.c * t ^ 2)) / (2 * D.a) with hgfun
  have hev : (fun t => ∑' n, D.progenitorProb n 0 * t ^ n) =ᶠ[𝓝[<] 1] gfun := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact (D.hasSum_absorption_genFun ha ht.1.le ht.2).tsum_eq
  have hcont : Tendsto gfun (𝓝[<] 1) (𝓝 (gfun 1)) := by
    have : Continuous gfun := by
      simp only [hgfun]
      fun_prop
    exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := tendsto_nhds_unique (hAbel.congr' hev) hcont
  convert hl using 1
  rw [hlim]
  have hb : D.b = 1 - D.a - D.c := by linarith [D.add_add_eq_one]
  have hsq : (D.b * 1 - 1) ^ 2 - 4 * D.a * D.c * 1 ^ 2 = (D.a - D.c) ^ 2 := by
    rw [hb]
    ring
  simp only [hgfun, hsq, Real.sqrt_sq_eq_abs]
  rcases le_total D.a D.c with h | h
  · rw [abs_of_nonpos (by linarith), min_eq_left h, div_self ha.ne', eq_div_iff (by positivity)]
    linarith
  · rw [abs_of_nonneg (by linarith), min_eq_right h, div_eq_div_iff ha.ne' (by positivity), hb]
    ring

/-- **Fully differentiated clones without PP divisions.** For progenitor division probabilities
`a, b, c ≥ 0` with `a + b + c = 1` and `a = 0`, and every clone size `n ≥ 2`,
`P_{n,0} = b^{n-2} c`.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Corollary 2.1 in the case `a = 0`. -/
theorem progenitorProb_zero_of_a_eq_zero (ha : D.a = 0) {n : ℕ} (hn : 2 ≤ n) :
    D.progenitorProb n 0 = D.b ^ (n - 2) * D.c := by
  rw [D.progenitorProb_zero_eq_sum, Finset.sum_eq_single 0]
  · simp [ballotDiff]
  · intro i _ hi
    rw [ha, zero_pow hi]
    simp
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- **Generating function without PP divisions.** For progenitor division probabilities
`a, b, c ≥ 0` with `a + b + c = 1` and `a = 0`, and every real `t` with `|bt| < 1`, the series
`G(t) = ∑_n P_{n,0} t^n` converges to `ct^2 / (1 - bt)`.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Corollaries 2.1 and 2.2 in the case `a = 0`. -/
theorem hasSum_absorption_genFun_of_a_eq_zero (ha : D.a = 0) {t : ℝ} (ht : |D.b * t| < 1) :
    HasSum (fun n => D.progenitorProb n 0 * t ^ n) (D.c * t ^ 2 / (1 - D.b * t)) := by
  have hgeo := (hasSum_geometric_of_abs_lt_one ht).mul_left (D.c * t ^ 2)
  refine (hasSum_nat_add_iff' 2).1 ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, progenitorProb_zero_zero,
    D.progenitorProb_zero_one, zero_mul, add_zero, sub_zero]
  convert hgeo using 1
  · funext m
    rw [D.progenitorProb_zero_of_a_eq_zero ha (by omega), Nat.add_sub_cancel, mul_pow]
    ring
  · rw [div_eq_mul_inv]

/-- **Certain full differentiation without PP divisions.** For progenitor division probabilities
`a, b, c ≥ 0` with `a + b + c = 1`, `a = 0` and `c > 0`, the absorption probabilities sum to
`G(1) = ∑_n P_{n,0} = 1`.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Corollaries 2.1 and 2.2 in the case `a = 0`. -/
theorem hasSum_absorption_prob_of_a_eq_zero (ha : D.a = 0) (hc : 0 < D.c) :
    HasSum (fun n => D.progenitorProb n 0) 1 := by
  have hb : D.b = 1 - D.c := by linarith [D.add_add_eq_one]
  have h := D.hasSum_absorption_genFun_of_a_eq_zero ha (t := 1)
    (by rw [mul_one, abs_of_nonneg D.b_nonneg]; linarith)
  simp only [one_pow, mul_one] at h
  rwa [hb, sub_sub_cancel, div_self hc.ne'] at h

/-- **No full differentiation when every division is PD.** For progenitor division probabilities
`a, b, c ≥ 0` with `a + b + c = 1` and `b = 1`, the absorption probabilities sum to
`G(1) = ∑_n P_{n,0} = 0`.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Corollary 2.1 in the case `b = 1`. -/
theorem hasSum_absorption_prob_of_b_eq_one (hb : D.b = 1) :
    HasSum (fun n => D.progenitorProb n 0) 0 := by
  have hc : D.c = 0 := by linarith [D.add_add_eq_one, D.a_nonneg, D.c_nonneg]
  convert hasSum_zero with n
  simpa using D.absorption_term_eq_zero (t := 1) (by simp [hc]) n

end DivisionProbs

/-! ### Exact Luria–Delbrück law -/

/-- **Mutation at a non-mutant division.** The law on `Bool` with mass `μ₁` on `true` (the
division produces a mutant daughter) and mass `1 - μ₁` on `false` (two non-mutant daughters).

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Section 3. -/
noncomputable def mutationOutcome (μ₁ : unitInterval) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal μ₁ else ENNReal.ofReal (1 - μ₁))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add μ₁.2.1 (by linarith [μ₁.2.2])]
      simp)

/-- **One division in a growing clone with mutations.** With `j + 1` cells of which `m` are
mutants, the dividing cell is uniform on `Fin (j + 1)`, the cells `i` with `i < m` being the
mutants. A dividing mutant gives `m + 1` mutants. A dividing non-mutant gives `m + 1` mutants
with probability `μ₁` and `m` mutants with probability `1 - μ₁`.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Section 3. -/
noncomputable def mutantStep (μ₁ : unitInterval) (j m : ℕ) : PMF ℕ :=
  (PMF.ofFintype (fun _ : Fin (j + 1) => ((j + 1 : ℕ) : ℝ≥0∞)⁻¹)
      (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (by simp) (by simp))).bind fun i =>
    if (i : ℕ) < m then PMF.pure (m + 1)
    else (mutationOutcome μ₁).map fun mutates => if mutates then m + 1 else m

/-- **Mutant count after `j` divisions.** `mutantLaw μ₁ 0` is the point mass at `0` (one
non-mutant cell) and `mutantLaw μ₁ (j + 1) = (mutantLaw μ₁ j).bind (mutantStep μ₁ j)`.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Section 3. -/
noncomputable def mutantLaw (μ₁ : unitInterval) : ℕ → PMF ℕ
  | 0 => PMF.pure 0
  | j + 1 => (mutantLaw μ₁ j).bind (mutantStep μ₁ j)

/-- **Mutant-count probabilities indexed by clone size.** `mutantProb μ₁ (k + 1) m` is the mass
of `m` under `mutantLaw μ₁ k`, as a real number: the probability `p^{(k+1)}_m` of `m` mutants
among `k + 1` cells, which this value encodes. The value at `k = 0` is `0`.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Section 3. -/
noncomputable def mutantProb (μ₁ : unitInterval) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, m => (mutantLaw μ₁ k m).toReal

/-- **Mean mutant count.** `mutantMean μ₁ k = E^{(k)}_1 = ∑' m, m p^{(k)}_m`.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Theorem 3.3. -/
noncomputable def mutantMean (μ₁ : unitInterval) (k : ℕ) : ℝ :=
  ∑' m : ℕ, (m : ℝ) * mutantProb μ₁ k m

private noncomputable def stepFormula (μ₁ : unitInterval) (j m x : ℕ) : ℝ :=
  (if x = m + 1 then ((m : ℝ) + ((j : ℝ) + 1 - m) * μ₁) / ((j : ℝ) + 1) else 0) +
    (if x = m then ((j : ℝ) + 1 - m) * (1 - μ₁) / ((j : ℝ) + 1) else 0)

private theorem sum_fin_ite_lt {n m : ℕ} (hm : m ≤ n) (A B : ℝ) :
    ∑ i : Fin n, (if (i : ℕ) < m then A else B) = m * A + ((n : ℝ) - m) * B := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then A else B) n]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Finset.sum_range_add]
  have h1 : ∑ i ∈ range m, (if i < m then A else B) = ∑ i ∈ range m, A :=
    Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.1 hi]
  have h2 : ∑ i ∈ range r, (if m + i < m then A else B) = ∑ i ∈ range r, B :=
    Finset.sum_congr rfl fun i _ => by simp
  rw [h1, h2]
  simp

private theorem toReal_mutantStep (μ₁ : unitInterval) {j m : ℕ} (hm : m ≤ j + 1) (x : ℕ) :
    (mutantStep μ₁ j m x).toReal = stepFormula μ₁ j m x := by
  rw [mutantStep, PMF.toReal_bind_apply_of_fintype]
  have hterm : ∀ i : Fin (j + 1),
      ((PMF.ofFintype (fun _ : Fin (j + 1) => ((j + 1 : ℕ) : ℝ≥0∞)⁻¹)
        (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel (by simp) (by simp))) i).toReal *
      ((if (i : ℕ) < m then PMF.pure (m + 1)
        else (mutationOutcome μ₁).map fun mutates => if mutates then m + 1 else m) x).toReal =
      ((j : ℝ) + 1)⁻¹ * (if (i : ℕ) < m then (if x = m + 1 then 1 else 0)
        else ((if x = m + 1 then (μ₁ : ℝ) else 0) + (if x = m then 1 - (μ₁ : ℝ) else 0))) := by
    intro i
    rw [PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    push_cast
    by_cases hi : (i : ℕ) < m
    · simp only [hi, ↓reduceIte, PMF.pure_apply]
      split_ifs <;> simp
    · simp only [hi, ↓reduceIte]
      rw [PMF.toReal_map_apply_of_fintype, Fintype.sum_bool]
      simp only [mutationOutcome, PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true,
        ENNReal.toReal_ofReal μ₁.2.1, ENNReal.toReal_ofReal (sub_nonneg.2 μ₁.2.2)]
      by_cases h1 : x = m + 1
      · subst h1
        simp
      · by_cases h2 : x = m
        · subst h2
          simp
        · have h1' : ¬m + 1 = x := fun h => h1 h.symm
          have h2' : ¬m = x := fun h => h2 h.symm
          simp [h1, h2, h1', h2']
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum, sum_fin_ite_lt hm]
  simp only [stepFormula]
  push_cast
  by_cases h1 : x = m + 1
  · subst h1
    simp
    field_simp
  · by_cases h2 : x = m
    · subst h2
      simp
      field_simp
    · simp [h1, h2]

private theorem mutantStep_apply_eq_zero (μ₁ : unitInterval) {j m x : ℕ} (h1 : x ≠ m + 1)
    (h2 : x ≠ m) : mutantStep μ₁ j m x = 0 := by
  rw [PMF.apply_eq_zero_iff, mutantStep, PMF.support_bind]
  simp only [Set.mem_iUnion, not_exists]
  intro i _
  split_ifs
  · simp [PMF.support_pure, h1]
  · rw [PMF.support_map]
    rintro ⟨b, _, hb⟩
    cases b <;> simp at hb <;> omega

private theorem mutantLaw_eq_zero (μ₁ : unitInterval) {j m : ℕ} (h : j < m) :
    mutantLaw μ₁ j m = 0 := by
  induction j generalizing m with
  | zero =>
    have : m ≠ 0 := by omega
    simp [mutantLaw, PMF.pure_apply, this]
  | succ j ih =>
    rw [mutantLaw, PMF.bind_apply]
    refine tsum_eq_zero_iff.2 fun m' => ?_
    by_cases hm' : j < m'
    · simp [ih hm']
    · rw [mutantStep_apply_eq_zero μ₁ (by omega) (by omega), mul_zero]

private theorem toReal_mutantLaw_succ (μ₁ : unitInterval) (j x : ℕ) :
    (mutantLaw μ₁ (j + 1) x).toReal =
      ∑ m ∈ range (j + 1), (mutantLaw μ₁ j m).toReal * stepFormula μ₁ j m x := by
  rw [mutantLaw, PMF.bind_apply, tsum_eq_sum (s := range (j + 1)) (fun m hm => by
      rw [mutantLaw_eq_zero μ₁ (by simp at hm; omega), zero_mul]),
    ENNReal.toReal_sum (fun _ _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [ENNReal.toReal_mul, toReal_mutantStep μ₁ (by simp at hm; omega)]

private theorem ite_toReal_mutantLaw (μ₁ : unitInterval) (j m : ℕ) (c : ℝ) :
    (if m < j + 1 then (mutantLaw μ₁ j m).toReal * c else 0) = (mutantLaw μ₁ j m).toReal * c := by
  split_ifs with h
  · rfl
  · rw [mutantLaw_eq_zero μ₁ (by omega)]
    simp

/-- **Initial mutant law.** For every `μ₁ ∈ [0, 1]`, a clone of one cell has no mutant:
`p^{(1)}_m = 1` if `m = 0` and `0` otherwise.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Theorem 3.1. -/
theorem mutantProb_one (μ₁ : unitInterval) (m : ℕ) :
    mutantProb μ₁ 1 m = if m = 0 then 1 else 0 := by
  simp only [mutantProb, mutantLaw, PMF.pure_apply]
  split_ifs <;> simp

/-- **Exact Luria–Delbrück recursion (Theorem 3.1 of Roshan, Jones and Greenman).** For every
mutation probability `μ₁ ∈ [0, 1]`, with `μ₀ = 1 - μ₁`, every clone size `k ≥ 2` and every mutant
count `m ≥ 1`, `p^{(k)}_m` equals
`((m - 1)/(k - 1) + (k - m)/(k - 1) μ₁) p^{(k-1)}_{m-1} + (k - 1 - m)/(k - 1) μ₀ p^{(k-1)}_m`.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Theorem 3.1. -/
theorem mutantProb_eq (μ₁ : unitInterval) {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    mutantProb μ₁ k m =
      (((m : ℝ) - 1) / ((k : ℝ) - 1) + ((k : ℝ) - m) / ((k : ℝ) - 1) * μ₁) *
          mutantProb μ₁ (k - 1) (m - 1) +
        ((k : ℝ) - 1 - m) / ((k : ℝ) - 1) * (1 - μ₁) * mutantProb μ₁ (k - 1) m := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
  change (mutantLaw μ₁ (j + 1) (x + 1)).toReal = _
  rw [toReal_mutantLaw_succ]
  simp only [stepFormula, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
    Nat.add_right_cancel_iff, Finset.sum_ite_eq, Finset.mem_range]
  rw [ite_toReal_mutantLaw, ite_toReal_mutantLaw]
  simp only [show j + 2 - 1 = j + 1 by omega, Nat.add_sub_cancel, mutantProb]
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  have hk1 : ((j + 2 : ℕ) : ℝ) - 1 = (j : ℝ) + 1 := by push_cast; ring
  rw [hk1]
  push_cast
  field_simp
  ring

/-- **Exact Luria–Delbrück recursion with no mutant.** For every mutation probability
`μ₁ ∈ [0, 1]`, with `μ₀ = 1 - μ₁`, and every clone size `k ≥ 2`, `p^{(k)}_0 = μ₀ p^{(k-1)}_0`;
this is the recursion of Theorem 3.1 at `m = 0` with `p^{(k-1)}_{-1} = 0`.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Theorem 3.1. -/
theorem mutantProb_zero_eq (μ₁ : unitInterval) {k : ℕ} (hk : 2 ≤ k) :
    mutantProb μ₁ k 0 = (1 - μ₁) * mutantProb μ₁ (k - 1) 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  change (mutantLaw μ₁ (j + 1) 0).toReal = _
  rw [toReal_mutantLaw_succ]
  have hz : ∀ m ∈ range (j + 1), (mutantLaw μ₁ j m).toReal * stepFormula μ₁ j m 0 =
      if m = 0 then (mutantLaw μ₁ j 0).toReal * (1 - μ₁) else 0 := by
    intro m _
    rcases m with _ | m
    · have hj : (j : ℝ) + 1 ≠ 0 := by positivity
      have hs : stepFormula μ₁ j 0 0 = 1 - μ₁ := by
        unfold stepFormula
        simp only [show (0 : ℕ) ≠ 0 + 1 by omega, ↓reduceIte, Nat.cast_zero, sub_zero, zero_add]
        field_simp
      rw [hs]
      simp
    · simp [stepFormula]
  rw [Finset.sum_congr rfl hz, Finset.sum_ite_eq']
  simp [mutantProb, mul_comm]

private theorem sum_toReal_mutantLaw (μ₁ : unitInterval) (j : ℕ) :
    ∑ m ∈ range (j + 1), (mutantLaw μ₁ j m).toReal = 1 := by
  have h := (mutantLaw μ₁ j).tsum_coe
  rw [tsum_eq_sum (s := range (j + 1))
    (fun m hm => mutantLaw_eq_zero μ₁ (by simp at hm; omega))] at h
  rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), h, ENNReal.toReal_one]

private theorem mutantMean_succ_eq (μ₁ : unitInterval) (j : ℕ) :
    mutantMean μ₁ (j + 1) = ∑ m ∈ range (j + 1), (m : ℝ) * (mutantLaw μ₁ j m).toReal := by
  rw [mutantMean, tsum_eq_sum (s := range (j + 1))]
  · rfl
  · intro m hm
    simp only [mutantProb]
    rw [mutantLaw_eq_zero μ₁ (by simp at hm; omega)]
    simp

private theorem mutantMean_succ_succ (μ₁ : unitInterval) (j : ℕ) :
    mutantMean μ₁ (j + 1 + 1) =
      mutantMean μ₁ (j + 1) * (1 + (1 - μ₁) / ((j : ℝ) + 1)) + μ₁ := by
  rw [mutantMean_succ_eq, mutantMean_succ_eq]
  simp_rw [toReal_mutantLaw_succ, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hin : ∀ m ∈ range (j + 1), ∑ x ∈ range (j + 1 + 1),
      (x : ℝ) * ((mutantLaw μ₁ j m).toReal * stepFormula μ₁ j m x) =
        (mutantLaw μ₁ j m).toReal * ((m : ℝ) * (1 + (1 - μ₁) / ((j : ℝ) + 1)) + μ₁) := by
    intro m hm
    simp only [Finset.mem_range] at hm
    simp only [stepFormula, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_range, show m + 1 < j + 1 + 1 by omega,
      show m < j + 1 + 1 by omega, ↓reduceIte]
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl hin]
  have hsplit : ∀ m ∈ range (j + 1),
      (mutantLaw μ₁ j m).toReal * ((m : ℝ) * (1 + (1 - μ₁) / ((j : ℝ) + 1)) + μ₁) =
        (m : ℝ) * (mutantLaw μ₁ j m).toReal * (1 + (1 - μ₁) / ((j : ℝ) + 1)) +
          μ₁ * (mutantLaw μ₁ j m).toReal := fun m _ => by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_toReal_mutantLaw, mul_one]

private theorem sum_Icc_one_eq (n : ℕ) (f : ℕ → ℝ) :
    ∑ u ∈ Icc 1 n, f u = ∑ u ∈ range n, f (u + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- The product sum `∑_{u < j} ∏_{r = j-u+1}^{j} (1 + μ₀ / r)`. -/
private noncomputable def meanSum (μ₁ : unitInterval) (j : ℕ) : ℝ :=
  ∑ u ∈ range j, ∏ r ∈ Icc (j - u + 1) j, (1 + (1 - μ₁) / (r : ℝ))

private theorem meanSum_succ (μ₁ : unitInterval) (j : ℕ) :
    meanSum μ₁ (j + 1) = meanSum μ₁ j * (1 + (1 - μ₁) / ((j : ℝ) + 1)) + 1 := by
  rw [meanSum, Finset.sum_range_succ', meanSum, Finset.sum_mul]
  have h0 : Icc (j + 1 - 0 + 1) (j + 1) = ∅ := Finset.Icc_eq_empty (by omega)
  rw [h0, Finset.prod_empty]
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [Finset.mem_range] at hu
  rw [show j + 1 - (u + 1) + 1 = j - u + 1 by omega, Finset.prod_Icc_succ_top (by omega)]
  push_cast
  ring

private theorem mutantMean_succ_eq_meanSum (μ₁ : unitInterval) (j : ℕ) :
    mutantMean μ₁ (j + 1) = μ₁ * meanSum μ₁ j := by
  induction j with
  | zero => simp [mutantMean_succ_eq, meanSum]
  | succ j ih =>
    rw [mutantMean_succ_succ, ih, meanSum_succ]
    ring

/-- **Mean of the exact Luria–Delbrück law (Theorem 3.3 of Roshan, Jones and Greenman).** For
every mutation probability `μ₁ ∈ [0, 1]`, with `μ₀ = 1 - μ₁`, and every clone size `k`, the mean
mutant count is `E^{(k)}_1 = μ₁ ∑_{u=1}^{k-1} ∏_{r=k-u+1}^{k-1} (1 + μ₀ / r)`.

Source: A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone
size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99,
20140654; preprint arXiv:1311.5769, Theorem 3.3. -/
theorem mutantMean_eq (μ₁ : unitInterval) (k : ℕ) :
    mutantMean μ₁ k =
      μ₁ * ∑ u ∈ Icc 1 (k - 1), ∏ r ∈ Icc (k - u + 1) (k - 1), (1 + (1 - μ₁) / (r : ℝ)) := by
  rcases k with _ | j
  · simp [mutantMean, mutantProb]
  · rw [mutantMean_succ_eq_meanSum, Nat.add_sub_cancel, sum_Icc_one_eq, meanSum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [show j + 1 - (u + 1) + 1 = j - u + 1 by omega]

end Domains.Biology.CancerGenomics.CloneSizeIndexed
