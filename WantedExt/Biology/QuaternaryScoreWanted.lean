/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Analysis.Asymptotics.Defs
public import MathlibExt.Probability.Distributions.Hypergeometric

@[expose] public section

namespace WantedExt.Biology.QuaternaryScoreWanted

open Finset MeasureTheory ProbabilityTheory

/-- A natural-number contingency table with its prescribed row and column margins. -/
def HasMargins (r c : ℕ) (t : Matrix (Fin r) (Fin c) ℕ)
    (q : Fin r → ℕ) (n : Fin c → ℕ) : Prop :=
  (∀ a, ∑ b, t a b = q a) ∧ (∀ b, ∑ a, t a b = n b)

/-- Gene counts by prediction and observation. For the quaternary table, prediction rows
`0,1,2,3` mean up, down, unsigned regulation, and no regulation; observation columns
`0,1,2` mean up, down, and unchanged. The regulator's putative direction is positive. -/
def contingencyTable (N r c : ℕ) (prediction : Fin N → Fin r)
    (observation : Fin N → Fin c) : Matrix (Fin r) (Fin c) ℕ :=
  fun a b => (univ.filter fun g => prediction g = a ∧ observation g = b).card

/-- All observation labelings with the prescribed up, down, and unchanged counts. -/
def labelings (N : ℕ) (n : Fin 3 → ℕ) : Finset (Fin N → Fin 3) :=
  univ.filter fun observation =>
    ∀ b, (univ.filter fun g => observation g = b).card = n b

/-- Uniform random assignment of observation labels, with all subsets measurable.
The law is a probability measure when the prescribed counts sum to `N`. -/
noncomputable def labelingLaw (N : ℕ) (n : Fin 3 → ℕ) :
    @Measure (Fin N → Fin 3) ⊤ :=
  @Measure.uniformOfFinset (Fin N → Fin 3) ⊤ (labelings N n)

/-- The generalized hypergeometric mass of a compatible quaternary table. Each row's
multinomial coefficient uses its row sum, which is its fixed prediction margin. -/
noncomputable def tableMass (n : Fin 3 → ℕ) (t : Matrix (Fin 4) (Fin 3) ℕ) : ℝ :=
  (∏ a, Nat.multinomial univ (t a) : ℕ) / (Nat.multinomial univ n : ℝ)

/-- Enrichment score: changed genes in the unsigned prediction group. -/
def enrichmentScore (t : Matrix (Fin 4) (Fin 3) ℕ) : ℕ :=
  t 2 0 + t 2 1

/-- Correctness score: concordant minus discordant signed predictions, in `ℤ`.
Its signed-only interpretation has zero unsigned row margin. -/
def correctnessScore (t : Matrix (Fin 4) (Fin 3) ℕ) : ℤ :=
  (t 0 0 : ℤ) + t 1 1 - ((t 0 1 : ℤ) + t 1 0)

/-- Quaternary score: concordant signed predictions and changed unsigned predictions,
minus discordant signed predictions, in `ℤ`. -/
def quaternaryScore (t : Matrix (Fin 4) (Fin 3) ℕ) : ℤ :=
  (t 0 0 : ℤ) + t 1 1 + t 2 0 + t 2 1 - ((t 0 1 : ℤ) + t 1 0)

/-- Pool the unsigned and unregulated rows against changed and unchanged columns.
In an unsigned-only network this is the enrichment test's full two-by-two table. -/
def pooledTable (t : Matrix (Fin 4) (Fin 3) ℕ) : Matrix (Fin 2) (Fin 2) ℕ :=
  fun a b => if a = 0 then
    if b = 0 then t 2 0 + t 2 1 else t 2 2
  else if b = 0 then t 3 0 + t 3 1 else t 3 2

/-- Complete a table from its upper-left block and fixed margins. Natural subtraction
totalizes invalid blocks; the enumerator retains only completions with the required margins. -/
def completeTable (r c : ℕ) (q : Fin (r + 1) → ℕ) (n : Fin (c + 1) → ℕ)
    (block : Matrix (Fin r) (Fin c) ℕ) : Matrix (Fin (r + 1)) (Fin (c + 1)) ℕ :=
  fun a b => if ha : a.val < r then
    if hb : b.val < c then block ⟨a.val, ha⟩ ⟨b.val, hb⟩
    else q a - ∑ j, block ⟨a.val, ha⟩ j
  else if hb : b.val < c then n b - ∑ i, block i ⟨b.val, hb⟩
  else q a - ∑ j, (n j.castSucc - ∑ i, block i j)

/-- The free-cell candidates examined by brute-force enumeration of an
`(r+1)` by `(c+1)` table with `N` genes. Each free cell ranges from `0` through `N`. -/
def freeBlocks (N r c : ℕ) : Finset (Matrix (Fin r) (Fin c) (Fin (N + 1))) :=
  univ

/-- Complete all bounded free-cell candidates and retain precisely the compatible tables. -/
noncomputable def enumerateTables (N r c : ℕ) (q : Fin (r + 1) → ℕ)
    (n : Fin (c + 1) → ℕ) : Finset (Matrix (Fin (r + 1)) (Fin (c + 1)) ℕ) := by
  classical
  exact ((freeBlocks N r c).image fun block =>
    completeTable r c q n (fun a b => block a b)).filter fun t => HasMargins (r + 1) (c + 1) t q n

/-- Correctness and the number of free cells of the fixed-margin enumeration:
the free block determines every compatible table, and all such tables are enumerated. -/
def EnumerationSpec (r c : ℕ) : Prop :=
  Fintype.card (Fin r × Fin c) = r * c ∧
  ∀ (N : ℕ) (q : Fin (r + 1) → ℕ) (n : Fin (c + 1) → ℕ),
    (∑ a, q a = N) → (∑ b, n b = N) →
    (freeBlocks N r c).card = (N + 1) ^ (r * c) ∧
    (∀ t, HasMargins (r + 1) (c + 1) t q n ↔ t ∈ enumerateTables N r c q n) ∧
    (∀ t, HasMargins (r + 1) (c + 1) t q n →
      completeTable r c q n (fun a b => t a.castSucc b.castSucc) = t)

/-- Work of exhaustive free-cell enumeration, measured by candidate blocks examined.
For fixed table dimensions, completion, margin checks, and score-mass accumulation each use
a bounded number of arithmetic operations per candidate; this is the unit-cost arithmetic
model for the enumeration orders, rather than a bit-complexity claim. -/
def enumerationWork (r c N : ℕ) : ℕ :=
  (freeBlocks N r c).card

/-- **Quaternary score and its generalized hypergeometric null.** For a fixed regulator
with putative positive direction, predictions partition `N` genes into up, down, unsigned,
and unregulated groups of sizes `q`. Observations have fixed counts `n` of up, down, and
unchanged genes. Uniform observation labelings induce the product-of-row-multinomials
table mass divided by the multinomial count of all labelings. These masses normalize, and
the inclusive upper tail gives the significance of any table score.

The integer quaternary score specializes to enrichment when both signed groups are empty
and to correctness when the unsigned group is empty. In the unsigned-only case enrichment
has the existing hypergeometric law, including zero mass outside its support; the displayed
binomial quotient applies for scores at most the number of changed genes. Pooling gives
the two-by-two table used by Fisher's exact test.

The pooled enrichment, unpooled unsigned, correctness, and quaternary fixed-margin tables
have respectively one, two, four, and six free cells, as witnessed by reconstruction from
their free blocks. Brute-force candidate enumeration has orders `O(N)`, `O(N^4)`, and
`O(N^6)` for the pooled enrichment, correctness, and quaternary cases, in the unit-cost
arithmetic model specified by `enumerationWork`. Fixed counts must sum to `N`; this also
ensures that the uniform-labeling space is nonempty, including the empty-population case.

Source: C. T. Fakhry, P. Choudhary, A. Gutteridge, B. Sidders, P. Chen, D. Ziemek,
and K. Zarringhalam, "Interpreting transcriptional changes using causal graphs: new methods
and their practical utility on public networks", BMC Bioinformatics (2016), Methods,
"Approach", Eqs. (1)–(6) and Table 1, https://doi.org/10.1186/s12859-016-1181-8. -/
public theorem_wanted quaternary_null (N : ℕ) (prediction : Fin N → Fin 4)
    (q : Fin 4 → ℕ) (n : Fin 3 → ℕ)
    (hprediction : ∀ a, (univ.filter fun g => prediction g = a).card = q a)
    (hobservations : ∑ b, n b = N) :
    (∑ a, q a = N) ∧
    (labelings N n).card = Nat.multinomial univ n ∧
    IsProbabilityMeasure (labelingLaw N n) ∧
    (∀ observation ∈ labelings N n,
      HasMargins 4 3 (contingencyTable N 4 3 prediction observation) q n) ∧
    (∀ t ∈ enumerateTables N 3 2 q n,
      ((labelings N n).filter fun observation =>
        contingencyTable N 4 3 prediction observation = t).card =
          ∏ a, Nat.multinomial univ (t a)) ∧
    (∀ t, HasMargins 4 3 t q n →
      (labelingLaw N n).real {observation |
        contingencyTable N 4 3 prediction observation = t} = tableMass n t) ∧
    (∑ t ∈ enumerateTables N 3 2 q n, tableMass n t) = 1 ∧
    (∀ (score : Matrix (Fin 4) (Fin 3) ℕ → ℤ) (s : ℤ),
      (labelingLaw N n).real {observation |
        s ≤ score (contingencyTable N 4 3 prediction observation)} =
          ∑ t ∈ (enumerateTables N 3 2 q n).filter (fun t => s ≤ score t), tableMass n t) ∧
    (q 0 = 0 → q 1 = 0 →
      (∀ t, HasMargins 4 3 t q n → quaternaryScore t = (enrichmentScore t : ℤ)) ∧
      (∀ k : ℕ, (labelingLaw N n).real {observation |
        enrichmentScore (contingencyTable N 4 3 prediction observation) = k} =
          hypergeometricReal N (q 2) (n 0 + n 1) k) ∧
      (∀ k : ℕ, k ≤ n 0 + n 1 →
        (labelingLaw N n).real {observation |
          enrichmentScore (contingencyTable N 4 3 prediction observation) = k} =
            ((q 2).choose k * (q 3).choose (n 0 + n 1 - k) : ℝ) /
              N.choose (n 0 + n 1)) ∧
      (∀ t, HasMargins 4 3 t q n →
        HasMargins 2 2 (pooledTable t) ![q 2, q 3] ![n 0 + n 1, n 2])) ∧
    (q 2 = 0 → ∀ t, HasMargins 4 3 t q n → quaternaryScore t = correctnessScore t) ∧
    EnumerationSpec 1 1 ∧ EnumerationSpec 1 2 ∧ EnumerationSpec 2 2 ∧ EnumerationSpec 3 2 ∧
    Asymptotics.IsBigO Filter.atTop (fun M : ℕ => (enumerationWork 1 1 M : ℝ))
      (fun M => (M : ℝ)) ∧
    Asymptotics.IsBigO Filter.atTop (fun M : ℕ => (enumerationWork 2 2 M : ℝ))
      (fun M => (M : ℝ) ^ 4) ∧
    Asymptotics.IsBigO Filter.atTop (fun M : ℕ => (enumerationWork 3 2 M : ℝ))
      (fun M => (M : ℝ) ^ 6)

end WantedExt.Biology.QuaternaryScoreWanted
