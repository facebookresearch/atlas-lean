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
public import MathlibExt.Probability.Distributions.Hypergeometric

@[expose] public section

namespace WantedExt.Biology.QuaternaryScoreWanted

open Finset MeasureTheory ProbabilityTheory

/-- A natural-number contingency table with its prescribed row and column margins. -/
def HasMargins (r c : ℕ) (t : Matrix (Fin r) (Fin c) ℕ)
    (q : Fin r → ℕ) (n : Fin c → ℕ) : Prop :=
  (∀ a, ∑ b, t a b = q a) ∧ (∀ b, ∑ a, t a b = n b)

/-- The table of gene counts by prediction and observation: entry `(a, b)` is the number of
genes `g` with `prediction g = a` and `observation g = b`. -/
def contingencyTable (N r c : ℕ) (prediction : Fin N → Fin r)
    (observation : Fin N → Fin c) : Matrix (Fin r) (Fin c) ℕ :=
  fun a b => (univ.filter fun g => prediction g = a ∧ observation g = b).card

/-- All observation labelings with the prescribed up, down, and unchanged counts. -/
def labelings (N : ℕ) (n : Fin 3 → ℕ) : Finset (Fin N → Fin 3) :=
  univ.filter fun observation =>
    ∀ b, (univ.filter fun g => observation g = b).card = n b

/-- The uniform law on the observation labelings with the prescribed counts, as a measure on
all subsets of `Fin N → Fin 3`. -/
noncomputable def labelingLaw (N : ℕ) (n : Fin 3 → ℕ) :
    @Measure (Fin N → Fin 3) ⊤ :=
  @Measure.uniformOfFinset (Fin N → Fin 3) ⊤ (labelings N n)

/-- The generalized hypergeometric mass of a quaternary table `t`: the product over its rows
of the multinomial coefficient of the row's entries, divided by the multinomial coefficient of
the column counts `n`. -/
noncomputable def tableMass (n : Fin 3 → ℕ) (t : Matrix (Fin 4) (Fin 3) ℕ) : ℝ :=
  (∏ a, Nat.multinomial univ (t a) : ℕ) / (Nat.multinomial univ n : ℝ)

/-- The enrichment score `t 2 0 + t 2 1`: with row `2` read as the unsigned prediction group and
columns `0`, `1` as up and down, the changed genes in the unsigned group. -/
def enrichmentScore (t : Matrix (Fin 4) (Fin 3) ℕ) : ℕ :=
  t 2 0 + t 2 1

/-- The correctness score `t 0 0 + t 1 1 - (t 0 1 + t 1 0)`, in `ℤ`: with rows and columns `0`
and `1` read as up and down, concordant minus discordant signed predictions. -/
def correctnessScore (t : Matrix (Fin 4) (Fin 3) ℕ) : ℤ :=
  (t 0 0 : ℤ) + t 1 1 - ((t 0 1 : ℤ) + t 1 0)

/-- The quaternary score `t 0 0 + t 1 1 + t 2 0 + t 2 1 - (t 0 1 + t 1 0)`, in `ℤ`: with rows
`0`, `1`, `2` read as up, down and unsigned predictions and columns `0`, `1` as up and down,
concordant signed predictions and changed unsigned predictions, minus discordant signed
predictions. -/
def quaternaryScore (t : Matrix (Fin 4) (Fin 3) ℕ) : ℤ :=
  (t 0 0 : ℤ) + t 1 1 + t 2 0 + t 2 1 - ((t 0 1 : ℤ) + t 1 0)

/-- The `2 × 2` table pooling rows `2` and `3` (unsigned and unregulated) against the changed
columns `0`, `1` (summed) and the unchanged column `2`. -/
def pooledTable (t : Matrix (Fin 4) (Fin 3) ℕ) : Matrix (Fin 2) (Fin 2) ℕ :=
  fun a b => if a = 0 then
    if b = 0 then t 2 0 + t 2 1 else t 2 2
  else if b = 0 then t 3 0 + t 3 1 else t 3 2

/-- Complete a table from its upper-left block and margins: the last column and the last row
are filled from the row margins `q` and the column margins `n` by natural subtraction, which
reads a negative difference as `0`. -/
def completeTable (r c : ℕ) (q : Fin (r + 1) → ℕ) (n : Fin (c + 1) → ℕ)
    (block : Matrix (Fin r) (Fin c) ℕ) : Matrix (Fin (r + 1)) (Fin (c + 1)) ℕ :=
  fun a b => if ha : a.val < r then
    if hb : b.val < c then block ⟨a.val, ha⟩ ⟨b.val, hb⟩
    else q a - ∑ j, block ⟨a.val, ha⟩ j
  else if hb : b.val < c then n b - ∑ i, block i ⟨b.val, hb⟩
  else q a - ∑ j, (n j.castSucc - ∑ i, block i j)

/-- All `r` by `c` blocks with entries in `0, …, N`. -/
def freeBlocks (N r c : ℕ) : Finset (Matrix (Fin r) (Fin c) (Fin (N + 1))) :=
  univ

/-- Complete all bounded free-cell candidates and retain precisely the compatible tables. -/
noncomputable def enumerateTables (N r c : ℕ) (q : Fin (r + 1) → ℕ)
    (n : Fin (c + 1) → ℕ) : Finset (Matrix (Fin (r + 1)) (Fin (c + 1)) ℕ) := by
  classical
  exact ((freeBlocks N r c).image fun block =>
    completeTable r c q n (fun a b => block a b)).filter fun t => HasMargins (r + 1) (c + 1) t q n

/-- Correctness of the fixed-margin enumeration: for margins `q` and `n` that each sum to `N`,
the tables with those margins are exactly those `enumerateTables N r c q n` returns, and each is
the completion of its own upper-left block. -/
def EnumerationSpec (r c : ℕ) : Prop :=
  ∀ (N : ℕ) (q : Fin (r + 1) → ℕ) (n : Fin (c + 1) → ℕ),
    (∑ a, q a = N) → (∑ b, n b = N) →
    (∀ t, HasMargins (r + 1) (c + 1) t q n ↔ t ∈ enumerateTables N r c q n) ∧
    (∀ t, HasMargins (r + 1) (c + 1) t q n →
      completeTable r c q n (fun a b => t a.castSucc b.castSucc) = t)

/-- **Quaternary score and its generalized hypergeometric null.** For a fixed regulator with
putative positive direction, predictions partition `N` genes into up, down, unsigned, and
unregulated groups (rows `0`–`3`) of sizes `q`. Observations have fixed counts `n` of up, down, and
unchanged genes (columns `0`–`2`). Uniform observation labelings induce the
product-of-row-multinomials table mass divided by the multinomial count of all labelings. These
masses normalize, and the inclusive upper tail gives the significance of any table score.

The integer quaternary score specializes to enrichment when both signed groups are empty
and to correctness when the unsigned group is empty. In the unsigned-only case enrichment
has the hypergeometric law `hypergeometricReal N (q 2) (n 0 + n 1)`, with zero mass outside
its support, and for `k ≤ n 0 + n 1` its mass at `k` is
`C(q 2, k) C(q 3, n 0 + n 1 - k) / C(N, n 0 + n 1)`. Pooling gives the two-by-two table
used by Fisher's exact test, with margins `(q 2, q 3)` and `(n 0 + n 1, n 2)`.

For the `2 × 2`, `2 × 3`, `3 × 3` and `4 × 3` tables of the pooled enrichment, unpooled
unsigned, correctness and quaternary cases, the tables with given margins are exactly the
margin-compatible completions of their upper-left blocks, and each is the completion of its
own block. Fixed counts must sum to `N`; this also ensures that the uniform-labeling space
is nonempty, including the empty-population case.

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
    EnumerationSpec 1 1 ∧ EnumerationSpec 1 2 ∧ EnumerationSpec 2 2 ∧ EnumerationSpec 3 2

end WantedExt.Biology.QuaternaryScoreWanted
