/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Filtering.QGramLemma
public import MathlibExt.Combinatorics.Words.UnmarkedFactorPigeonhole
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Error-free cores of ε-matches and q-hits

A pairwise local alignment of length `n` is a list of `n` columns, each a match, a substitution,
an insertion or a deletion (`Column`); the last three are error columns (`Column.isError`), and
`errorCount A` counts them. For `ε > 0` and a minimal length `n₀`, an ε-match is an alignment of
length `n ≥ n₀` with at most `ε n` error columns (`IsEpsMatch`), that is, error rate at most `ε`.
Matches score `+1` and errors `p = 1 - 1/ε` (`errorScore`, `score`); an ε-X-drop is a nonempty
run of consecutive columns with score at most `X p` (`HasEpsXDrop`).

An ε-match of length `n` has at most `k = ⌊ε n⌋` errors, which cut its at least `n - k` match
columns into at most `k + 1` error-free runs, so it has an error-free run of length at least
`l(n, ε) = ⌈(n - k)/(k + 1)⌉` (`seedLength`). With `n₁` the least length that allows one more
error than `n₀` (`nextLength`), the minimum of `l(n, ε)` over `n ≥ n₀` is
`s_min = min(l(n₀, ε), l(n₁, ε))` (`sMin`, `isLeast_sMin`). An ε-core of an alignment is a
segment with score at least `s_min` (`IsEpsCore`). A `q`-hit of an alignment is a run of `q`
consecutive match columns, recorded by its offset (`qHits`).

This file formalizes these notions on the columns of one alignment, Lemma 1 of the source, and
the part of Lemma 2 that turns `q`-hits with `q = s_min` into ε-cores. The SWIFT parallelogram
guarantee, maximality among overlapping ε-matches of two sequences and the full-sensitivity
theorem of the verification algorithm are not formalized here.

## Main definitions

* `Column`, `Column.isError`, `errorCount`: alignment columns and error columns.
* `IsEpsMatch`, `errorScore`, `score`, `HasEpsXDrop`: ε-matches, the ε-scoring scheme and
  ε-X-drops.
* `seedLength`, `nextLength`, `sMin`: the seed length `l(n, ε)`, the length `n₁` and `s_min`.
* `IsEpsCore`, `qHits`: ε-cores and the offsets of the `q`-hits of an alignment.

## Main results

* `seedLength_le_seedLength_of_floor_eq`, `monotone_seedLength_ceil_div`,
  `not_monotone_seedLength`: `l(·, ε)` is nondecreasing between consecutive error counts, its
  values at the first lengths allowing `k` errors are nondecreasing in `k` for `ε ≤ 1`, and it
  is not monotone for `ε = 1/10`.
* `isLeast_nextLength`, `isLeast_sMin`: `n₁` is the least such length and `s_min` is the
  minimum of `l(n, ε)` over `n ≥ n₀`.
* `exists_errorFree_infix_sMin` (Lemma 1): every ε-match has an error-free segment of length at
  least `s_min`, which is an ε-core.
* `isEpsCore_append_error_replicate`: an ε-core may contain an error column.
* `length_add_one_le_card_qHits_add_mul`: the `q`-gram lemma for alignments.
* `card_qHits_sMin_pos`, `exists_errorFree_infix_of_qHits` (Lemma 2, `q`-hit part).
* `hasEpsXDrop_replicate`, `not_hasEpsXDrop_replicate`: runs of error columns and ε-X-drops.

## References

* B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC Bioinformatics
  12 (Suppl. 9) (2011) S15, Methods, https://doi.org/10.1186/1471-2105-12-S9-S15
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.EpsilonMatchCores

open Cslib.Bioinformatics.Filtering.QGramLemma (qGram sub_add_one_le_card_qGram_eq_add_mul)

/-- **Columns of a pairwise alignment.** A column of a pairwise alignment is a match column, a
substitution column, an insertion column or a deletion column.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definitions and overview of
algorithm", first paragraph, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
inductive Column where
  | «match»
  | substitution
  | insertion
  | deletion
  deriving DecidableEq

/-- **Error columns.** A column is an error column when it is a substitution, an insertion or a
deletion column; a match column is not an error column.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definitions and overview of
algorithm", first paragraph, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
def Column.isError : Column → Bool
  | .«match» => false
  | .substitution => true
  | .insertion => true
  | .deletion => true

/-- **Number of error columns of an alignment.** For an alignment $A$, a list of columns, this is
the number of error columns of $A$, counted with multiplicity.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definitions and overview of
algorithm", first paragraph, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
def errorCount (A : List Column) : ℕ :=
  A.countP Column.isError

/-- **ε-match.** For a real $\varepsilon$ and a natural number $n_0$, an alignment $A$ of length
$n$ with $e$ error columns is an ε-match when $n \ge n_0$ and $e \le \varepsilon n$. The
second condition is the bound $e / n \le \varepsilon$ of the source on the error rate,
multiplied out by $n$. The source takes $\varepsilon > 0$.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definitions and overview of
algorithm", first paragraph, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
def IsEpsMatch (ε : ℝ) (n₀ : ℕ) (A : List Column) : Prop :=
  n₀ ≤ A.length ∧ (errorCount A : ℝ) ≤ ε * A.length

/-- **Error score of the ε-scoring scheme.** For a real $\varepsilon$, an error column scores
$p = 1 - 1/\varepsilon$; with Lean's convention $1/0 = 0$, $p = 1$ at $\varepsilon = 0$.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definitions and overview of
algorithm", X-drop paragraph, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
noncomputable def errorScore (ε : ℝ) : ℝ :=
  1 - 1 / ε

/-- **Score of an alignment under the ε-scoring scheme.** For a real $\varepsilon$ and an
alignment $A$ with $m$ match columns and $e$ error columns, the score is
$m + e\,p$ with $p = 1 - 1/\varepsilon$: every match scores $+1$ and every error $p$.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definitions and overview of
algorithm", X-drop paragraph, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
noncomputable def score (ε : ℝ) (A : List Column) : ℝ :=
  (A.countP (fun c => !c.isError) : ℝ) + errorScore ε * errorCount A

/-- **ε-X-drop.** For reals $\varepsilon$ and $X$, an alignment $A$ has an ε-X-drop when some
nonempty run $u$ of consecutive columns of $A$ (a factor, `u <:+: A`) has score at most $X p$,
with $p = 1 - 1/\varepsilon$ the error score: a drop worth $X$ errors.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definitions and overview of
algorithm", X-drop paragraph and Fig. 3, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
def HasEpsXDrop (ε X : ℝ) (A : List Column) : Prop :=
  ∃ u, u <:+: A ∧ u ≠ [] ∧ score ε u ≤ X * errorScore ε

/-- **Seed length $l(n, \varepsilon)$.** For a natural number $n$ and a real $\varepsilon$, with
$k = \lfloor \varepsilon n \rfloor$ (Lean's `Nat.floor`, $0$ for $\varepsilon n < 0$), this is
$l(n, \varepsilon) = \lceil (n - k)/(k + 1) \rceil$, computed in $\mathbb{R}$ and rounded up by
`Nat.ceil`, which gives $0$ when $n < k$.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definition and existence of
ε-cores", proof of Lemma 1, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
noncomputable def seedLength (n : ℕ) (ε : ℝ) : ℕ :=
  ⌈((n : ℝ) - ⌊ε * n⌋₊) / (⌊ε * n⌋₊ + 1)⌉₊

/-- **The length $n_1$ after $n_0$.** For a natural number $n_0$ and a real
$\varepsilon$, with $k_0 = \lfloor \varepsilon n_0 \rfloor$, this is
$n_1 = \lceil (k_0 + 1)/\varepsilon \rceil$ (Lean's `Nat.ceil`). With Lean's conventions it is
$0$ when $\varepsilon \le 0$.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definition and existence of
ε-cores", definition of $n_1$, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
noncomputable def nextLength (n₀ : ℕ) (ε : ℝ) : ℕ :=
  ⌈((⌊ε * n₀⌋₊ : ℝ) + 1) / ε⌉₊

/-- **Minimal seed length $s_{\min}$.** For a real $\varepsilon$ and a natural number $n_0$, this
is $s_{\min} = \min(l(n_0, \varepsilon), l(n_1, \varepsilon))$, where $l$ is `seedLength` and
$n_1$ is `nextLength n₀ ε`.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definition and existence of
ε-cores", displayed definition of $s_{\min}$, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
noncomputable def sMin (ε : ℝ) (n₀ : ℕ) : ℕ :=
  min (seedLength n₀ ε) (seedLength (nextLength n₀ ε) ε)

/-- **ε-core.** For a real $\varepsilon$, a natural number $n_0$ and alignments $M$ and $c$,
$c$ is an ε-core of $M$ when $c$ is a run of consecutive columns of $M$ (`c <:+: M`) whose
score is at least $s_{\min}$ (`sMin ε n₀`). The source applies it to ε-matches $M$.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definition and existence of
ε-cores", first paragraph, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
def IsEpsCore (ε : ℝ) (n₀ : ℕ) (M c : List Column) : Prop :=
  c <:+: M ∧ (sMin ε n₀ : ℝ) ≤ score ε c

/-- **Offsets of the $q$-hits of an alignment.** For a natural number $q$ and an alignment
$A = A_0 \cdots A_{n-1}$, this is the set of offsets $i \in \{0, \dots, n - q\}$ such that the
columns $A_i, \dots, A_{i+q-1}$ are all match columns, read through the $q$-grams `qGram` of
the column word $A$. It is empty when $q > n$.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Filtering phase", first paragraph,
https://doi.org/10.1186/1471-2105-12-S9-S15 -/
def qHits (q : ℕ) (A : List Column) : Finset (Fin (A.length + 1 - q)) :=
  {i | qGram A.get q i = fun _ => Column.«match»}

/-! ### Error-free columns -/

private theorem isError_match : Column.isError .«match» = false := rfl

private theorem not_isError_iff {x : Column} : (!x.isError) = true ↔ x = .«match» := by
  cases x <;> simp [Column.isError]

private theorem countP_not_not_isError (A : List Column) :
    A.countP (fun a => !!a.isError) = errorCount A := by
  simp [errorCount]

private theorem errorCount_le_floor {ε : ℝ} {n₀ : ℕ} {M : List Column}
    (hM : IsEpsMatch ε n₀ M) : errorCount M ≤ ⌊ε * M.length⌋₊ :=
  Nat.le_floor hM.2

/-- **Score of an error-free alignment.** For a real $\varepsilon$ and an alignment $c$ all of
whose columns are match columns, the score of $c$ is its length.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definition and existence of
ε-cores", proof of Lemma 1, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
theorem score_eq_length_of_forall_eq_match (ε : ℝ) {c : List Column}
    (hc : ∀ x ∈ c, x = .«match») : score ε c = c.length := by
  have h0 : errorCount c = 0 := by
    rw [errorCount, List.countP_eq_zero]
    intro a ha
    rw [hc a ha]
    simp [Column.isError]
  have h1 : c.countP (fun a => !a.isError) = c.length := by
    rw [List.countP_eq_length]
    intro a ha
    rw [hc a ha]
    simp [Column.isError]
  simp [score, h0, h1]

/-- **Error-free segments of length at least $s_{\min}$ are ε-cores.** Let $\varepsilon$ be a
real, $n_0$ a natural number and $M$ an alignment. A run $c$ of consecutive columns of $M$ whose
columns are all match columns and whose length is at least $s_{\min}$ is an ε-core of $M$.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definition and existence of
ε-cores", proof of Lemma 1, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
theorem isEpsCore_of_forall_eq_match {ε : ℝ} {n₀ : ℕ} {M c : List Column} (hcM : c <:+: M)
    (hc : ∀ x ∈ c, x = .«match») (hlen : sMin ε n₀ ≤ c.length) : IsEpsCore ε n₀ M c :=
  ⟨hcM, by rw [score_eq_length_of_forall_eq_match ε hc]; exact_mod_cast hlen⟩

/-! ### The seed length -/

/-- The bound `⌈(n - k)/(k + 1)⌉` of the pigeonhole step. -/
private noncomputable def bnd (n k : ℕ) : ℕ :=
  ⌈((n : ℝ) - k) / (k + 1)⌉₊

private theorem seedLength_eq_bnd (n : ℕ) (ε : ℝ) : seedLength n ε = bnd n ⌊ε * n⌋₊ := rfl

private theorem bnd_mono_left {n n' : ℕ} (k : ℕ) (h : n ≤ n') : bnd n k ≤ bnd n' k := by
  apply Nat.ceil_mono
  have : (n : ℝ) ≤ n' := by exact_mod_cast h
  have hk : (0 : ℝ) < k + 1 := by positivity
  rw [div_le_div_iff_of_pos_right hk]
  linarith

private theorem bnd_anti_right (n : ℕ) {k k' : ℕ} (h : k ≤ k') : bnd n k' ≤ bnd n k := by
  apply Nat.ceil_mono
  have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1) (sub_nonneg.mpr hk)]

private theorem bnd_ceil_div_le_succ (ε : ℝ) (k : ℕ) :
    bnd ⌈(k : ℝ) / ε⌉₊ k ≤ bnd ⌈((k + 1 : ℕ) : ℝ) / ε⌉₊ (k + 1) := by
  set m := bnd ⌈((k + 1 : ℕ) : ℝ) / ε⌉₊ (k + 1) with hm
  have h1 : ((⌈((k + 1 : ℕ) : ℝ) / ε⌉₊ : ℝ) - ((k + 1 : ℕ) : ℝ)) / (((k + 1 : ℕ) : ℝ) + 1) ≤ m :=
    Nat.le_ceil _
  have hB1 : ((k + 1 : ℕ) : ℝ) / ε ≤ ⌈((k + 1 : ℕ) : ℝ) / ε⌉₊ := Nat.le_ceil _
  rw [div_le_iff₀ (by positivity)] at h1
  push_cast at h1 hB1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hA : ((k : ℝ) + 1) * ε⁻¹ ≤ m * ((k : ℝ) + 1 + 1) + k + 1 := by
    rw [← div_eq_mul_inv]
    linarith
  have hB : (k : ℝ) * ε⁻¹ ≤ m * ((k : ℝ) + 1) + k := by
    have h3 := mul_le_mul_of_nonneg_left hA hk0
    have h2 : ((k : ℝ) + 1) * ((k : ℝ) * ε⁻¹) ≤ ((k : ℝ) + 1) * (m * ((k : ℝ) + 1) + k) := by
      nlinarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hC : ⌈(k : ℝ) / ε⌉₊ ≤ m * (k + 1) + k := by
    rw [Nat.ceil_le, div_eq_mul_inv]
    push_cast
    linarith
  change ⌈((⌈(k : ℝ) / ε⌉₊ : ℝ) - k) / ((k : ℝ) + 1)⌉₊ ≤ m
  rw [Nat.ceil_le, div_le_iff₀ (by positivity)]
  have : ((⌈(k : ℝ) / ε⌉₊ : ℕ) : ℝ) ≤ ((m * (k + 1) + k : ℕ) : ℝ) := by exact_mod_cast hC
  push_cast at this
  linarith

private theorem monotone_bnd_ceil_div (ε : ℝ) :
    Monotone fun k : ℕ => bnd ⌈(k : ℝ) / ε⌉₊ k :=
  monotone_nat_of_le_succ fun k => bnd_ceil_div_le_succ ε k

/-- **The seed length is nondecreasing for a fixed error bound.** Let $\varepsilon$ be a real and
$n \le n'$ natural numbers with $\lfloor \varepsilon n \rfloor = \lfloor \varepsilon n' \rfloor$.
Then $l(n, \varepsilon) \le l(n', \varepsilon)$: between two lengths that allow the same number
of errors the seed length does not decrease.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definition and existence of
ε-cores", proof of Lemma 1 and Fig. 5, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
theorem seedLength_le_seedLength_of_floor_eq {ε : ℝ} {n n' : ℕ} (hnn : n ≤ n')
    (hk : ⌊ε * n⌋₊ = ⌊ε * n'⌋₊) : seedLength n ε ≤ seedLength n' ε := by
  rw [seedLength_eq_bnd, seedLength_eq_bnd, hk]
  exact bnd_mono_left _ hnn

/-- **The successive minima of the seed length do not decrease.** Let $\varepsilon$ be a real
with $0 < \varepsilon \le 1$. The values $l(\lceil k/\varepsilon \rceil, \varepsilon)$ of the seed
length at the least lengths $\lceil k/\varepsilon \rceil$ that allow $k$ errors are
nondecreasing in $k$.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definition and existence of
ε-cores", proof of Lemma 1 and Fig. 5, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
theorem monotone_seedLength_ceil_div {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Monotone fun k : ℕ => seedLength ⌈(k : ℝ) / ε⌉₊ ε := by
  have hfl (k : ℕ) : ⌊ε * ⌈(k : ℝ) / ε⌉₊⌋₊ = k := by
    have hk0 : (0 : ℝ) ≤ k / ε := by positivity
    have hle : (k : ℝ) / ε ≤ ⌈(k : ℝ) / ε⌉₊ := Nat.le_ceil _
    have hlt : (⌈(k : ℝ) / ε⌉₊ : ℝ) < k / ε + 1 := Nat.ceil_lt_add_one hk0
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · rw [div_le_iff₀ hε] at hle
      linarith
    · have : ε * (⌈(k : ℝ) / ε⌉₊ : ℝ) < ε * (k / ε + 1) := mul_lt_mul_of_pos_left hlt hε
      rw [mul_add, mul_div_cancel₀ _ hε.ne'] at this
      linarith
  intro a b hab
  simp only [seedLength_eq_bnd, hfl]
  exact monotone_bnd_ceil_div ε hab

/-- **The seed length is not monotone.** For $\varepsilon = 1/10$ the seed length
$n \mapsto l(n, \varepsilon)$ is not monotone: $l(29, 1/10) = 9 > 7 = l(30, 1/10)$.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definition and existence of
ε-cores", proof of Lemma 1 and Fig. 5, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
theorem not_monotone_seedLength : ¬ Monotone fun n => seedLength n (1 / 10) := by
  intro h
  have h1 := h (show 29 ≤ 30 by norm_num)
  have e29 : seedLength 29 (1 / 10) = 9 := by
    have hf : ⌊(1 / 10 : ℝ) * (29 : ℕ)⌋₊ = 2 := by
      rw [Nat.floor_eq_iff (by norm_num)]
      norm_num
    rw [seedLength, hf, Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have e30 : seedLength 30 (1 / 10) = 7 := by
    have hf : ⌊(1 / 10 : ℝ) * (30 : ℕ)⌋₊ = 3 := by
      rw [Nat.floor_eq_iff (by norm_num)]
      norm_num
    rw [seedLength, hf, Nat.ceil_eq_iff (by norm_num)]
    norm_num
  simp only [e29, e30] at h1
  omega

private theorem lt_nextLength {ε : ℝ} (hε : 0 < ε) (n₀ : ℕ) : n₀ < nextLength n₀ ε := by
  rw [nextLength, Nat.lt_ceil, lt_div_iff₀ hε]
  have := Nat.lt_floor_add_one (ε * n₀)
  linarith

private theorem floor_succ_le_floor_nextLength {ε : ℝ} (hε : 0 < ε) (n₀ : ℕ) :
    ⌊ε * n₀⌋₊ + 1 ≤ ⌊ε * nextLength n₀ ε⌋₊ := by
  apply Nat.le_floor
  have h := Nat.le_ceil (((⌊ε * n₀⌋₊ : ℝ) + 1) / ε)
  rw [div_le_iff₀ hε] at h
  rw [nextLength]
  push_cast
  linarith

private theorem nextLength_le {ε : ℝ} (hε : 0 < ε) {n₀ n : ℕ}
    (hn : ⌊ε * n₀⌋₊ + 1 ≤ ⌊ε * n⌋₊) : nextLength n₀ ε ≤ n := by
  rw [nextLength, Nat.ceil_le, div_le_iff₀ hε]
  have h1 : ((⌊ε * n₀⌋₊ + 1 : ℕ) : ℝ) ≤ ⌊ε * n⌋₊ := by exact_mod_cast hn
  have h2 : (⌊ε * n⌋₊ : ℝ) ≤ ε * n := Nat.floor_le (by positivity)
  push_cast at h1
  linarith

/-- **$n_1$ is the least length allowing one more error than $n_0$.** Let $\varepsilon > 0$ be a
real and $n_0$ a natural number. Then $n_1$ (`nextLength n₀ ε`) is the least natural number $n$
with $n > n_0$ and $\lfloor \varepsilon n \rfloor \ge \lfloor \varepsilon n_0 \rfloor + 1$.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definition and existence of
ε-cores", definition of $n_1$, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
theorem isLeast_nextLength {ε : ℝ} (hε : 0 < ε) (n₀ : ℕ) :
    IsLeast {n | n₀ < n ∧ ⌊ε * n₀⌋₊ + 1 ≤ ⌊ε * n⌋₊} (nextLength n₀ ε) :=
  ⟨⟨lt_nextLength hε n₀, floor_succ_le_floor_nextLength hε n₀⟩,
    fun _ hn => nextLength_le hε hn.2⟩

/-- **$s_{\min}$ bounds the seed length beyond $n_0$.** Let $\varepsilon > 0$ be a real and
$n_0 \le n$ natural numbers. Then $s_{\min} \le l(n, \varepsilon)$.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definition and existence of
ε-cores", proof of Lemma 1, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
theorem sMin_le_seedLength {ε : ℝ} (hε : 0 < ε) {n₀ n : ℕ} (hn : n₀ ≤ n) :
    sMin ε n₀ ≤ seedLength n ε := by
  by_cases hlt : n < nextLength n₀ ε
  · have hfl : ⌊ε * n⌋₊ = ⌊ε * n₀⌋₊ := by
      apply le_antisymm
      · have h1 := Nat.lt_ceil.mp hlt
        rw [lt_div_iff₀ hε] at h1
        have h2 : ε * n < (⌊ε * n₀⌋₊ + 1 : ℕ) := by push_cast; linarith
        exact Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr h2)
      · apply Nat.floor_mono
        have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
    exact (min_le_left _ _).trans (seedLength_le_seedLength_of_floor_eq hn hfl.symm)
  · push Not at hlt
    refine (min_le_right _ _).trans ?_
    set k₀ := ⌊ε * n₀⌋₊ with hk₀
    have hk1 : k₀ + 1 ≤ ⌊ε * n⌋₊ := (floor_succ_le_floor_nextLength hε n₀).trans
      (Nat.floor_mono (by
        have : ((nextLength n₀ ε : ℕ) : ℝ) ≤ n := by exact_mod_cast hlt
        nlinarith))
    have hb : ⌈(⌊ε * n⌋₊ : ℝ) / ε⌉₊ ≤ n := by
      rw [Nat.ceil_le, div_le_iff₀ hε]
      have := Nat.floor_le (show (0 : ℝ) ≤ ε * n by positivity)
      linarith
    have hn1 : nextLength n₀ ε = ⌈((k₀ + 1 : ℕ) : ℝ) / ε⌉₊ := by
      rw [nextLength]
      push_cast
      rfl
    calc seedLength (nextLength n₀ ε) ε
        = bnd (nextLength n₀ ε) ⌊ε * nextLength n₀ ε⌋₊ := seedLength_eq_bnd _ _
      _ ≤ bnd (nextLength n₀ ε) (k₀ + 1) :=
          bnd_anti_right _ (floor_succ_le_floor_nextLength hε n₀)
      _ = bnd ⌈((k₀ + 1 : ℕ) : ℝ) / ε⌉₊ (k₀ + 1) := by rw [hn1]
      _ ≤ bnd ⌈(⌊ε * n⌋₊ : ℝ) / ε⌉₊ ⌊ε * n⌋₊ := monotone_bnd_ceil_div ε hk1
      _ ≤ bnd n ⌊ε * n⌋₊ := bnd_mono_left _ hb
      _ = seedLength n ε := (seedLength_eq_bnd _ _).symm

/-- **$s_{\min}$ is the minimum of the seed length over $n \ge n_0$.** Let $\varepsilon > 0$ be a
real and $n_0$ a natural number. Then $s_{\min} = \min(l(n_0, \varepsilon), l(n_1, \varepsilon))$
is the least value of $l(n, \varepsilon)$ over all natural numbers $n \ge n_0$.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definition and existence of
ε-cores", proof of Lemma 1, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
theorem isLeast_sMin {ε : ℝ} (hε : 0 < ε) (n₀ : ℕ) :
    IsLeast ((fun n => seedLength n ε) '' Set.Ici n₀) (sMin ε n₀) := by
  refine ⟨?_, ?_⟩
  · rcases min_choice (seedLength n₀ ε) (seedLength (nextLength n₀ ε) ε) with h | h
    · exact ⟨n₀, Set.mem_Ici.mpr le_rfl, h.symm⟩
    · exact ⟨nextLength n₀ ε, (lt_nextLength hε n₀).le, h.symm⟩
  · rintro _ ⟨n, hn, rfl⟩
    exact sMin_le_seedLength hε hn

/-! ### Lemma 1 -/

/-- **Error-free segments of length $l(n, \varepsilon)$.** Let $\varepsilon$ be a real, $n_0$ a
natural number and $M$ an ε-match of length $n$. Then $M$ has a run of consecutive columns, all
match columns, of length at least $l(n, \varepsilon)$.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definition and existence of
ε-cores", proof of Lemma 1, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
theorem exists_errorFree_infix_seedLength {ε : ℝ} {n₀ : ℕ} {M : List Column}
    (hM : IsEpsMatch ε n₀ M) :
    ∃ c, c <:+: M ∧ (∀ x ∈ c, x = .«match») ∧ seedLength M.length ε ≤ c.length := by
  have hcount : M.countP (fun a => !!a.isError) ≤ ⌊ε * M.length⌋₊ := by
    rw [countP_not_not_isError]
    exact errorCount_le_floor hM
  obtain ⟨u, hu, hgood, hlen⟩ :=
    List.exists_infix_forall_length_le_of_countP_le (fun a : Column => !a.isError) hcount
  refine ⟨u, hu, fun x hx => not_isError_iff.mp (hgood x hx), ?_⟩
  rw [seedLength, Nat.ceil_le, div_le_iff₀ (by positivity)]
  have : (M.length : ℝ) ≤ ⌊ε * M.length⌋₊ + (⌊ε * M.length⌋₊ + 1) * u.length := by
    exact_mod_cast hlen
  linarith

/-- **Lemma 1: every ε-match contains an ε-core.** Let $\varepsilon > 0$ be a real, $n_0$ a
natural number and $M$ an ε-match. Then $M$ has a run $c$ of consecutive columns, all match
columns, of length at least $s_{\min}$, and $c$ is an ε-core of $M$.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definition and existence of
ε-cores", Lemma 1 and its proof, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
theorem exists_errorFree_infix_sMin {ε : ℝ} (hε : 0 < ε) {n₀ : ℕ} {M : List Column}
    (hM : IsEpsMatch ε n₀ M) :
    ∃ c, c <:+: M ∧ (∀ x ∈ c, x = .«match») ∧ sMin ε n₀ ≤ c.length ∧ IsEpsCore ε n₀ M c := by
  obtain ⟨c, hc, hfree, hlen⟩ := exists_errorFree_infix_seedLength hM
  have h := (sMin_le_seedLength hε hM.1).trans hlen
  exact ⟨c, hc, hfree, h, isEpsCore_of_forall_eq_match hc hfree h⟩

/-! ### ε-cores with an error column -/

/-- **Score after one error column and further matches.** Let $\varepsilon$ be a real, $c$ an
alignment, $x$ an error column and $j$ a natural number. Appending $x$ and then $j$ match
columns to $c$ adds $p + j$ to the score, where $p = 1 - 1/\varepsilon$.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Step 1: ε-core identification" and
Fig. 6, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
theorem score_append_error_replicate (ε : ℝ) (c : List Column) {x : Column}
    (hx : x.isError = true) (j : ℕ) :
    score ε (c ++ x :: List.replicate j .«match») = score ε c + errorScore ε + j := by
  simp [score, errorCount, List.countP_append, List.countP_replicate, hx, isError_match]
  ring

/-- **An ε-core may contain an error.** Let $\varepsilon$ be a real, $n_0$ a natural number and
$M$ an alignment. Let $c$ be an alignment of match columns of length at least $s_{\min}$, $x$ an
error column and $j$ a natural number with $j \ge 1/\varepsilon - 1$, such that $c$ followed by
$x$ and $j$ match columns is a run of consecutive columns of $M$. Then that run is an ε-core of
$M$.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Step 1: ε-core identification" and
Fig. 6, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
theorem isEpsCore_append_error_replicate {ε : ℝ} {n₀ : ℕ} {M c : List Column}
    (hc : ∀ y ∈ c, y = .«match») (hlen : sMin ε n₀ ≤ c.length) {x : Column}
    (hx : x.isError = true) {j : ℕ} (hj : 1 / ε - 1 ≤ j)
    (hM : c ++ x :: List.replicate j .«match» <:+: M) :
    IsEpsCore ε n₀ M (c ++ x :: List.replicate j .«match») := by
  refine ⟨hM, ?_⟩
  rw [score_append_error_replicate ε c hx j, score_eq_length_of_forall_eq_match ε hc,
    errorScore]
  have : (sMin ε n₀ : ℝ) ≤ c.length := by exact_mod_cast hlen
  linarith

/-! ### `q`-hits -/

private theorem hammingDist_get_match (A : List Column) :
    hammingDist A.get (fun _ => Column.«match») = errorCount A := by
  induction A with
  | nil => simp [hammingDist, errorCount]
  | cons a t ih =>
    simp only [hammingDist, Finset.card_filter] at ih ⊢
    change (∑ i : Fin (t.length + 1), if (a :: t).get i ≠ Column.«match» then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, ne_eq, ite_not] at ih ⊢
    rw [ih]
    cases a <;> simp [errorCount, List.countP_cons, Column.isError, Nat.add_comm]

/-- **The $q$-gram lemma for alignments.** Let $q$ be a natural number and $A$ an alignment of
length $n$ with $e$ error columns. Then $A$ has at least $n + 1 - q(e + 1)$ $q$-hits:
$n + 1 \le h + q(e + 1)$, where $h$ is the number of offsets of $q$-hits of $A$.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Filtering phase", first paragraph,
https://doi.org/10.1186/1471-2105-12-S9-S15 -/
theorem length_add_one_le_card_qHits_add_mul (q : ℕ) (A : List Column) :
    A.length + 1 ≤ (qHits q A).card + q * (errorCount A + 1) := by
  by_cases hq : q ≤ A.length
  · have h := sub_add_one_le_card_qGram_eq_add_mul (x := A.get)
      (y := fun _ => Column.«match») hq (le_of_eq (hammingDist_get_match A))
    have e : (qHits q A).card =
        (Finset.univ.filter fun i => qGram A.get q i = qGram (fun _ => Column.«match») q i).card :=
      rfl
    rw [e, Nat.mul_add, Nat.mul_one, Nat.mul_comm q]
    omega
  · have h0 := Finset.card_le_univ (qHits q A)
    simp only [Fintype.card_fin] at h0
    have : A.length + 1 ≤ q := by omega
    have : q ≤ q * (errorCount A + 1) := Nat.le_mul_of_pos_right q (Nat.succ_pos _)
    omega

private theorem seedLength_mul_le (n : ℕ) (ε : ℝ) : seedLength n ε * (⌊ε * n⌋₊ + 1) ≤ n := by
  rw [seedLength_eq_bnd]
  set k := ⌊ε * n⌋₊
  by_cases hkn : k ≤ n
  · have hx : (0 : ℝ) ≤ ((n : ℝ) - k) / (k + 1) := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hkn
      apply div_nonneg <;> linarith
    have hlt : (bnd n k : ℝ) < ((n : ℝ) - k) / (k + 1) + 1 := Nat.ceil_lt_add_one hx
    have hk : (0 : ℝ) < k + 1 := by positivity
    have h2 : (bnd n k : ℝ) * (k + 1) < n + 1 := by
      have := mul_lt_mul_of_pos_right hlt hk
      rw [add_mul, div_mul_cancel₀ _ hk.ne'] at this
      linarith
    have : bnd n k * (k + 1) < n + 1 := by exact_mod_cast h2
    omega
  · have : bnd n k = 0 := by
      rw [bnd, Nat.ceil_eq_zero]
      have : (n : ℝ) < k := by exact_mod_cast (not_le.mp hkn)
      apply div_nonpos_of_nonpos_of_nonneg <;> [linarith; positivity]
    simp [this]

/-- **Every ε-match has many $q$-hits for $q = s_{\min}$.** Let $\varepsilon > 0$ be a real,
$n_0$ a natural number and $M$ an ε-match of length $n$, and put $q = s_{\min}$ and
$k = \lfloor \varepsilon n \rfloor$. Then the number $h$ of offsets of $q$-hits of $M$ satisfies
$n + 1 \le h + q(k + 1)$, and $q(k + 1) \le n$; so $M$ has at least $n + 1 - q(k + 1) \ge 1$
$q$-hits.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, sections "Filtering phase" (first paragraph)
and "Definition and existence of ε-cores" (Lemma 1),
https://doi.org/10.1186/1471-2105-12-S9-S15 -/
theorem length_add_one_le_card_qHits_sMin {ε : ℝ} (hε : 0 < ε) {n₀ : ℕ} {M : List Column}
    (hM : IsEpsMatch ε n₀ M) :
    M.length + 1 ≤ (qHits (sMin ε n₀) M).card + sMin ε n₀ * (⌊ε * M.length⌋₊ + 1) ∧
      sMin ε n₀ * (⌊ε * M.length⌋₊ + 1) ≤ M.length := by
  constructor
  · have h := length_add_one_le_card_qHits_add_mul (sMin ε n₀) M
    have := Nat.mul_le_mul_left (sMin ε n₀) (Nat.add_le_add_right (errorCount_le_floor hM) 1)
    omega
  · exact (Nat.mul_le_mul_right _ (sMin_le_seedLength hε hM.1)).trans (seedLength_mul_le _ _)

/-- **Every ε-match has a $q$-hit for $q = s_{\min}$.** Let $\varepsilon > 0$ be a real, $n_0$ a
natural number and $M$ an ε-match. Then $M$ has at least one $q$-hit for $q = s_{\min}$.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, sections "Filtering phase" (first paragraph)
and "Definition and existence of ε-cores" (Lemma 1),
https://doi.org/10.1186/1471-2105-12-S9-S15 -/
theorem card_qHits_sMin_pos {ε : ℝ} (hε : 0 < ε) {n₀ : ℕ} {M : List Column}
    (hM : IsEpsMatch ε n₀ M) : 0 < (qHits (sMin ε n₀) M).card := by
  have h := length_add_one_le_card_qHits_sMin hε hM
  omega

/-- **Lemma 2: $q$-hits with $q = s_{\min}$ give ε-cores.** Let $\varepsilon$ be a real, $n_0$ a
natural number, $M$ an alignment and $I$ a run of consecutive columns of $M$ (in the source, the
intersection of a SWIFT hit with an ε-match $M$). Let $\tau > 0$ be a natural number such that
$I$ has at least $\tau$ $q$-hits for $q = s_{\min}$. Then $I$ has a run $c$ of consecutive
columns, all match columns, of length at least $s_{\min}$, and $c$ is an ε-core of $M$.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definition and existence of
ε-cores", Lemma 2 and its proof, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
theorem exists_errorFree_infix_of_qHits {ε : ℝ} {n₀ : ℕ} {I M : List Column} (hIM : I <:+: M)
    {τ : ℕ} (hτ : 0 < τ) (hhits : τ ≤ (qHits (sMin ε n₀) I).card) :
    ∃ c, c <:+: I ∧ (∀ x ∈ c, x = .«match») ∧ sMin ε n₀ ≤ c.length ∧ IsEpsCore ε n₀ M c := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le hτ hhits)
  have hi' : qGram I.get (sMin ε n₀) i = fun _ => Column.«match» := (Finset.mem_filter.mp hi).2
  have hiq : (i : ℕ) + sMin ε n₀ ≤ I.length := by have := i.2; omega
  have hcI : (I.drop i).take (sMin ε n₀) <:+: I :=
    (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  have hlen : ((I.drop i).take (sMin ε n₀)).length = sMin ε n₀ := by
    simp only [List.length_take, List.length_drop]
    omega
  have hfree : ∀ x ∈ (I.drop i).take (sMin ε n₀), x = .«match» := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have hjq : j < sMin ε n₀ := by omega
    have := congrFun hi' ⟨j, hjq⟩
    simpa [qGram, List.getElem_take, List.getElem_drop] using this
  exact ⟨_, hcI, hfree, hlen.ge, isEpsCore_of_forall_eq_match (hcI.trans hIM) hfree hlen.ge⟩

/-! ### ε-X-drops -/

/-- **A run of $X$ error columns is an ε-X-drop.** Let $\varepsilon$ be a real, $x$ an error
column and $X > 0$ a natural number. Then the alignment of $X$ copies of $x$ has an ε-X-drop: its
score is exactly $X p$.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definitions and overview of
algorithm", X-drop paragraph, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
theorem hasEpsXDrop_replicate (ε : ℝ) {x : Column} (hx : x.isError = true) {X : ℕ}
    (hX : 0 < X) : HasEpsXDrop ε X (List.replicate X x) := by
  refine ⟨List.replicate X x, List.infix_refl _, ?_, le_of_eq ?_⟩
  · simp only [ne_eq, List.replicate_eq_nil_iff]
    omega
  · simp [score, errorCount, List.countP_replicate, hx, mul_comm]

/-- **A shorter run of error columns is no ε-X-drop.** Let $\varepsilon$ be a real with
$0 < \varepsilon < 1$, $x$ an error column, $m$ a natural number and $X$ a real with $m < X$.
Then the alignment of $m$ copies of $x$ has no ε-X-drop.

Source: B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC
Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definitions and overview of
algorithm", X-drop paragraph, https://doi.org/10.1186/1471-2105-12-S9-S15 -/
theorem not_hasEpsXDrop_replicate {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {x : Column}
    (hx : x.isError = true) {m : ℕ} {X : ℝ} (hm : (m : ℝ) < X) :
    ¬ HasEpsXDrop ε X (List.replicate m x) := by
  rintro ⟨u, hu, -, hs⟩
  have hu' : u = List.replicate u.length x :=
    List.eq_replicate_of_mem fun b hb => List.eq_of_mem_replicate (hu.subset hb)
  have hlen : u.length ≤ m := by simpa using hu.length_le
  have hp : errorScore ε < 0 := by
    have : 1 < 1 / ε := by rw [lt_div_iff₀ hε]; linarith
    rw [errorScore]
    linarith
  have hsc : score ε u = u.length * errorScore ε := by
    rw [hu']
    simp [score, errorCount, List.countP_replicate, hx, mul_comm]
  rw [hsc] at hs
  have hum : (u.length : ℝ) ≤ m := by exact_mod_cast hlen
  nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_le_of_lt hum hm)) hp]

end Domains.Biology.ComputationalBiology.EpsilonMatchCores
