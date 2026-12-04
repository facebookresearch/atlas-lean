/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Filtering.KmerSpectrumFilter
public meta import CSLibExt.Bioinformatics.Filtering.KmerSpectrumFilter
public import Mathlib.Data.Fin.VecNotation
public meta import Mathlib.Data.Fin.VecNotation

/-!
# k-mer spectrum bound tests

DNA strings are lists over `Fin 4`, with `A = 0`, `C = 1`, `G = 2` and `T = 3`.

Executed fixtures: the `2`-mer spectrum of `ACGTAC`, its `pos` (`6 - 2 + 1 = 5`) and `neg`, the
`0`-mer and `6`-mer spectra, and a string shorter than `k`, where `pos` is `0` and not `n - k + 1`;
Observation 1 attained by a substitution (`AAAAA`, `AACAA`, for `k = 2` and `k = 3`) and by a
deletion (`AACAA`, `AAAA`); Observation 2 for the substring `CGT` of `ACGTAC`, whose other
difference is positive; Lemma 1 attained by `ACGT` against `TTACCTTT`, which holds `ACCT` at edit
distance `1` while `ACGT` and `TTACCTTT` are at edit distance `5`; the filter discarding
`ACGTACGT` against `TTTTTTTT` at `d = 1`, and against `TTTTTTTT` and `GGGGGGGG` at once through
the sum of their spectra, and not discarding `AC` against `CA` at `d = 0` with `k = 1` although
they are at edit distance `2`. For `k = 0` the bounds fail: `A` and the empty string are at edit
distance `1` while their `0`-mer spectra differ by `1`, and `A` is a substring of `A`, at edit
distance `1` from `AA`, while `pos` of the difference of the `0`-mer spectra of `AA` and `A` is
`1 > 0 · 1`. Closed checks: the theorems, and three clauses of `semiGlobal_spectrum_bound`,
instantiated on these strings.
-/

@[expose] public section

open Cslib.Algorithms.Lean Cslib.Bioinformatics.Filtering.KmerSpectrumFilter

namespace CSLibExtTest.Bioinformatics.Filtering.KmerSpectrumFilter

/-- `ACGTAC`. -/
def acgtac : List (Fin 4) := [0, 1, 2, 3, 0, 1]

-- `AC` occurs twice, `CG` once and `CA` not at all.
#guard spectrum 2 acgtac ![0, 1] = 2
#guard spectrum 2 acgtac ![1, 2] = 1
#guard spectrum 2 acgtac ![1, 0] = 0
-- The five windows `AC`, `CG`, `GT`, `TA`, `AC`: `pos = 6 - 2 + 1`, and no entry is negative.
#guard pos (spectrum 2 acgtac) = 5
#guard neg (spectrum 2 acgtac) = 0
-- `k = 0`: seven empty windows; `k = n`: one window.
#guard spectrum 0 acgtac ![] = 7
#guard pos (spectrum 6 acgtac) = 1
-- A string shorter than `k` has no window: `pos = 0`, while `n - k + 1 = 2 - 4 + 1 = -1`.
#guard pos (spectrum 4 ([0, 1] : List (Fin 2))) = 0

example : pos (spectrum 2 acgtac) = 6 - 2 + 1 := pos_spectrum (by decide)

/-- `AAAAA`. -/
def a₅ : List (Fin 4) := [0, 0, 0, 0, 0]

/-- `AACAA`: one substitution from `AAAAA`. -/
def aacaa : List (Fin 4) := [0, 0, 1, 0, 0]

/-- `AAAA`: one deletion from `AACAA`. -/
def a₄ : List (Fin 4) := [0, 0, 0, 0]

-- Observation 1 attained by a substitution: `pos = k d` and `neg = -k d` for `d = 1`.
#guard (editDistance a₅ aacaa).ret.distance = 1
#guard pos (spectrum 2 a₅ - spectrum 2 aacaa) = 2
#guard neg (spectrum 2 a₅ - spectrum 2 aacaa) = -2
#guard pos (spectrum 3 a₅ - spectrum 3 aacaa) = 3
#guard neg (spectrum 3 a₅ - spectrum 3 aacaa) = -3
-- Observation 1 attained by a deletion: `AC` and `CA` are lost, one `AA` is gained.
#guard (editDistance aacaa a₄).ret.distance = 1
#guard pos (spectrum 2 aacaa - spectrum 2 a₄) = 2
#guard neg (spectrum 2 aacaa - spectrum 2 a₄) = -1

example : pos (spectrum 2 a₅ - spectrum 2 aacaa) ≤ 2 * (editDistance a₅ aacaa).ret.distance :=
  pos_spectrum_sub_le (by decide) a₅ aacaa

example : -(2 * (editDistance aacaa a₄).ret.distance : ℤ) ≤
    neg (spectrum 2 aacaa - spectrum 2 a₄) :=
  le_neg_spectrum_sub (by decide) aacaa a₄

/-- `CGT`, a substring of `ACGTAC`. -/
def cgt : List (Fin 4) := [1, 2, 3]

-- Observation 2: the substring's windows all occur in the string; the other difference keeps
-- the windows `AC`, `TA`, `AC` of `ACGTAC` that `CGT` lacks.
#guard neg (spectrum 2 acgtac - spectrum 2 cgt) = 0
#guard pos (spectrum 2 acgtac - spectrum 2 cgt) = 3

example : neg (spectrum 2 acgtac - spectrum 2 cgt) = 0 :=
  neg_spectrum_sub_eq_zero_of_isInfix 2 ⟨[0], [0, 1], rfl⟩

/-- `ACGT`. -/
def acgt : List (Fin 4) := [0, 1, 2, 3]

/-- `TTACCTTT`, which holds `ACCT`, one substitution from `ACGT`. -/
def ttaccttt : List (Fin 4) := [3, 3, 0, 1, 1, 3, 3, 3]

/-- `ACCT`. -/
def acct : List (Fin 4) := [0, 1, 1, 3]

-- Lemma 1 attained: `CG` and `GT` are missing from `TTACCTTT`, and `pos = 2 = k d` for the
-- substring `ACCT`, while the edit distance to the whole string is `5`.
#guard (editDistance acgt acct).ret.distance = 1
#guard (editDistance acgt ttaccttt).ret.distance = 5
#guard pos (spectrum 2 acgt - spectrum 2 ttaccttt) = 2

example : pos (spectrum 2 acgt - spectrum 2 ttaccttt) ≤ 2 * (editDistance acgt acct).ret.distance :=
  pos_spectrum_sub_le_of_isInfix (by decide) acgt ⟨[3, 3], [3, 3], rfl⟩

/-- `ACGTACGT`. -/
def acgtacgt : List (Fin 4) := [0, 1, 2, 3, 0, 1, 2, 3]

/-- `TTTTTTTT`. -/
def t₈ : List (Fin 4) := [3, 3, 3, 3, 3, 3, 3, 3]

-- The filter discards `ACGTACGT` against `TTTTTTTT` at `d = 1`: `pos = 7 > 2 · 1`.
#guard pos (spectrum 2 acgtacgt - spectrum 2 t₈) = 7

example : ¬∃ sstar, sstar <:+: t₈ ∧ (editDistance acgtacgt sstar).ret.distance ≤ 1 :=
  not_exists_isInfix_editDistance_le ⟨2, by decide, by decide⟩

/-- `GGGGGGGG`. -/
def g₈ : List (Fin 4) := [2, 2, 2, 2, 2, 2, 2, 2]

-- One comparison with the sum of the spectra of `TTTTTTTT` and `GGGGGGGG` discards both.
#guard pos (spectrum 2 acgtacgt - (spectrum 2 t₈ + spectrum 2 g₈)) = 7

example : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
    ¬∃ sstar, sstar <:+: ![t₈, g₈] i ∧ (editDistance acgtacgt sstar).ret.distance ≤ 1 :=
  not_exists_isInfix_editDistance_le_of_sum _ _ ⟨2, by decide, by decide⟩

-- The filter only discards: `AC` and `CA` have the same `1`-mer spectrum, so it keeps them for
-- `k = 1` and `d = 0`, though no substring of `CA` is `AC`; `k = 2` discards them.
#guard pos (spectrum 1 ([0, 1] : List (Fin 4)) - spectrum 1 [1, 0]) = 0
#guard pos (spectrum 2 ([0, 1] : List (Fin 4)) - spectrum 2 [1, 0]) = 1
#guard (editDistance ([0, 1] : List (Fin 4)) [1, 0]).ret.distance = 2

-- `k = 0`: `A` and the empty string are at edit distance `1`, yet the difference of their
-- `0`-mer spectra has `pos = 1 > 0 · 1`; so Observation 1 needs `k ≥ 1`.
#guard (editDistance ([0] : List (Fin 4)) []).ret.distance = 1
#guard pos (spectrum 0 ([0] : List (Fin 4)) - spectrum 0 []) = 1
-- `k = 0`: `A`, a substring of `A`, is at edit distance `1` from `AA`, yet the difference of the
-- `0`-mer spectra of `AA` and `A` has `pos = 1 > 0 · 1`; so the filter needs `k ≥ 1`.
#guard (editDistance ([0, 0] : List (Fin 4)) [0]).ret.distance = 1
#guard pos (spectrum 0 ([0, 0] : List (Fin 4)) - spectrum 0 [0]) = 1

-- The page's statement, instantiated.
example : pos (spectrum 3 a₅ - spectrum 3 aacaa) ≤ 3 * (editDistance a₅ aacaa).ret.distance :=
  ((semiGlobal_spectrum_bound (α := Fin 4)).2.1 a₅ aacaa _ rfl 3 (by decide)).1

example : neg (spectrum 2 acgtac - spectrum 2 cgt) = 0 :=
  (semiGlobal_spectrum_bound (α := Fin 4)).2.2.1 cgt acgtac ⟨[0], [0, 1], rfl⟩ 2

example : ¬∃ sstar, sstar <:+: t₈ ∧ (editDistance acgtacgt sstar).ret.distance ≤ 1 :=
  (semiGlobal_spectrum_bound (α := Fin 4)).2.2.2.2 acgtacgt t₈ 1 ⟨2, by decide, by decide⟩

end CSLibExtTest.Bioinformatics.Filtering.KmerSpectrumFilter
