/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Basic.Real.Basic

/-!
# Polygenic localization

For standardized causal effects `β₁, …, β_m` of `m` common SNPs, not all zero, and a proportion
`p ∈ (0, 1]`, the *localization size* `M_p` of a ranking of the SNPs is the smallest number `k`
such that the `k` top-ranked SNPs causally explain at least the fraction `p` of the common-SNP
heritability `∑ βᵢ²`. For the oracle ranking, which orders the SNPs by decreasing `βᵢ²`, it is
the oracle localization size `M_p*`; for every other ranking `M_p ≥ M_p*`.

The estimator PolyLoc, which ranks SNPs by posterior mean squared effects, re-estimates
`var[βᵢ]` in bins by stratified LD-score regression on an independent sample and so estimates
`M_p`, is a statistical procedure and is not formalized here.

Source: O. Weissbrod, F. Hormozdiari, C. Benner et al., "Functionally informed fine-mapping and
polygenic localization of complex trait heritability", Nature Genetics 52 (2020), 1355–1363,
https://doi.org/10.1038/s41588-020-00735-5: Results, "Polygenic localization of 49 complex
traits", and Online Methods, "Polygenic localization".
-/

@[expose] public section

namespace WantedExt.Biology.PolygenicLocalizationWanted

open Finset

/-- The localization size `M_p` of the ranking `s` of `m` SNPs with effects `β`: the smallest
integer `k` such that the `k` top-ranked SNPs `s 0, …, s (k - 1)` satisfy
`∑ βᵢ² / ∑ᵢ βᵢ² ≥ p`. The ranking `s` is a bijection from positions to SNPs, so that `s j` is the
SNP of rank `j + 1`. For `0 < p ≤ 1` and effects that are not all zero the set of such `k` contains
`m`, so the minimum exists; the empty set would give `0` (Lean's `sInf` convention).

Source: O. Weissbrod, F. Hormozdiari, C. Benner et al., "Functionally informed fine-mapping and
polygenic localization of complex trait heritability", Nature Genetics 52 (2020), 1355–1363,
https://doi.org/10.1038/s41588-020-00735-5; Online Methods, "Polygenic localization", the
definition of `M_p` for a possibly non-optimal ranking `s'`. -/
noncomputable def localizationSize {m : ℕ} (β : Fin m → ℝ) (p : ℝ) (s : Equiv.Perm (Fin m)) :
    ℕ :=
  sInf {k : ℕ | p ≤ (∑ j with j.val < k, β (s j) ^ 2) / ∑ i, β i ^ 2}

/-- The ranking `s` orders the SNPs by decreasing squared effect: `β (s a) ^ 2 ≥ β (s b) ^ 2` for
`a ≤ b`. Ties may be broken arbitrarily.

Source: O. Weissbrod, F. Hormozdiari, C. Benner et al., "Functionally informed fine-mapping and
polygenic localization of complex trait heritability", Nature Genetics 52 (2020), 1355–1363,
https://doi.org/10.1038/s41588-020-00735-5; Online Methods, "Polygenic localization", the ranking
`s₁, …, s_m` with `β_{s₁}² ≥ β_{s₂}² ≥ … ≥ β_{s_m}²`. -/
def IsOracleRanking {m : ℕ} (β : Fin m → ℝ) (s : Equiv.Perm (Fin m)) : Prop :=
  ∀ a b : Fin m, a ≤ b → β (s b) ^ 2 ≤ β (s a) ^ 2

/-- A canonical oracle ranking: the permutation that sorts the SNPs by decreasing squared effect
(ties are broken by `Tuple.sort`). It is used only to make the oracle localization size
`oracleLocalizationSize` a definition; the size does not depend on how ties are broken
(`oracleLocalizationSize_le_localizationSize`).

Source: O. Weissbrod, F. Hormozdiari, C. Benner et al., "Functionally informed fine-mapping and
polygenic localization of complex trait heritability", Nature Genetics 52 (2020), 1355–1363,
https://doi.org/10.1038/s41588-020-00735-5; Online Methods, "Polygenic localization". -/
noncomputable def oracleRanking {m : ℕ} (β : Fin m → ℝ) : Equiv.Perm (Fin m) :=
  Tuple.sort fun i => -(β i) ^ 2

/-- The oracle localization size `M_p*`: the localization size of the oracle ranking, the size of
the smallest set of SNPs causally explaining a fraction `p` of the common-SNP heritability.

Source: O. Weissbrod, F. Hormozdiari, C. Benner et al., "Functionally informed fine-mapping and
polygenic localization of complex trait heritability", Nature Genetics 52 (2020), 1355–1363,
https://doi.org/10.1038/s41588-020-00735-5; Online Methods, "Polygenic localization", the
definition of `M_p*`. -/
noncomputable def oracleLocalizationSize {m : ℕ} (β : Fin m → ℝ) (p : ℝ) : ℕ :=
  localizationSize β p (oracleRanking β)

/-- **Localization under an estimated ranking is at least the oracle size.** Let `β` be the
standardized causal effects of `m` SNPs, not all zero, and let `0 < p ≤ 1`. For every ranking `s`
of the SNPs, `M_p ≥ M_p*`, and the oracle ranking `oracleRanking β` and every other ranking by
decreasing squared effect give exactly `M_p*`.

The source writes "`M_p ≥ M_p*` by construction" and does not prove it; its text defines `M_p*`
for a ranking `s` by decreasing squared effects without stating that the value does not depend on
the choice among tied SNPs, which is part of the second conclusion here.

Source: O. Weissbrod, F. Hormozdiari, C. Benner et al., "Functionally informed fine-mapping and
polygenic localization of complex trait heritability", Nature Genetics 52 (2020), 1355–1363,
https://doi.org/10.1038/s41588-020-00735-5; Online Methods, "Polygenic localization". -/
theorem_wanted oracleLocalizationSize_le_localizationSize {m : ℕ} (β : Fin m → ℝ)
    (hβ : ∃ i, β i ≠ 0) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (s : Equiv.Perm (Fin m)) :
    oracleLocalizationSize β p ≤ localizationSize β p s ∧
      (IsOracleRanking β s → localizationSize β p s = oracleLocalizationSize β p)

end WantedExt.Biology.PolygenicLocalizationWanted
