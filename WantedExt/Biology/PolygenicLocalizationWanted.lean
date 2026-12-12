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

For standardized causal effects `β₁, …, β_m` of `m` common SNPs and a proportion `p`, the
*localization size* `M_p` of a ranking of the SNPs is the smallest number `k` such that the `k`
top-ranked SNPs causally explain at least the fraction `p` of the common-SNP heritability `∑ βᵢ²`.
For the oracle ranking, which orders the SNPs by decreasing `βᵢ²`, it is the oracle localization
size `M_p*`. `oracleLocalizationSize_le_localizationSize` states that, for effects not all zero
and `0 < p ≤ 1`, every ranking has `M_p ≥ M_p*`, with equality for every ranking by decreasing
`βᵢ²`.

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

/-- The localization size `M_p` of a ranking `s` of `m` SNPs with effects `β₁, …, β_m`, for a
proportion `p`. The ranking is a bijection `s` from the positions `0, …, m - 1` to the SNPs, so
that `s(j)` is the SNP of rank `j + 1`, and `M_p` is the smallest natural number `k` with
`(∑_{j < k} β_{s(j)}²) / ∑ᵢ βᵢ² ≥ p`; for `k ≥ m` the numerator sums over all `m` SNPs. For
`0 < p ≤ 1` and effects that are not all zero, `k = m` qualifies, so `M_p ≤ m`. If no `k`
qualifies (`p > 1`, or all effects zero and `p > 0`, the ratio being `0` as `x / 0 = 0`), then
`M_p = 0`.

Source: O. Weissbrod, F. Hormozdiari, C. Benner et al., "Functionally informed fine-mapping and
polygenic localization of complex trait heritability", Nature Genetics 52 (2020), 1355–1363,
https://doi.org/10.1038/s41588-020-00735-5; Online Methods, "Polygenic localization", the
definition of `M_p` for a possibly non-optimal ranking `s'`. -/
noncomputable def localizationSize {m : ℕ} (β : Fin m → ℝ) (p : ℝ) (s : Equiv.Perm (Fin m)) :
    ℕ :=
  sInf {k : ℕ | p ≤ (∑ j with j.val < k, β (s j) ^ 2) / ∑ i, β i ^ 2}

/-- A ranking `s` of `m` SNPs with effects `β₁, …, β_m` (a bijection from the positions
`0, …, m - 1` to the SNPs) is an oracle ranking when `β_{s(a)}² ≥ β_{s(b)}²` whenever `a ≤ b`: it
lists the SNPs by decreasing squared effect, in any order among SNPs with equal `βᵢ²`.

Source: O. Weissbrod, F. Hormozdiari, C. Benner et al., "Functionally informed fine-mapping and
polygenic localization of complex trait heritability", Nature Genetics 52 (2020), 1355–1363,
https://doi.org/10.1038/s41588-020-00735-5; Online Methods, "Polygenic localization", the ranking
`s₁, …, s_m` with `β_{s₁}² ≥ β_{s₂}² ≥ … ≥ β_{s_m}²`. -/
def IsOracleRanking {m : ℕ} (β : Fin m → ℝ) (s : Equiv.Perm (Fin m)) : Prop :=
  ∀ a b : Fin m, a ≤ b → β (s b) ^ 2 ≤ β (s a) ^ 2

/-- The canonical oracle ranking of `m` SNPs with effects `β₁, …, β_m`: the ranking by decreasing
`βᵢ²` that lists SNPs with equal `βᵢ²` in increasing index order. It makes the oracle localization
size `oracleLocalizationSize` a definition without a choice;
`oracleLocalizationSize_le_localizationSize` states that every ranking by decreasing `βᵢ²` gives
the same localization size.

Source: O. Weissbrod, F. Hormozdiari, C. Benner et al., "Functionally informed fine-mapping and
polygenic localization of complex trait heritability", Nature Genetics 52 (2020), 1355–1363,
https://doi.org/10.1038/s41588-020-00735-5; Online Methods, "Polygenic localization". -/
noncomputable def oracleRanking {m : ℕ} (β : Fin m → ℝ) : Equiv.Perm (Fin m) :=
  Tuple.sort fun i => -(β i) ^ 2

/-- The oracle localization size `M_p*` of `m` SNPs with effects `β₁, …, β_m`, for a proportion
`p`: the localization size of the ranking `s` by decreasing `βᵢ²` that lists SNPs with equal `βᵢ²`
in increasing index order, that is, the smallest natural number `k` with
`(∑_{j < k} β_{s(j)}²) / ∑ᵢ βᵢ² ≥ p`, or `0` if there is none (with `x / 0 = 0`).

Source: O. Weissbrod, F. Hormozdiari, C. Benner et al., "Functionally informed fine-mapping and
polygenic localization of complex trait heritability", Nature Genetics 52 (2020), 1355–1363,
https://doi.org/10.1038/s41588-020-00735-5; Online Methods, "Polygenic localization", the
definition of `M_p*`.

Source claims: Results, "Polygenic localization of 49 complex traits": "We note that $M_{50\%}$
relies on an empirical ranking and is thus larger than the size of the smallest set of SNPs
causally explaining 50% of common SNP heritability, denoted as $M^*_{50\%}$
($M_{50\%} \ge M^*_{50\%}$)." -/
noncomputable def oracleLocalizationSize {m : ℕ} (β : Fin m → ℝ) (p : ℝ) : ℕ :=
  localizationSize β p (oracleRanking β)

/-- **Localization under an estimated ranking is at least the oracle size.** Let `β₁, …, β_m` be
the standardized causal effects of `m` SNPs, not all zero, and let `0 < p ≤ 1`. For a ranking `s`
of the SNPs (a bijection from the positions `0, …, m - 1` to the SNPs), let `M_p(s)` be the
smallest natural number `k` with `(∑_{j < k} β_{s(j)}²) / ∑ᵢ βᵢ² ≥ p`, and let `M_p*` be `M_p(s)`
for the ranking `s` by decreasing `βᵢ²` that lists SNPs with equal `βᵢ²` in increasing index
order. Then `M_p* ≤ M_p(s)` for every ranking `s`, and `M_p(s) = M_p*` for every ranking `s` with
`β_{s(a)}² ≥ β_{s(b)}²` whenever `a ≤ b`, whatever its order among SNPs with equal `βᵢ²`.

The hypotheses on `β` and `p` are the source's; the statement does not need them. If `p ≤ 0`,
then `k = 0` qualifies for every ranking. If `p > 0` and either `p > 1` or all effects are zero
(the ratio is then `0`, as `x / 0 = 0`), then no `k` qualifies, and the minimum is read as `0`.
Either way every `M_p(s)` is `0`.

Source: O. Weissbrod, F. Hormozdiari, C. Benner et al., "Functionally informed fine-mapping and
polygenic localization of complex trait heritability", Nature Genetics 52 (2020), 1355–1363,
https://doi.org/10.1038/s41588-020-00735-5; Online Methods, "Polygenic localization", which
states "`M_p ≥ M_p*` by construction". The source does not prove that every ranking by decreasing
`βᵢ²` gives the same `M_p`, whatever its order among SNPs with equal `βᵢ²`. -/
theorem_wanted oracleLocalizationSize_le_localizationSize {m : ℕ} (β : Fin m → ℝ)
    (_hβ : ∃ i, β i ≠ 0) (p : ℝ) (_hp : 0 < p) (_hp1 : p ≤ 1) (s : Equiv.Perm (Fin m)) :
    oracleLocalizationSize β p ≤ localizationSize β p s ∧
      (IsOracleRanking β s → localizationSize β p s = oracleLocalizationSize β p)

end WantedExt.Biology.PolygenicLocalizationWanted
