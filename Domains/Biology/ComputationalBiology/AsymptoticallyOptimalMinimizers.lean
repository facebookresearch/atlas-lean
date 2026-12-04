/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.UniversalSetMinimizers

/-!
# Universal sets and asymptotically optimal minimizer density

Let `α` be an alphabet of size `σ ≥ 2` and fix a window size `w ≥ 1`. For every word length `k`,
a local scheme picks one of the `w` consecutive `k`-mers of each window of `w + k - 1` characters,
and its density is the limit of the expected fraction of selected positions on a uniformly random
string. A universal set `U` of `k`-mers meets every window, an order on `k`-mers is compatible with
`U` when it ranks every element of `U` before every `k`-mer outside `U`, and `β_w(D_{k,σ})` is the
least size of a universal set.

The single theorem `universalSets_minimizerDensity` states:

* every density `d` of a local scheme satisfies `1 / w ≤ d ≤ 1`;
* a minimizers scheme compatible with a universal set `U`, stated as the base mod-minimizer
  `modMinimizer (t := k)`, has a density `d ≤ |U| / σ ^ k` (Lemma 1 of the source);
* `β_w(D_{k,σ}) ≥ σ ^ k / w` (Proposition 1 of the source);
* there are universal sets `U_k` with `|U_k| / σ ^ k → 1 / w`, and injective orders compatible with
  them whose minimizers schemes have densities tending to `1 / w` (Theorem 1 of the source, stated
  there for even alphabets).

## References

* G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
  *Bioinformatics* 34(13) (2018) i13–i22, Section 2.1, Lemma 1, Proposition 1 and Theorem 1.
  https://doi.org/10.1093/bioinformatics/bty258
-/

namespace Domains.Biology.ComputationalBiology.AsymptoticallyOptimalMinimizers

open Filter Topology
open MetaMathlibExt.Words Domains.Biology.ComputationalBiology.ModMinimizer
  Domains.Biology.ComputationalBiology.UniversalSetMinimizers

variable {α : Type*}

/-- **Universal sets and asymptotically optimal minimizer density.** For a finite alphabet `α` of
size `σ ≥ 2` and a window size `w ≥ 1`:

1. for every word length `k`, every local scheme `f` on windows of `w + k - 1` characters and every
   density `d` of `f`, `1 / w ≤ d ≤ 1`;
2. for every `k`, every universal set `U` of `k`-mers and every order `ord` compatible with `U`, the
   minimizers scheme `modMinimizer (t := k) hw ord` has a density `d` with `d ≤ |U| / σ ^ k`;
3. for every `k`, `β_w(D_{k,σ}) ≥ σ ^ k / w`;
4. there are universal sets `U_k`, injective orders `ord_k` on `k`-mers compatible with `U_k`, and
   densities `d_k` of the minimizers schemes `modMinimizer (t := k) hw ord_k` with
   `|U_k| / σ ^ k → 1 / w` and `d_k → 1 / w` as `k → ∞`.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Section 2.1.3 (trivial bounds), Lemma 1 (Sections 2.2.1
and 3.1, Eq. (1)), Proposition 1 (Section 3.1, Eq. (2)) and Theorem 1 (Sections 2.2.1 and 3.1.4,
Eq. (16), stated there for even alphabets). https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem universalSets_minimizerDensity [Fintype α] (hσ : 2 ≤ Fintype.card α) {w : ℕ}
    (hw : 0 < w) :
    (∀ (k : ℕ) (f : (Fin (w + k - 1) → α) → Fin w) (d : ℝ), HasDensity f d →
      1 / (w : ℝ) ≤ d ∧ d ≤ 1) ∧
    (∀ (k : ℕ) (U : Finset (Fin k → α)) (ord : (Fin k → α) → ℝ), IsUniversalSet w U →
      IsCompatible U ord →
        ∃ d, HasDensity (modMinimizer (k := k) hw ord) d ∧
          d ≤ U.card / (Fintype.card α : ℝ) ^ k) ∧
    (∀ k : ℕ, (Fintype.card α : ℝ) ^ k / w ≤ minUniversalSize α w k) ∧
    ∃ (U : ∀ k, Finset (Fin k → α)) (ord : ∀ k, (Fin k → α) → ℝ) (d : ℕ → ℝ),
      (∀ k, IsUniversalSet w (U k)) ∧ (∀ k, Function.Injective (ord k)) ∧
      (∀ k, IsCompatible (U k) (ord k)) ∧
      (∀ k, HasDensity (modMinimizer (k := k) hw (ord k)) (d k)) ∧
      Tendsto (fun k => ((U k).card : ℝ) / (Fintype.card α : ℝ) ^ k) atTop (𝓝 (1 / w)) ∧
      Tendsto d atTop (𝓝 (1 / w)) := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun k f d hd => ⟨one_div_le_of_hasDensity f hd, le_one_of_hasDensity f hd⟩,
    fun k U ord hU hc => exists_hasDensity_le hw hU hc,
    fun k => pow_div_le_minUniversalSize hw k, ?_⟩
  obtain ⟨U, hU, hlim⟩ := exists_isUniversalSet_tendsto hσ hw
  obtain ⟨ord, d, hinj, hc, hd, hdlim⟩ := exists_minimizerScheme_tendsto hw U hU hlim
  exact ⟨U, ord, d, hU, hinj, hc, hd, hlim, hdlim⟩

end Domains.Biology.ComputationalBiology.AsymptoticallyOptimalMinimizers
