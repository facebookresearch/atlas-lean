/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.KKL.KKLfromHC
import CSLibExt.Complexity.BooleanFunctions.KKL.WalshPartialSum
import MathlibExt.Algebra.Order.BigOperators.LargestTerms

/-!
# Best m-term Walsh approximation of a fitness landscape

A fitness landscape on `L` biallelic loci is a function `W : {0, 1}^L → ℝ` on the genotypes. Its
epistatic coefficient at an index `h ∈ {0, 1}^L` is the Walsh–Fourier coefficient
`E_W(h) = Ŵ(S_h)` at the support `S_h = {i : h_i = 1}` of `h`. A subsetting approximation keeps the
coefficients indexed by a set `K` of indices,

`W^{(K)}(g) = ∑_{h ∈ K} (-1)^{g · h} E_W(h)`.

Its sum of squares `∑_g (W(g) - W^{(K)}(g))²` is `2^L` times the sum of the squares of the
discarded coefficients, so among the sets `K` of `m` indices it is smallest exactly for those
holding `m` coefficients largest in absolute value.

## Main definitions

* `Domains.Biology.PopulationGenetics.SparseWalshApproximation.epistaticCoeff`: the epistatic
  coefficient `E_W(h)`.
* `Domains.Biology.PopulationGenetics.SparseWalshApproximation.subsettingApprox`: the subsetting
  approximation `W^{(K)}`.

## Main results

* `Domains.Biology.PopulationGenetics.SparseWalshApproximation.best_m_term_walsh_approximation`:
  **Best m-term Walsh approximation**.

## Implementation notes

The loci form a finite type `ι`, and a genotype or an index is a function `ι → Bool`, with `true`
for `1`. The epistatic coefficient is `StatMech.Probability.khc_fourierCoeff` at the support of
the index. The sum of squares is computed with `StatMech.Probability.khc_sum_sq_sub_walshPartialSum`
and compared with `Finset.forall_sum_compl_sq_le_iff_forall_abs_le`.

## References

* D. M. Weinreich, Y. Lan, J. Jaffe and R. B. Heckendorn, "The influence of higher-order epistasis
  on biological fitness landscape topography", *J. Stat. Phys.* 172 (2018) 208–225, read in its
  open-access full text on Europe PMC (PMC5986866), which has no page numbers: Sect. 2.2, Eq. (1);
  Sect. 2.3; Appendix, Theorems 1 and 2.
-/

@[expose] public section

open Finset StatMech.Probability

namespace Domains.Biology.PopulationGenetics.SparseWalshApproximation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Epistatic coefficient of a fitness landscape.** For a fitness landscape `W : {0, 1}^ι → ℝ` on
the genotypes and an index `h ∈ {0, 1}^ι`, the Walsh–Fourier coefficient

`E_W(h) = Ŵ(S_h) = 2^{-|ι|} ∑_g (-1)^{g · h} W(g)`

of `W` at the support `S_h = {i : h_i = 1}` of `h`, where `g · h` is the number of loci `i` with
`g_i = h_i = 1`. A genotype or an index is a function `ι → Bool`, with `true` for `1`.

Source: D. M. Weinreich, Y. Lan, J. Jaffe and R. B. Heckendorn, *J. Stat. Phys.* 172 (2018),
Sect. 2.2, Eq. (1), read on Europe PMC (PMC5986866), which has no page numbers. -/
noncomputable def epistaticCoeff (W : (ι → Bool) → ℝ) (h : ι → Bool) : ℝ :=
  khc_fourierCoeff W {i | h i = true}

/-- **Subsetting approximation of a fitness landscape.** For a fitness landscape
`W : {0, 1}^ι → ℝ` and a finite set `K` of indices `h ∈ {0, 1}^ι`, the landscape

`W^{(K)}(g) = ∑_{h ∈ K} (-1)^{g · h} E_W(h)`,

where `g · h` is the number of loci `i` with `g_i = h_i = 1` and `E_W(h)` is the epistatic
coefficient of `W` at `h`.

Source: D. M. Weinreich, Y. Lan, J. Jaffe and R. B. Heckendorn, *J. Stat. Phys.* 172 (2018),
Sect. 2.3, read on Europe PMC (PMC5986866), which has no page numbers. -/
noncomputable def subsettingApprox (W : (ι → Bool) → ℝ) (K : Finset (ι → Bool))
    (g : ι → Bool) : ℝ :=
  ∑ h ∈ K, (-1) ^ #{i | g i = true ∧ h i = true} * epistaticCoeff W h

-- The support `S_h = {i : h_i = 1}`, as a bijection between indices and subsets of loci.
private def supportEquiv : (ι → Bool) ≃ Finset ι where
  toFun h := {i | h i = true}
  invFun S i := decide (i ∈ S)
  left_inv h := by funext i; simp
  right_inv S := by ext i; simp

-- The sign `(-1)^{g · h}` is the Walsh character of the support of `h`.
private theorem neg_one_pow_eq_walshChar (g h : ι → Bool) :
    (-1 : ℝ) ^ #{i | g i = true ∧ h i = true} = khc_walshChar (supportEquiv h) g := by
  rw [khc_walshChar_eq_neg_one_pow, supportEquiv, Equiv.coe_fn_mk, filter_filter]
  simp_rw [and_comm]

-- The sum of squares of a subsetting approximation is `2^L` times the discarded sum.
private theorem sum_sq_sub_subsettingApprox (W : (ι → Bool) → ℝ) (K : Finset (ι → Bool)) :
    ∑ g, (W g - subsettingApprox W K g) ^ 2 =
      2 ^ Fintype.card ι * ∑ h ∈ Kᶜ, epistaticCoeff W h ^ 2 := by
  have hmap : (K.map supportEquiv.toEmbedding)ᶜ = Kᶜ.map supportEquiv.toEmbedding := by
    ext S
    obtain ⟨h, rfl⟩ := supportEquiv.surjective S
    simp
  have happrox : ∀ g, subsettingApprox W K g = ∑ S ∈ K.map supportEquiv.toEmbedding,
      khc_fourierCoeff W S * khc_walshChar S g := fun g => by
    rw [subsettingApprox, sum_map]
    refine sum_congr rfl fun h _ => ?_
    rw [neg_one_pow_eq_walshChar, mul_comm]
    rfl
  simp_rw [happrox]
  rw [khc_sum_sq_sub_walshPartialSum, hmap, sum_map]
  rfl

/-- **Best m-term Walsh approximation.** Let `W : {0, 1}^ι → ℝ` be a fitness landscape with
epistatic coefficients `E_W(h)`, let `m` be a natural number, and write
`err(K) = ∑_g (W(g) - W^{(K)}(g))²` for the sum of squares of the subsetting approximation
`W^{(K)}`. Then:

1. `err(K) = 2^{|ι|} ∑_{h ∉ K} E_W(h)²` for every set `K` of indices;
2. a set `K` of `m` indices satisfies `err(K) ≤ err(K')` for every set `K'` of `m` indices if and
   only if `|E_W(h')| ≤ |E_W(h)|` for all `h ∈ K` and `h' ∉ K`;
3. if `m ≤ 2^{|ι|}`, there is a set `K` of `m` indices with `|E_W(h')| ≤ |E_W(h)|` for all
   `h ∈ K` and `h' ∉ K`;
4. for every natural number `k`, the set `K_k` of the indices `h` with `|S_h| ≤ k` satisfies
   `err(K_k) ≤ err(K')` for every set `K'` with as many indices as `K_k` if and only if
   `|E_W(h')| ≤ |E_W(h)|` for all `h ∈ K_k` and `h' ∉ K_k`.

The source's version: Weinreich, Lan, Jaffe and Heckendorn's Theorem 2 says that the subsetting
approximation "that minimizes the sum of squares distance to function W is the one whose"
coefficient vector "uses the m largest components in absolute value", and Sect. 2.3 says that the
distance "is minimized for given m if and only if" the approximation uses them.

Source: D. M. Weinreich, Y. Lan, J. Jaffe and R. B. Heckendorn, "The influence of higher-order
epistasis on biological fitness landscape topography", *J. Stat. Phys.* 172 (2018) 208–225, read on
Europe PMC (PMC5986866), which has no page numbers: Appendix, Theorem 1 for item 1 and Theorem 2
for item 2, with Sect. 2.3 for both directions of item 2. Derived here: items 3 and 4. -/
theorem best_m_term_walsh_approximation (W : (ι → Bool) → ℝ) (m : ℕ) :
    (∀ K : Finset (ι → Bool), ∑ g, (W g - subsettingApprox W K g) ^ 2 =
      2 ^ Fintype.card ι * ∑ h ∈ Kᶜ, epistaticCoeff W h ^ 2) ∧
    (∀ K : Finset (ι → Bool), #K = m →
      ((∀ K' : Finset (ι → Bool), #K' = m →
          ∑ g, (W g - subsettingApprox W K g) ^ 2 ≤ ∑ g, (W g - subsettingApprox W K' g) ^ 2) ↔
        ∀ h ∈ K, ∀ h' ∉ K, |epistaticCoeff W h'| ≤ |epistaticCoeff W h|)) ∧
    (m ≤ 2 ^ Fintype.card ι → ∃ K : Finset (ι → Bool), #K = m ∧
      ∀ h ∈ K, ∀ h' ∉ K, |epistaticCoeff W h'| ≤ |epistaticCoeff W h|) ∧
    (∀ k : ℕ, let Kk : Finset (ι → Bool) := {h | #{i | h i = true} ≤ k}
      (∀ K' : Finset (ι → Bool), #K' = #Kk →
          ∑ g, (W g - subsettingApprox W Kk g) ^ 2 ≤ ∑ g, (W g - subsettingApprox W K' g) ^ 2) ↔
        ∀ h ∈ Kk, ∀ h' ∉ Kk, |epistaticCoeff W h'| ≤ |epistaticCoeff W h|) := by
  have hpos : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  -- comparing sums of squares is comparing discarded sums
  have hopt : ∀ K : Finset (ι → Bool),
      ((∀ K' : Finset (ι → Bool), #K' = #K →
          ∑ g, (W g - subsettingApprox W K g) ^ 2 ≤ ∑ g, (W g - subsettingApprox W K' g) ^ 2) ↔
        ∀ h ∈ K, ∀ h' ∉ K, |epistaticCoeff W h'| ≤ |epistaticCoeff W h|) := fun K => by
    rw [← forall_sum_compl_sq_le_iff_forall_abs_le]
    refine forall_congr' fun K' => imp_congr_right fun _ => ?_
    rw [sum_sq_sub_subsettingApprox, sum_sq_sub_subsettingApprox, mul_le_mul_iff_right₀ hpos]
  refine ⟨sum_sq_sub_subsettingApprox W, fun K hK => hK ▸ hopt K, fun hm => ?_,
    fun k => hopt _⟩
  exact exists_card_eq_forall_le (fun h => |epistaticCoeff W h|) (by simpa using hm)

end Domains.Biology.PopulationGenetics.SparseWalshApproximation
