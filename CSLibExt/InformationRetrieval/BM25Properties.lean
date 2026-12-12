/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.InformationRetrieval.BinaryIndependence
public import CSLibExt.InformationRetrieval.Scoring
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.Basic

import Lean.Elab.Tactic.NormCast
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Basic
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.NhdsWithin

/-!
# Shape properties of BM25 term scores

The BM25 term score with a nonnegative coefficient, a positive saturation
parameter and a positive length-normalization factor is concave in term
frequency on nonnegative frequencies, and, under the stated parameter
hypotheses, it is nonincreasing in document length: longer documents score no
higher, strictly lower when every factor is active, and the score is flat in
document length when the coefficient or the term frequency is zero or length
normalization is off. On the standard BM25 domain described in `Scoring`, with
positive coefficient `w`, the score is nonnegative and strictly below
`(k1 + 1) * w` at every nonnegative term frequency, and tends to that value as
term frequency tends to infinity.

As the saturation parameter `k` tends to `0` from above, one term score with
positive term frequency `0 < tf` tends to its coefficient (of any sign); at
`tf = 0` the score is identically zero. So a summed query score tends to the
sum of the coefficients of the query terms present in the document. With the
coefficients of a binary independence model, that limit is the retrieval
status value of the document's incidence vector, which ranks documents as the
model's posterior under the hypotheses of
`BinaryIndependenceModel.rankedAtLeast_posterior_eq`. The coefficients and the
retrieval status value come from the companion file with its fixed
half-smoothed RSJ convention and natural-logarithm base.

The binary-limit theorems (`k → 0⁺`) apply the total formula `bm25TermScore` to
real coefficients of any sign, outside the nonnegative-IDF convention of
`Scoring`. The half-smoothed RSJ weight is such a coefficient
(`rsj_eq_bimWeight`): it is negative for terms in more than half of the
documents (`rsj_neg_iff`), as the book notes for Eq. (11.31) in §11.4.3. The
concavity and document-length theorems keep their stated sign hypotheses on
the coefficient.

## Main declarations

* `bm25TermScore_concaveOn`: concavity in term frequency.
* `bm25TermScore_strict_saturation_and_tendsto`: strict saturation bound and
  limit as term frequency tends to infinity.
* `bm25TermScore_le_of_docLen_le`, `bm25TermScore_lt_of_docLen_lt`,
  `bm25TermScore_docLen_eq`: document-length effects.
* `tendsto_bm25TermScore_nhdsGT_zero`: one-term binary limit.
* `tendsto_sum_bm25TermScore_nhdsGT_zero`: query-sum binary limit.
* `tendsto_sum_bm25TermScore_coeff`: binary limit with BIM coefficients.

## References

* Christopher D. Manning, Prabhakar Raghavan and Hinrich Schütze,
  *Introduction to Information Retrieval*, Cambridge University Press (2008):
  Eq. (11.32) for the BM25 term weight and §11.3 for the binary independence
  model derivation and the retrieval status value behind the limit.
* Stephen Robertson and Hugo Zaragoza, "The Probabilistic Relevance
  Framework: BM25 and Beyond" (2009), for the probabilistic relevance
  framework at topic level, and §§3.4.2, 3.4.4–3.4.5 and 3.5.1 for the
  saturation of the term weight in term frequency.

The Lean definitions and proofs are original; the book is cited for the model
they formalize, and no code is adapted from another project.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology

namespace Cslib.InformationRetrieval

/-! ### Concavity in term frequency -/

/-- **Concavity in term frequency.** With a nonnegative coefficient `0 ≤ w`, a positive
saturation parameter `0 < k`, and a positive length-normalization factor
`0 < bm25LengthNorm b docLen avgLen`, the BM25 term score `tf ↦ bm25TermScore w tf k b docLen
avgLen` is concave on nonnegative term frequencies `Set.Ici 0`. -/
theorem bm25TermScore_concaveOn {w k b docLen avgLen : ℝ} (hw : 0 ≤ w) (hk : 0 < k)
    (hnorm : 0 < bm25LengthNorm b docLen avgLen) :
    ConcaveOn ℝ (Set.Ici 0) (fun tf => bm25TermScore w tf k b docLen avgLen) := by
  have hC : 0 < k * bm25LengthNorm b docLen avgLen := mul_pos hk hnorm
  have hW : 0 ≤ w * (k + 1) := mul_nonneg hw (by linarith)
  refine ⟨convex_Ici 0, fun x hx y hy s t hs ht hst => ?_⟩
  have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
  have hy0 : 0 ≤ y := Set.mem_Ici.mp hy
  have ht1 : t = 1 - s := by linarith
  subst ht1
  change s * bm25TermScore w x k b docLen avgLen
      + (1 - s) * bm25TermScore w y k b docLen avgLen
    ≤ bm25TermScore w (s * x + (1 - s) * y) k b docLen avgLen
  have hdx : 0 < x + k * bm25LengthNorm b docLen avgLen :=
    add_pos_of_nonneg_of_pos hx0 hC
  have hdy : 0 < y + k * bm25LengthNorm b docLen avgLen :=
    add_pos_of_nonneg_of_pos hy0 hC
  have hz0 : 0 ≤ s * x + (1 - s) * y :=
    add_nonneg (mul_nonneg hs hx0) (mul_nonneg ht hy0)
  have hdz : 0 < s * x + (1 - s) * y + k * bm25LengthNorm b docLen avgLen :=
    add_pos_of_nonneg_of_pos hz0 hC
  have hfactor : bm25TermScore w (s * x + (1 - s) * y) k b docLen avgLen
        - (s * bm25TermScore w x k b docLen avgLen
          + (1 - s) * bm25TermScore w y k b docLen avgLen)
      = (w * (k + 1)) * (s * ((1 - s) * ((x - y) ^ 2 * (k * bm25LengthNorm b docLen avgLen))))
        / ((x + k * bm25LengthNorm b docLen avgLen)
          * ((y + k * bm25LengthNorm b docLen avgLen)
            * (s * x + (1 - s) * y + k * bm25LengthNorm b docLen avgLen))) := by
    have hdx' : x + k * bm25LengthNorm b docLen avgLen ≠ 0 := ne_of_gt hdx
    have hdy' : y + k * bm25LengthNorm b docLen avgLen ≠ 0 := ne_of_gt hdy
    have hdz' : s * x + (1 - s) * y + k * bm25LengthNorm b docLen avgLen ≠ 0 :=
      ne_of_gt hdz
    unfold bm25TermScore
    field_simp
    ring
  have hnonneg : 0 ≤ (w * (k + 1))
        * (s * ((1 - s) * ((x - y) ^ 2 * (k * bm25LengthNorm b docLen avgLen))))
        / ((x + k * bm25LengthNorm b docLen avgLen)
          * ((y + k * bm25LengthNorm b docLen avgLen)
            * (s * x + (1 - s) * y + k * bm25LengthNorm b docLen avgLen))) := by
    apply div_nonneg
    · apply mul_nonneg hW
      apply mul_nonneg hs
      apply mul_nonneg ht
      apply mul_nonneg (sq_nonneg (x - y))
      exact hC.le
    · apply mul_nonneg hdx.le
      exact mul_nonneg hdy.le hdz.le
  linarith

/-! ### Saturation in term frequency -/

/-- With positive saturation parameter `k1`, `0 ≤ b ≤ 1`, nonnegative document
length, positive average length, positive length normalization, and positive
term weight `w`, the BM25 term score is nonnegative and strictly below
`(k1 + 1) * w` at every nonnegative real term frequency, and tends to that
value as term frequency tends to infinity.

The bounds on `b` and the assumptions on document and average length specify the standard BM25
domain. The proof does not use those four assumptions once positivity of the
length-normalization factor is given.

The strict bound and limit are derived here for the `(k1 + 1)` variant of Robertson and
Zaragoza, *The Probabilistic Relevance Framework: BM25 and Beyond* (2009), §§3.4.2,
3.4.4–3.4.5 and 3.5.1. The positive-weight assumption excludes negative IDF; see Manning,
Raghavan and Schütze, *Introduction to Information Retrieval* (2008), §11.4.3, after Eq. (85)
in the online edition. -/
theorem bm25TermScore_strict_saturation_and_tendsto
    {w k1 b docLen avgLen : ℝ} (hk1 : 0 < k1)
    (_hb_nonneg : 0 ≤ b) (_hb_le_one : b ≤ 1) (_hdocLen : 0 ≤ docLen)
    (_havgLen : 0 < avgLen) (hnorm : 0 < bm25LengthNorm b docLen avgLen)
    (hw : 0 < w) :
    (∀ tf : ℝ, 0 ≤ tf →
      0 ≤ bm25TermScore w tf k1 b docLen avgLen ∧
        bm25TermScore w tf k1 b docLen avgLen < (k1 + 1) * w) ∧
      Filter.Tendsto (fun tf : ℝ => bm25TermScore w tf k1 b docLen avgLen)
        Filter.atTop (𝓝 ((k1 + 1) * w)) := by
  have hC : 0 < k1 * bm25LengthNorm b docLen avgLen := mul_pos hk1 hnorm
  refine ⟨fun tf htf => ⟨(bm25TermScore_nonneg_le_saturation hw.le htf hk1 hnorm).1, ?_⟩, ?_⟩
  · have hden : 0 < tf + k1 * bm25LengthNorm b docLen avgLen := add_pos_of_nonneg_of_pos htf hC
    unfold bm25TermScore
    rw [mul_comm (k1 + 1) w]
    apply mul_lt_mul_of_pos_left _ hw
    rw [div_lt_iff₀ hden]
    nlinarith
  · have hinv : Tendsto (fun tf : ℝ => k1 * bm25LengthNorm b docLen avgLen / tf) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hlim : Tendsto
        (fun tf : ℝ => w * ((k1 + 1) / (1 + k1 * bm25LengthNorm b docLen avgLen / tf))) atTop
        (𝓝 (w * ((k1 + 1) / (1 + 0)))) :=
      (tendsto_const_nhds.div (tendsto_const_nhds.add hinv) (by norm_num)).const_mul w
    rw [add_zero, div_one, mul_comm w] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with tf htf
    unfold bm25TermScore
    congr 1
    field_simp

/-! ### Document length -/

/-- **Longer documents score no higher.** Fix a coefficient `0 ≤ w`, a term frequency
`0 ≤ tf`, a saturation parameter `0 < k`, a length-normalization parameter `0 ≤ b` and an
average length `0 < avgLen`. If the length-normalization factor at `d₁` is positive,
`0 < bm25LengthNorm b d₁ avgLen`, and `d₁ ≤ d₂`, then the score at document length `d₂`
is at most the score at `d₁`. -/
theorem bm25TermScore_le_of_docLen_le {w tf k b avgLen d₁ d₂ : ℝ} (hw : 0 ≤ w) (htf : 0 ≤ tf)
    (hk : 0 < k) (hb : 0 ≤ b) (havg : 0 < avgLen) (hnorm : 0 < bm25LengthNorm b d₁ avgLen)
    (hd : d₁ ≤ d₂) :
    bm25TermScore w tf k b d₂ avgLen ≤ bm25TermScore w tf k b d₁ avgLen := by
  have hC12 : bm25LengthNorm b d₁ avgLen ≤ bm25LengthNorm b d₂ avgLen := by
    unfold bm25LengthNorm
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ hb
    exact (div_le_div_iff_of_pos_right havg).mpr hd
  have hC2 : 0 < bm25LengthNorm b d₂ avgLen := lt_of_lt_of_le hnorm hC12
  have hD1 : 0 < tf + k * bm25LengthNorm b d₁ avgLen :=
    add_pos_of_nonneg_of_pos htf (mul_pos hk hnorm)
  have hD2 : 0 < tf + k * bm25LengthNorm b d₂ avgLen :=
    add_pos_of_nonneg_of_pos htf (mul_pos hk hC2)
  unfold bm25TermScore
  apply mul_le_mul_of_nonneg_left _ hw
  rw [div_le_div_iff₀ hD2 hD1]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg htf (by linarith))
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_left hC12 hk.le

/-- **Longer documents score strictly lower when every factor is active.** Fix a coefficient
`0 < w`, a term frequency `0 < tf`, a saturation parameter `0 < k`, a length-normalization
parameter `0 < b` and an average length `0 < avgLen`. If the length-normalization factor at
`d₁` is positive, `0 < bm25LengthNorm b d₁ avgLen`, and `d₁ < d₂`, then the score at document
length `d₂` is strictly less than the score at `d₁`. -/
theorem bm25TermScore_lt_of_docLen_lt {w tf k b avgLen d₁ d₂ : ℝ} (hw : 0 < w) (htf : 0 < tf)
    (hk : 0 < k) (hb : 0 < b) (havg : 0 < avgLen) (hnorm : 0 < bm25LengthNorm b d₁ avgLen)
    (hd : d₁ < d₂) :
    bm25TermScore w tf k b d₂ avgLen < bm25TermScore w tf k b d₁ avgLen := by
  have hC12 : bm25LengthNorm b d₁ avgLen < bm25LengthNorm b d₂ avgLen := by
    unfold bm25LengthNorm
    apply add_lt_add_right
    apply mul_lt_mul_of_pos_left _ hb
    exact (div_lt_div_iff_of_pos_right havg).mpr hd
  have hC2 : 0 < bm25LengthNorm b d₂ avgLen := lt_of_lt_of_le hnorm hC12.le
  have hD1 : 0 < tf + k * bm25LengthNorm b d₁ avgLen :=
    add_pos_of_nonneg_of_pos htf.le (mul_pos hk hnorm)
  have hD2 : 0 < tf + k * bm25LengthNorm b d₂ avgLen :=
    add_pos_of_nonneg_of_pos htf.le (mul_pos hk hC2)
  have hN : 0 < tf * (k + 1) := mul_pos htf (by linarith)
  unfold bm25TermScore
  apply mul_lt_mul_of_pos_left _ hw
  rw [div_lt_div_iff₀ hD2 hD1]
  apply mul_lt_mul_of_pos_left _ hN
  apply add_lt_add_right
  exact mul_lt_mul_of_pos_left hC12 hk

/-- **Flat in document length.** If the coefficient is zero (`w = 0`), the term frequency is
zero (`tf = 0`) or length normalization is off (`b = 0`), then for all real `k`, `avgLen`,
`d₁` and `d₂` the BM25 term score is the same at document lengths `d₁` and `d₂`. -/
theorem bm25TermScore_docLen_eq {w tf b : ℝ} (h : w = 0 ∨ tf = 0 ∨ b = 0) (k avgLen d₁ d₂ : ℝ) :
    bm25TermScore w tf k b d₁ avgLen = bm25TermScore w tf k b d₂ avgLen := by
  rcases h with h | h | h <;> simp [bm25TermScore, bm25LengthNorm, h]

/-! ### The limit `k → 0⁺` -/

/-- **Error identity.** For all real `w`, `tf`, `k`, `b`, `docLen` and `avgLen` with nonzero
denominator `tf + k * bm25LengthNorm b docLen avgLen ≠ 0`, writing
`C = bm25LengthNorm b docLen avgLen`, the BM25 term score differs from `w` by
`w * k * (tf - C) / (tf + k * C)`. -/
theorem bm25TermScore_sub_eq {w tf k b docLen avgLen : ℝ}
    (h : tf + k * bm25LengthNorm b docLen avgLen ≠ 0) :
    bm25TermScore w tf k b docLen avgLen - w =
      w * k * (tf - bm25LengthNorm b docLen avgLen) /
        (tf + k * bm25LengthNorm b docLen avgLen) := by
  unfold bm25TermScore
  field_simp
  ring

/-- **Binary limit of one term, signed coefficient.** For every real coefficient `w`, every
fixed term frequency `0 < tf`, and all fixed real `b`, `docLen` and `avgLen`, the BM25 term
score tends to `w` as the saturation parameter `k` tends to `0` from above. A negative `w`
lies outside the nonnegative-IDF convention of `Scoring`; the total formula still applies. -/
theorem tendsto_bm25TermScore_nhdsGT_zero (w : ℝ) {tf : ℝ} (htf : 0 < tf) (b docLen avgLen : ℝ) :
    Tendsto (fun k => bm25TermScore w tf k b docLen avgLen) (𝓝[>] 0) (𝓝 w) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds
  have hnum : Tendsto (fun k : ℝ => tf * (k + 1)) (𝓝 0) (𝓝 tf) := by
    have hc : Continuous (fun k : ℝ => tf * (k + 1)) := by fun_prop
    have h := hc.tendsto (0 : ℝ)
    simpa using h
  have hden : Tendsto (fun k : ℝ => tf + k * bm25LengthNorm b docLen avgLen) (𝓝 0)
      (𝓝 tf) := by
    have hc : Continuous (fun k : ℝ => tf + k * bm25LengthNorm b docLen avgLen) := by
      fun_prop
    have h := hc.tendsto (0 : ℝ)
    simpa using h
  have hdiv := hnum.div hden htf.ne'
  have hmul := hdiv.const_mul w
  simpa [bm25TermScore, div_self htf.ne', mul_one] using hmul

/-- **Binary limit of a query score.** For a corpus `corpus` of `N` documents (multisets of
terms, `[DecidableEq α]`), a finite query `Q`, real coefficients `w t` of any sign, a document
`d` and fixed real `b`, `docLen` and `avgLen`, the summed BM25 score of `d` over `Q` with term
frequencies `corpus.tf t d` tends, as `k` tends to `0` from above, to the sum of `w t` over the
query terms with positive frequency in `d`. Negative `w t` lie outside the nonnegative-IDF
convention of `Scoring`; the total formula still applies. -/
theorem tendsto_sum_bm25TermScore_nhdsGT_zero {N : ℕ} {α : Type*} [DecidableEq α]
    (corpus : Corpus N α) (Q : Finset α) (w : α → ℝ) (d : Fin N) (b docLen avgLen : ℝ) :
    Tendsto (fun k => ∑ t ∈ Q, bm25TermScore (w t) (corpus.tf t d) k b docLen avgLen)
      (𝓝[>] 0) (𝓝 (∑ t ∈ Q.filter (fun t => 0 < corpus.tf t d), w t)) := by
  simp only [Finset.sum_filter]
  refine tendsto_finsetSum _ fun t _ => ?_
  change Tendsto (fun k : ℝ => bm25TermScore (w t) (↑(corpus.tf t d)) k b docLen avgLen)
    (𝓝[>] 0) (𝓝 (if 0 < corpus.tf t d then w t else 0))
  by_cases h : 0 < corpus.tf t d
  · have htf : (0 : ℝ) < (corpus.tf t d : ℝ) := by exact_mod_cast h
    have hlim := tendsto_bm25TermScore_nhdsGT_zero (w t) htf b docLen avgLen
    rwa [ite_eq_left h]
  · have h0 : corpus.tf t d = 0 := Nat.eq_zero_of_not_pos h
    rw [ite_eq_right h]
    have hfun : (fun k : ℝ => bm25TermScore (w t) (↑(corpus.tf t d)) k b docLen avgLen)
        = fun _ => (0 : ℝ) := by
      funext k
      simp [h0, bm25TermScore_zero_tf]
    rw [hfun]
    exact tendsto_const_nhds

/-- **Binary limit with BIM coefficients.** For a binary independence model `M`, a corpus
`corpus` of `N` documents (`[DecidableEq α]`), a finite query `Q`, one document `d` and fixed
real `b`, `docLen` and `avgLen`, the summed BM25 score of `d` over `Q` with the model's
coefficients `M.coeff t` (of any sign) tends, as `k` tends to `0` from above, to the retrieval
status value `M.rsv Q` of the incidence vector of `d`. No hypothesis on `M` is needed here;
a negative `M.coeff t` lies outside the nonnegative-IDF convention of `Scoring`.
This is convergence for one document, not a ranking result: ranking by that value is the
separate theorem `BinaryIndependenceModel.rankedAtLeast_posterior_eq`, not proved here. -/
theorem tendsto_sum_bm25TermScore_coeff {N : ℕ} {α : Type*} [DecidableEq α]
    (M : BinaryIndependenceModel α) (corpus : Corpus N α) (Q : Finset α) (d : Fin N)
    (b docLen avgLen : ℝ) :
    Tendsto (fun k => ∑ t ∈ Q, bm25TermScore (M.coeff t) (corpus.tf t d) k b docLen avgLen)
      (𝓝[>] 0) (𝓝 (M.rsv Q (fun t => decide (t ∈ corpus d)))) := by
  have h := tendsto_sum_bm25TermScore_nhdsGT_zero corpus Q M.coeff d b docLen avgLen
  have heq : M.rsv Q (fun t => decide (t ∈ corpus d))
      = ∑ t ∈ Q.filter (fun t => 0 < corpus.tf t d), M.coeff t := by
    unfold BinaryIndependenceModel.rsv
    congr 1
    ext t
    simp [Corpus.tf_pos_iff, decide_eq_true_eq]
  rw [heq]
  exact h

end Cslib.InformationRetrieval
