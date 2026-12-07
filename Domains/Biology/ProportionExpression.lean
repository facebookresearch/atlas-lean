/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset


/-!
# Proportion expression across transcripts (pext)

This module defines annotation expression, total expression, transcript weights,
and pext. For nonnegative transcript expression with positive total expression,
`pext_properties` proves bounds in `[0, 1]`, invariance under positive rescaling,
the weighted indicator representation, and normalization of the weights.

Sources: B. B. Cummings, K. J. Karczewski, J. A. Kosmicki et al., "Transcript
expression-aware annotation improves rare variant interpretation", Nature 581
(2020), 452–458, Results ("pext score summarizes isoform expression", Figs. 2–3)
and Methods, https://doi.org/10.1038/s41586-020-2329-2, PMCID PMC7334198.
-/

@[expose] public section

namespace WantedExt.Biology.ProportionExpressionWanted

/-- The **expression of the annotation** `E = ∑ t ∈ S, e t`: the total expression
in the tissue of the transcripts carrying the annotated consequence. -/
noncomputable def annotationExpression (T : ℕ) (e : Fin T → ℝ) (S : Finset (Fin T)) : ℝ :=
  ∑ t ∈ S, e t

/-- The **total expression** `∑ t, e t` of the gene's `T` transcripts in the tissue. -/
noncomputable def totalExpression (T : ℕ) (e : Fin T → ℝ) : ℝ :=
  ∑ t, e t

/-- The **transcript weight** `w t = e t / ∑ s, e s`: the share of the gene's
transcriptional output from transcript `t`. -/
noncomputable def transcriptWeight (T : ℕ) (e : Fin T → ℝ) (t : Fin T) : ℝ :=
  e t / ∑ s, e s

/-- The **proportion expression across transcripts** `pext = E / ∑ e`: the share of
the gene's transcriptional output in the tissue that carries the annotated
consequence, defined when the gene is expressed. -/
noncomputable def pext (T : ℕ) (e : Fin T → ℝ) (S : Finset (Fin T)) : ℝ :=
  annotationExpression T e S / totalExpression T e

/-- **Proportion expression across transcripts (pext)** (Cummings et al. 2020, Results
and Methods): let `e_t ≥ 0` be the expression of `T` transcripts in a tissue with
`∑ e_t > 0` (the gene is expressed), and `S` the transcripts on which a variant has
the consequence of interest. Then `pext = (∑_{t ∈ S} e_t) / ∑_t e_t` lies in `[0, 1]`,
is invariant under rescaling all expression by `c > 0`, and equals the weighted
indicator sum `∑_{t ∈ S} w_t` with weights `w_t = e_t / ∑_s e_s` summing to one
(the Lean form of `∑_t w_t 𝟙{t ∈ S}`).

Source: Cummings et al., Nature 581 (2020), 452–458,
https://doi.org/10.1038/s41586-020-2329-2. -/
public theorem pext_properties (T : ℕ) (e : Fin T → ℝ) (S : Finset (Fin T))
    (he : ∀ t, 0 ≤ e t) (hexpr : 0 < totalExpression T e) :
    (0 ≤ pext T e S ∧ pext T e S ≤ 1) ∧
    (∀ c : ℝ, 0 < c → pext T (fun t => c * e t) S = pext T e S) ∧
    (pext T e S = ∑ t ∈ S, transcriptWeight T e t) ∧
    (∑ t, transcriptWeight T e t = 1) := by
  have hnonneg : 0 ≤ annotationExpression T e S :=
    Finset.sum_nonneg fun t _ => he t
  have hle : annotationExpression T e S ≤ totalExpression T e :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun t _ _ => he t
  refine ⟨⟨div_nonneg hnonneg hexpr.le, (div_le_one₀ hexpr).2 hle⟩, ?_, ?_, ?_⟩
  · intro c hc
    simp only [pext, annotationExpression, totalExpression, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hc.ne'
  · simp only [pext, annotationExpression, totalExpression, transcriptWeight,
      Finset.sum_div]
  · simpa only [transcriptWeight, ← Finset.sum_div, totalExpression] using
      div_self hexpr.ne'

end WantedExt.Biology.ProportionExpressionWanted
