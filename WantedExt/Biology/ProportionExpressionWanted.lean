/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Proportion expression across transcripts (pext)

Let a gene have transcripts `t = 1, …, T` with expression levels `e_t ≥ 0` in a
given tissue, and let a variant fall inside the gene. Annotation assigns the
variant a consequence on each transcript; let `S` be the set of transcripts on
which it has the consequence of interest (for instance predicted loss of
function). The **expression of the annotation** is `E = ∑_{t ∈ S} e_t`, and the
**proportion expression across transcripts** is the normalized quantity
`pext = E / ∑_{t=1}^T e_t ∈ [0, 1]`, defined when the gene is expressed
(`∑ e_t > 0`). It is the share of the gene's transcriptional output in that
tissue that carries the annotated consequence.

Two properties make it a useful filter on variant annotations. It is invariant
under rescaling all transcript expression in a tissue, so tissues of different
sequencing depth are comparable. And it is a weighted indicator:
`pext = ∑_t w_t 𝟙{t ∈ S}` with weights `w_t = e_t / ∑_s e_s` summing to one, so
it interpolates between the binary annotation on a canonical transcript (`w` a
point mass) and the fraction of transcripts affected (`w` uniform).

Averaging over tissues gives a single score per variant; values below `0.1`,
between, and above `0.9` separate unexpressed, intermediate, and
near-constitutive regions. `pext = 1` when every expressed transcript is
affected, and `pext ≈ 0` when the annotation rests on transcripts not expressed
there.

Sources: B. B. Cummings, K. J. Karczewski, J. A. Kosmicki et al., "Transcript
expression-aware annotation improves rare variant interpretation", Nature 581
(2020), 452–458, Results ("pext score summarizes isoform expression", Figs. 2–3)
and Methods, https://doi.org/10.1038/s41586-020-2329-2, PMCID PMC7334198.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin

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
public theorem_wanted pext_properties (T : ℕ) (e : Fin T → ℝ) (S : Finset (Fin T))
    (he : ∀ t, 0 ≤ e t) (hexpr : 0 < totalExpression T e) :
    (0 ≤ pext T e S ∧ pext T e S ≤ 1) ∧
    (∀ c : ℝ, 0 < c → pext T (fun t => c * e t) S = pext T e S) ∧
    (pext T e S = ∑ t ∈ S, transcriptWeight T e t) ∧
    (∑ t, transcriptWeight T e t = 1)

end WantedExt.Biology.ProportionExpressionWanted
