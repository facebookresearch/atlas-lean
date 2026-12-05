/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.LikelihoodRatioHingeRisk
public import MathlibExt.Probability.Statistics.MultipleTesting.BenjaminiHochberg
public import MathlibExt.Probability.Statistics.Nonparametric.EmpiricalCDFPointwise

/-!
# Discriminative reconstruction for non-B DNA novelty detection

Hosseini et al. (2023) call non-B DNA structures from nanopore translocation times by treating
B-DNA as the reference class. A window `x` of translocation times, a structure label
`y ∈ {0, 1}` (absence or presence of a non-B DNA structure) and a motif label `s ∈ {0, 1}`
(absence or presence of a non-B sequence motif) have a joint law `p(x, y, s)`. Here it is a
`WindowLaw`: a reference measure `ref` on the window space `X` and a joint density `dens x y s`
with respect to `ref` times counting measure on the labels. B-DNA windows are drawn from
`p(x | y = 0, s = 0)` (`WindowLaw.bDNADens`) and motif windows from `p(x | s = 1)`
(`WindowLaw.motifWindowDens`).

A discriminative autoencoder with encoder `F`, decoder `G`, reconstruction loss `d`, margin `δ`
and weight `ω` minimizes the empirical loss `discriminativeLoss` of Eq. (2). With the score
`K(x) = δ⁻¹ d(x, G(F(x)))` (`reconstructionScore`), the first two terms have the population
version `J(K) = E[δ K] + ω E[max(0, δ - δ K)]` (`WindowLaw.populationLoss`), the first
expectation under `p(x | y = 0, s = 0)` and the second under `p(x | s = 1)`. Proposition 1 of the
source says that `J` is minimized by the likelihood-ratio rule `K⋆` (`WindowLaw.motifRule`),
which is `1` exactly when `c p(x, s = 1) > p(x, y = 0, s = 0)`, where
`c = ω p(y = 0, s = 0) / p(s = 1)` (`WindowLaw.threshold`), and that `K⋆(x) ≤ K̃(x)` at every
window with `(1 + c) p(x, y = 0, s = 1) < p(x, y = 0) / 2`, where `K̃` (`WindowLaw.structureRule`)
is `1` exactly when `2 c p(x, y = 1) > p(x, y = 0)`.

A motif window `z` is called by comparing a statistic `S` with its empirical distribution on
held-out B-DNA windows: `lowerTailPValue` is the lower-tail p-value of Eq. (5),
`upperTailPValue` the upper-tail one, and `structureCalls` applies the Benjamini–Hochberg
procedure at level `α` to the p-values of all motif windows.

## Main results

* `WindowLaw.motifRule_eq_likelihoodRatioRule`: if `p(y = 0, s = 0) > 0`, the motif rule is the
  likelihood-ratio rule of `p(x | y = 0, s = 0)` against `p(x | s = 1)` with weight `ω`.
* `WindowLaw.populationLoss_reconstructionScore`: if `δ ≠ 0`, `J` at the reconstruction score is
  the expected loss of the first two terms of Eq. (2).
* `WindowLaw.populationLoss_motifRule_le`: if `δ ≥ 0` and `p(y = 0, s = 0) > 0`, then
  `J(K⋆) ≤ J(K)` for every almost everywhere measurable, almost everywhere nonnegative score `K`
  with `x ↦ K(x) p(x, y = 0, s = 0)` integrable.
* `WindowLaw.ae_min_one_eq_motifRule`: if `δ > 0` and `p(y = 0, s = 0) > 0`, every such score
  `K` with `J(K) ≤ J(K⋆)` has `min (K x) 1 = K⋆(x)` for almost every window `x` off the ties
  `c p(x, s = 1) = p(x, y = 0, s = 0)`.
* `WindowLaw.motifRule_le_structureRule`: if `ω ≥ 0` and
  `(1 + c) p(x, y = 0, s = 1) < p(x, y = 0) / 2`, then `K⋆(x) ≤ K̃(x)`.
* `WindowLaw.likelihoodRatio_optimality`: the statements above for `ω ≥ 0`, `δ > 0` and
  `p(y = 0, s = 0) > 0`, as one theorem.
* `upperTailPValue_eq`: with at least one held-out window, the upper-tail p-value is the
  fraction of held-out windows whose statistic exceeds `S(z)`.

## References

* M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill,
  Z. Chi and D. Aguiar, *Deep statistical modelling of nanopore sequencing translocation times
  reveals latent non-B DNA structures*, Bioinformatics 39 (Suppl. 1) (2023), i242–i251,
  <https://doi.org/10.1093/bioinformatics/btad220>, Sections 3, 4.2 and 4.2.1, Eqs. (1)–(5),
  Proposition 1.
* Y. Benjamini and Y. Hochberg, *Controlling the false discovery rate: a practical and powerful
  approach to multiple testing*, J. R. Statist. Soc. B 57 (1995), 289–300.
-/

namespace Domains.Biology.ComputationalBiology.NonBDNANoveltyDetection

@[expose] public section

open MeasureTheory MathlibExt.Probability.Statistics.LikelihoodRatioHingeRisk
open MathlibExt.Probability.Statistics.MultipleTesting

/-- **Joint law of a nanopore window and its structure and motif labels.** A `WindowLaw X` is a
measure `ref` on the window space `X` and a function `dens : X → Fin 2 → Fin 2 → ℝ`, read as the
joint density `p(x, y, s) = dens x y s` of a window `x`, a structure label `y` and a motif label
`s` with respect to `ref` times counting measure on `Fin 2 × Fin 2`. Each label slice
`x ↦ dens x y s` is nonnegative, measurable and `ref`-integrable, and
`∑ y, ∑ s, ∫ x, dens x y s ∂ref = 1`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 3. -/
structure WindowLaw (X : Type*) [MeasurableSpace X] where
  /-- The reference measure on windows. -/
  ref : Measure X
  /-- The joint density `p(x, y, s) = dens x y s`. -/
  dens : X → Fin 2 → Fin 2 → ℝ
  /-- The joint density is nonnegative. -/
  dens_nonneg : ∀ x y s, 0 ≤ dens x y s
  /-- Each label slice of the joint density is measurable. -/
  measurable_dens : ∀ y s, Measurable fun x => dens x y s
  /-- Each label slice of the joint density is `ref`-integrable. -/
  integrable_dens : ∀ y s, Integrable (fun x => dens x y s) ref
  /-- The joint density has total mass `1`. -/
  total : ∑ y, ∑ s, ∫ x, dens x y s ∂ref = 1

/-- **Reconstruction score of a window.** For a reconstruction loss `d : X → X → ℝ`, an encoder
`F : X → Z`, a decoder `G : Z → X`, a margin `δ` and a window `x`,
`reconstructionScore d F G δ x = δ⁻¹ * d x (G (F x))` (`0` when `δ = 0`, by `0⁻¹ = 0`).

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1 (the
score `K`). -/
noncomputable def reconstructionScore {X Z : Type*} (d : X → X → ℝ) (F : X → Z) (G : Z → X)
    (δ : ℝ) (x : X) : ℝ :=
  δ⁻¹ * d x (G (F x))

/-- **Discriminative goodness-of-fit autoencoder loss.** For a reconstruction loss
`d : X → X → ℝ`, an encoder `F : X → Z`, a decoder `G : Z → X`, a weight `ω`, a margin `δ`, a
signed regularization coefficient `r`, a goodness-of-fit statistic `T : (Fin nB → Z) → ℝ`,
B-DNA windows `xB : Fin nB → X` and motif windows `zN : Fin nN → X`,
`discriminativeLoss d F G ω δ r T xB zN` is the sum of
`(1 / nB) * ∑ i, d (xB i) (G (F (xB i)))`,
`ω / nN * ∑ i, max 0 (δ - d (zN i) (G (F (zN i))))` and
`r * T (fun i => F (xB i))`.

The term `± λ T` of the source is `r * T` with `r = λ` or `r = -λ`. A sample size `0` gives
`1 / 0 = 0` and `ω / 0 = 0`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Eq. (2). -/
noncomputable def discriminativeLoss {X Z : Type*} {nB nN : ℕ} (d : X → X → ℝ) (F : X → Z)
    (G : Z → X) (ω δ r : ℝ) (T : (Fin nB → Z) → ℝ) (xB : Fin nB → X) (zN : Fin nN → X) : ℝ :=
  (1 / (nB : ℝ)) * ∑ i, d (xB i) (G (F (xB i)))
    + ω / (nN : ℝ) * ∑ i, max 0 (δ - d (zN i) (G (F (zN i)))) + r * T (fun i => F (xB i))

/-- **Lower-tail empirical p-value.** For a statistic `S : X → ℝ`, held-out B-DNA windows
`ref : Fin n → X` and a window `z`, `lowerTailPValue S ref z` is the empirical distribution
function of the held-out statistics at `S z`,
`ProbabilityTheory.empCDF (fun j => S (ref j)) (S z) = #{j | S (ref j) ≤ S z} / n` (`0` when
`n = 0`).

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2.1, Eq. (5). -/
noncomputable def lowerTailPValue {X : Type*} {n : ℕ} (S : X → ℝ) (ref : Fin n → X) (z : X) :
    ℝ :=
  ProbabilityTheory.empCDF (fun j => S (ref j)) (S z)

/-- **Upper-tail empirical p-value.** For a statistic `S : X → ℝ`, held-out B-DNA windows
`ref : Fin n → X` and a window `z`, `upperTailPValue S ref z = 1 - lowerTailPValue S ref z`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2.1, after Eq. (5). -/
noncomputable def upperTailPValue {X : Type*} {n : ℕ} (S : X → ℝ) (ref : Fin n → X) (z : X) :
    ℝ :=
  1 - lowerTailPValue S ref z

/-- **Structure calls among motif windows.** For a level `α`, a p-value map `pv : X → ℝ` and
motif windows `zN : Fin m → X`, `structureCalls α pv zN` is the set of indices rejected by the
Benjamini–Hochberg procedure at level `α` applied to the p-values `pv (zN i)`, that is
`bhRejections α (fun i => pv (zN i))`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2.1; Y. Benjamini and
Y. Hochberg, "Controlling the false discovery rate: a practical and powerful approach to
multiple testing", J. R. Statist. Soc. B 57 (1995), 289–300. -/
noncomputable def structureCalls {X : Type*} {m : ℕ} (α : ℝ) (pv : X → ℝ) (zN : Fin m → X) :
    Finset (Fin m) :=
  bhRejections α fun i => pv (zN i)

/-- **Upper-tail p-value as a fraction of larger statistics.** For a statistic `S : X → ℝ`,
held-out windows `ref : Fin n → X` with `n > 0` and a window `z`, `upperTailPValue S ref z` is
the number of `j` with `S z < S (ref j)` divided by `n`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2.1, Eq. (5) and the text
after it. -/
theorem upperTailPValue_eq {X : Type*} {n : ℕ} (hn : 0 < n) (S : X → ℝ) (ref : Fin n → X)
    (z : X) :
    upperTailPValue S ref z =
      ((Finset.univ.filter fun j => S z < S (ref j)).card : ℝ) / n := by
  unfold upperTailPValue lowerTailPValue ProbabilityTheory.empCDF
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun j => S (ref j) ≤ S z)
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at hc
  rw [eq_div_iff hn', sub_mul, div_mul_cancel₀ _ hn', one_mul]
  have hc' : ((Finset.univ.filter fun j => S (ref j) ≤ S z).card : ℝ)
      + ((Finset.univ.filter fun j => S z < S (ref j)).card : ℝ) = n := by
    exact_mod_cast hc
  linarith

namespace WindowLaw

variable {X : Type*} [MeasurableSpace X] (P : WindowLaw X)

/-- **Joint density of a window and a structure label.** For `y : Fin 2` and a window `x`,
`P.structDens y x = p(x, y) = P.dens x y 0 + P.dens x y 1`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1. -/
noncomputable def structDens (y : Fin 2) (x : X) : ℝ :=
  P.dens x y 0 + P.dens x y 1

/-- **Joint density of a window and a motif.** For a window `x`,
`P.motifDens x = p(x, s = 1) = P.dens x 0 1 + P.dens x 1 1`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1. -/
noncomputable def motifDens (x : X) : ℝ :=
  P.dens x 0 1 + P.dens x 1 1

/-- **Probability of a pair of labels.** For `y s : Fin 2`,
`P.labelProb y s = p(y, s) = ∫ x, P.dens x y s ∂P.ref`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1. -/
noncomputable def labelProb (y s : Fin 2) : ℝ :=
  ∫ x, P.dens x y s ∂P.ref

/-- **Probability of a motif.** `P.motifProb = p(s = 1) = ∫ x, P.motifDens x ∂P.ref`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1. -/
noncomputable def motifProb : ℝ :=
  ∫ x, P.motifDens x ∂P.ref

/-- **Density of B-DNA windows.** For a window `x`,
`P.bDNADens x = p(x | y = 0, s = 0) = P.dens x 0 0 / P.labelProb 0 0` (`0` when
`P.labelProb 0 0 = 0`, by `a / 0 = 0`).

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 3. -/
noncomputable def bDNADens (x : X) : ℝ :=
  P.dens x 0 0 / P.labelProb 0 0

/-- **Density of motif windows.** For a window `x`,
`P.motifWindowDens x = p(x | s = 1) = P.motifDens x / P.motifProb` (`0` when
`P.motifProb = 0`, by `a / 0 = 0`).

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 3. -/
noncomputable def motifWindowDens (x : X) : ℝ :=
  P.motifDens x / P.motifProb

/-- **Population discriminative loss.** For a weight `ω`, a margin `δ` and a score
`K : X → ℝ`, `P.populationLoss ω δ K = J(K)` is
`hingeRisk P.ref P.bDNADens P.motifWindowDens ω δ K`, the sum of
`∫ x, δ * K x * P.bDNADens x ∂P.ref` and
`ω * ∫ x, max 0 (δ - δ * K x) * P.motifWindowDens x ∂P.ref`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1 (the
functional `J`). -/
noncomputable def populationLoss (ω δ : ℝ) (K : X → ℝ) : ℝ :=
  hingeRisk P.ref P.bDNADens P.motifWindowDens ω δ K

/-- **Threshold of the motif rule.** For a weight `ω`,
`P.threshold ω = c = ω * P.labelProb 0 0 / P.motifProb` (`0` when `P.motifProb = 0`).

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1. -/
noncomputable def threshold (ω : ℝ) : ℝ :=
  ω * P.labelProb 0 0 / P.motifProb

/-- **Motif likelihood-ratio rule.** For a weight `ω` and a window `x`, `P.motifRule ω x = K⋆(x)`
is `0` if `P.threshold ω * P.motifDens x ≤ P.dens x 0 0` and `1` otherwise.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1,
Eq. (3). -/
noncomputable def motifRule (ω : ℝ) (x : X) : ℝ :=
  if P.threshold ω * P.motifDens x ≤ P.dens x 0 0 then 0 else 1

/-- **Structure likelihood-ratio rule.** For a weight `ω` and a window `x`,
`P.structureRule ω x = K̃(x)` is `0` if `2 * P.threshold ω * P.structDens 1 x ≤ P.structDens 0 x`
and `1` otherwise.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1,
Eq. (4). -/
noncomputable def structureRule (ω : ℝ) (x : X) : ℝ :=
  if 2 * P.threshold ω * P.structDens 1 x ≤ P.structDens 0 x then 0 else 1

private theorem motifDens_nonneg (x : X) : 0 ≤ P.motifDens x :=
  add_nonneg (P.dens_nonneg x 0 1) (P.dens_nonneg x 1 1)

private theorem measurable_bDNADens : Measurable P.bDNADens :=
  (P.measurable_dens 0 0).div_const _

private theorem measurable_motifWindowDens : Measurable P.motifWindowDens :=
  ((P.measurable_dens 0 1).add (P.measurable_dens 1 1)).div_const _

private theorem integrable_bDNADens : Integrable P.bDNADens P.ref :=
  (P.integrable_dens 0 0).div_const _

private theorem integrable_motifWindowDens : Integrable P.motifWindowDens P.ref :=
  ((P.integrable_dens 0 1).fun_add (P.integrable_dens 1 1)).div_const _

private theorem integrable_mul_bDNADens {K : X → ℝ}
    (hKi : Integrable (fun x => K x * P.dens x 0 0) P.ref) :
    Integrable (fun x => K x * P.bDNADens x) P.ref := by
  simpa only [bDNADens, mul_div_assoc] using hKi.div_const (P.labelProb 0 0)

private theorem bDNADens_lt_iff (ω : ℝ) (h₀₀ : 0 < P.labelProb 0 0) (x : X) :
    P.bDNADens x < ω * P.motifWindowDens x ↔ P.dens x 0 0 < P.threshold ω * P.motifDens x := by
  unfold bDNADens motifWindowDens threshold
  rw [div_lt_iff₀ h₀₀, show ω * (P.motifDens x / P.motifProb) * P.labelProb 0 0 =
    ω * P.labelProb 0 0 / P.motifProb * P.motifDens x by ring]

private theorem bDNADens_eq_iff (ω : ℝ) (h₀₀ : 0 < P.labelProb 0 0) (x : X) :
    P.bDNADens x = ω * P.motifWindowDens x ↔ P.dens x 0 0 = P.threshold ω * P.motifDens x := by
  unfold bDNADens motifWindowDens threshold
  rw [div_eq_iff h₀₀.ne', show ω * (P.motifDens x / P.motifProb) * P.labelProb 0 0 =
    ω * P.labelProb 0 0 / P.motifProb * P.motifDens x by ring]

/-- **Probability of a motif as a sum over structure labels.**
`P.motifProb = P.labelProb 0 1 + P.labelProb 1 1`, that is
`p(s = 1) = p(y = 0, s = 1) + p(y = 1, s = 1)`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 3. -/
theorem motifProb_eq_add : P.motifProb = P.labelProb 0 1 + P.labelProb 1 1 := by
  unfold motifProb motifDens labelProb
  exact integral_add (P.integrable_dens 0 1) (P.integrable_dens 1 1)

/-- **The motif rule is a likelihood-ratio rule.** If `p(y = 0, s = 0) = P.labelProb 0 0 > 0`,
then for every weight `ω`, `P.motifRule ω` equals
`likelihoodRatioRule P.bDNADens P.motifWindowDens ω`: it is `1` exactly where
`p(x | y = 0, s = 0) < ω p(x | s = 1)`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1,
Eq. (3). -/
theorem motifRule_eq_likelihoodRatioRule (ω : ℝ) (h₀₀ : 0 < P.labelProb 0 0) :
    P.motifRule ω = likelihoodRatioRule P.bDNADens P.motifWindowDens ω := by
  funext x
  unfold motifRule likelihoodRatioRule
  simp only [P.bDNADens_lt_iff ω h₀₀ x]
  split_ifs <;> first | rfl | (exfalso; linarith)

/-- **The population loss at the reconstruction score.** For a reconstruction loss
`d : X → X → ℝ`, an encoder `F : X → Z`, a decoder `G : Z → X`, a weight `ω` and a margin
`δ ≠ 0`, `P.populationLoss ω δ (reconstructionScore d F G δ)` is the sum of
`∫ x, d x (G (F x)) * P.bDNADens x ∂P.ref` and
`ω * ∫ x, max 0 (δ - d x (G (F x))) * P.motifWindowDens x ∂P.ref`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Eq. (2) and
Proposition 1. -/
theorem populationLoss_reconstructionScore {Z : Type*} (d : X → X → ℝ) (F : X → Z)
    (G : Z → X) {ω δ : ℝ} (hδ : δ ≠ 0) :
    P.populationLoss ω δ (reconstructionScore d F G δ) =
      (∫ x, d x (G (F x)) * P.bDNADens x ∂P.ref)
        + ω * ∫ x, max 0 (δ - d x (G (F x))) * P.motifWindowDens x ∂P.ref := by
  unfold populationLoss hingeRisk reconstructionScore
  simp only [mul_inv_cancel_left₀ hδ]

/-- **The motif rule minimizes the population loss.** Let `ω` and `δ` be reals with `δ ≥ 0`,
and suppose `p(y = 0, s = 0) = P.labelProb 0 0 > 0`. For every `P.ref`-almost everywhere
measurable score `K : X → ℝ` with `K ≥ 0` `P.ref`-almost everywhere and
`x ↦ K x * P.dens x 0 0` integrable,
`P.populationLoss ω δ (P.motifRule ω) ≤ P.populationLoss ω δ K`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1,
Eq. (3). -/
theorem populationLoss_motifRule_le {ω δ : ℝ} (hδ : 0 ≤ δ) (h₀₀ : 0 < P.labelProb 0 0)
    {K : X → ℝ} (hK : AEMeasurable K P.ref) (hK0 : ∀ᵐ x ∂P.ref, 0 ≤ K x)
    (hKi : Integrable (fun x => K x * P.dens x 0 0) P.ref) :
    P.populationLoss ω δ (P.motifRule ω) ≤ P.populationLoss ω δ K := by
  unfold populationLoss
  rw [P.motifRule_eq_likelihoodRatioRule ω h₀₀]
  exact hingeRisk_likelihoodRatioRule_le P.measurable_bDNADens P.measurable_motifWindowDens
    (ae_of_all _ fun x => div_nonneg (P.dens_nonneg x 0 0) h₀₀.le) P.integrable_bDNADens
    P.integrable_motifWindowDens hδ hK hK0 (P.integrable_mul_bDNADens hKi)

/-- **Minimizers of the population loss agree with the motif rule off ties.** Let `ω` and `δ` be
reals with `δ > 0`, and suppose `p(y = 0, s = 0) = P.labelProb 0 0 > 0`. Let `K : X → ℝ` be
`P.ref`-almost everywhere measurable with `K ≥ 0` `P.ref`-almost everywhere and
`x ↦ K x * P.dens x 0 0` integrable. If
`P.populationLoss ω δ K ≤ P.populationLoss ω δ (P.motifRule ω)`, then for `P.ref`-almost every
window `x` with `P.threshold ω * P.motifDens x ≠ P.dens x 0 0`, `min (K x) 1 = P.motifRule ω x`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1,
Eq. (3). -/
theorem ae_min_one_eq_motifRule {ω δ : ℝ} (hδ : 0 < δ) (h₀₀ : 0 < P.labelProb 0 0)
    {K : X → ℝ} (hK : AEMeasurable K P.ref) (hK0 : ∀ᵐ x ∂P.ref, 0 ≤ K x)
    (hKi : Integrable (fun x => K x * P.dens x 0 0) P.ref)
    (hle : P.populationLoss ω δ K ≤ P.populationLoss ω δ (P.motifRule ω)) :
    ∀ᵐ x ∂P.ref, P.threshold ω * P.motifDens x ≠ P.dens x 0 0 →
      min (K x) 1 = P.motifRule ω x := by
  unfold populationLoss at hle
  rw [P.motifRule_eq_likelihoodRatioRule ω h₀₀] at hle
  have h := ae_min_one_eq_likelihoodRatioRule P.measurable_bDNADens
    P.measurable_motifWindowDens (ae_of_all _ fun x => div_nonneg (P.dens_nonneg x 0 0) h₀₀.le)
    P.integrable_bDNADens P.integrable_motifWindowDens hδ hK hK0
    (P.integrable_mul_bDNADens hKi) hle
  filter_upwards [h] with x hx hne
  rw [P.motifRule_eq_likelihoodRatioRule ω h₀₀]
  exact hx fun heq => hne ((P.bDNADens_eq_iff ω h₀₀ x).1 heq).symm

/-- **The motif rule flags only windows that the structure rule flags.** Let `ω ≥ 0` and let `x`
be a window with `(1 + c) p(x, y = 0, s = 1) < p(x, y = 0) / 2`, that is
`(1 + P.threshold ω) * P.dens x 0 1 < 1 / 2 * P.structDens 0 x`. Then
`P.motifRule ω x ≤ P.structureRule ω x`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1,
Eqs. (3)–(4). -/
theorem motifRule_le_structureRule {ω : ℝ} (hω : 0 ≤ ω) (x : X)
    (h : (1 + P.threshold ω) * P.dens x 0 1 < 1 / 2 * P.structDens 0 x) :
    P.motifRule ω x ≤ P.structureRule ω x := by
  have hc : 0 ≤ P.threshold ω :=
    div_nonneg (mul_nonneg hω (integral_nonneg fun x => P.dens_nonneg x 0 0))
      (integral_nonneg P.motifDens_nonneg)
  have h₁₀ := mul_nonneg hc (P.dens_nonneg x 1 0)
  unfold motifRule structureRule
  unfold structDens motifDens at *
  split_ifs <;> first | (exfalso; linarith) | norm_num

/-- **Likelihood-ratio optimality of the discriminative reconstruction loss.** Let `ω` and `δ` be
reals with `ω ≥ 0` and `δ > 0`, and suppose `p(y = 0, s = 0) = P.labelProb 0 0 > 0`. Then:

* `P.motifRule ω` is the likelihood-ratio rule of `p(x | y = 0, s = 0)` against
  `p(x | s = 1)` with weight `ω`;
* for every `P.ref`-almost everywhere measurable score `K : X → ℝ` with `K ≥ 0` `P.ref`-almost
  everywhere and `x ↦ K x * P.dens x 0 0` integrable,
  `P.populationLoss ω δ (P.motifRule ω) ≤ P.populationLoss ω δ K`, and if
  `P.populationLoss ω δ K ≤ P.populationLoss ω δ (P.motifRule ω)` then
  `min (K x) 1 = P.motifRule ω x` for `P.ref`-almost every window `x` with
  `P.threshold ω * P.motifDens x ≠ P.dens x 0 0`;
* every window `x` with `(1 + P.threshold ω) * P.dens x 0 1 < 1 / 2 * P.structDens 0 x` has
  `P.motifRule ω x ≤ P.structureRule ω x`.

Source: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi,
R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1)
(2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1,
Eqs. (3)–(4). -/
theorem likelihoodRatio_optimality {ω δ : ℝ} (hω : 0 ≤ ω) (hδ : 0 < δ)
    (h₀₀ : 0 < P.labelProb 0 0) :
    P.motifRule ω = likelihoodRatioRule P.bDNADens P.motifWindowDens ω ∧
      (∀ K : X → ℝ, AEMeasurable K P.ref → (∀ᵐ x ∂P.ref, 0 ≤ K x) →
        Integrable (fun x => K x * P.dens x 0 0) P.ref →
          P.populationLoss ω δ (P.motifRule ω) ≤ P.populationLoss ω δ K ∧
            (P.populationLoss ω δ K ≤ P.populationLoss ω δ (P.motifRule ω) →
              ∀ᵐ x ∂P.ref, P.threshold ω * P.motifDens x ≠ P.dens x 0 0 →
                min (K x) 1 = P.motifRule ω x)) ∧
      ∀ x, (1 + P.threshold ω) * P.dens x 0 1 < 1 / 2 * P.structDens 0 x →
        P.motifRule ω x ≤ P.structureRule ω x :=
  ⟨P.motifRule_eq_likelihoodRatioRule ω h₀₀,
    fun _ hK hK0 hKi => ⟨P.populationLoss_motifRule_le hδ.le h₀₀ hK hK0 hKi,
      P.ae_min_one_eq_motifRule hδ h₀₀ hK hK0 hKi⟩,
    fun x h => P.motifRule_le_structureRule hω x h⟩

end WindowLaw

end

end Domains.Biology.ComputationalBiology.NonBDNANoveltyDetection
