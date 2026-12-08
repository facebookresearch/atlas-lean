/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.IntronJaccard
public import MathlibExt.Probability.Distributions.BetaBinomial
public import MathlibExt.Probability.Statistics.MultipleTesting.BenjaminiHochberg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Intron Jaccard quantification and the FRASER 2.0 outlier model -/

@[expose] public section

namespace WantedExt.Biology.IntronJaccardWanted

open Finset Domains.Biology.Omics.IntronJaccard
open MathlibExt.Probability.Statistics.MultipleTesting

/-- The raw intron Jaccard index of the intron `j = (d, a)`: `none` when no read gives evidence at
its donor or its acceptor (the union `D ∪ A` of the donor-associated observations `D` at `d` and
the acceptor-associated observations `A` at `a` is empty), and otherwise `some (intronJaccard j)`,
the ratio `|D ∩ A| / |D ∪ A|`. -/
noncomputable def rawIntronJaccard {Site ι κ : Type*} [DecidableEq Site]
    [DecidableEq ι] [DecidableEq κ] (x : AlignedReads Site ι κ) (j : Site × Site) :
    Option ℝ :=
  if (x.donorObservations j.1 ∪ x.acceptorObservations j.2).card = 0 then none
  else some (x.intronJaccard j)

/-- The pseudocount-smoothed ratio `(k + α) / (n + 2 α)` of `k` successes in `n` trials with
pseudocount `α`. For `α > 0` its denominator is positive also when `n = 0`. -/
noncomputable def smoothedRatio (k n : ℕ) (α : ℝ) : ℝ :=
  ((k : ℝ) + α) / ((n : ℝ) + 2 * α)

/-- A fitted encoder and decoder share a latent representation across samples. The dispersion
is indexed only by intron. Training supplies these together; the decoder predicts proportions.
The open intervals exclude the singular beta-binomial shape parameters. -/
structure FittedAutoencoder (m latent : ℕ) where
  encoder : (Fin m → ℝ) → (Fin latent → ℝ)
  decoder : (Fin latent → ℝ) → (Fin m → Set.Ioo (0 : ℝ) 1)
  dispersion : Fin m → Set.Ioo (0 : ℝ) 1

/-- Two-sided count p-value with both tails inclusive, capped at one:
`2 * min {1/2, P(K ≤ k), P(K ≥ k)}` for a mass function supported on `0, …, n`.
Source: Mertes et al. (2021), Methods, Equation (5),
https://doi.org/10.1038/s41467-020-20573-7. -/
noncomputable def twoSidedCountPValue (n : ℕ) (mass : ℕ → ℝ) (k : ℕ) : ℝ :=
  2 * min (1 / 2) (min (∑ t ∈ range (n + 1) with t ≤ k, mass t)
    (∑ t ∈ range (n + 1) with k ≤ t, mass t))

/-- Holm's adjusted p-value: the running maximum of the scaled sorted p-values, capped at one.
Counting strictly smaller p-values uses the first rank of each tie. -/
noncomputable def holmAdjusted {m : ℕ} (G : Finset (Fin m)) (hG : G.Nonempty)
    (p : Fin m → ℝ) (j : Fin m) : ℝ :=
  min 1 ((G.image fun l =>
    if p l ≤ p j then ((G.card - (G.filter fun t => p t < p l).card : ℕ) : ℝ) * p l
    else 0).max' (G.image_nonempty.mpr hG))

/-- Gene p-values are minima after correcting the introns within that gene. -/
noncomputable def genePValue {m : ℕ} (G : Finset (Fin m)) (hG : G.Nonempty)
    (p : Fin m → ℝ) : ℝ :=
  (G.image (holmAdjusted G hG p)).min' (G.image_nonempty.mpr hG)

/-- Benjamini–Yekutieli is applied to the gene p-values separately in each sample: sample `i`
rejects the genes that the Benjamini–Hochberg procedure at level `q / H(g)` rejects for the gene
p-values `genePValue (genes a) (hgenes a) (p i)`, where `H(g) = harmonic g` is the `g`-th harmonic
number. -/
noncomputable def fraser2Rejections {s m g : ℕ} (genes : Fin g → Finset (Fin m))
    (hgenes : ∀ a, (genes a).Nonempty) (p : Fin s → Fin m → ℝ) (q : ℝ) :
    Fin s → Finset (Fin g) :=
  fun i => bhRejections (q / harmonic g) (fun a => genePValue (genes a) (hgenes a) (p i))

/-- Intron Jaccard quantification in evidence units and its FRASER 2.0 refinement.
Each sample has finitely many junction observations and non-split reads. An intron is its
donor–acceptor pair, with distinct sites; `I` contains every observed split-read intron.
The donor and acceptor observation sets reuse `AlignedReads`: a non-split read spanning both
boundaries supplies two distinct units, while their intersection contains exactly the target
intron's junctions. The raw ratio is defined precisely for nonempty unions, has the stated
split/boundary-count formula and belongs to `[0,1]`.

Positive pseudocount smoothing belongs to `(0,1)` even with no evidence. Its logits across
all samples are the input to `fit`, which abstracts the denoising autoencoder training algorithm
and supplies a shared encoder/decoder and the intron-specific dispersion fitted alongside it.
The fitted proportions and dispersions use `(0,1)`, the nonsingular beta-binomial regime.
Each observed count is tested using the inclusive two-sided beta-binomial p-value of Mertes
et al. (2021), Equation (5). The conditional mean is trials times fitted proportion.
Holm correction is within each nonempty gene and sample, followed by the gene minimum and
Benjamini–Yekutieli across genes within each sample. At a level `q ∈ [0,1]`, a gene is rejected
exactly when its corrected p-value is at most a qualifying step-up threshold: at least `r` genes
are at most `q * r / (g * harmonic g)` for some rank `1 ≤ r ≤ g`.

Sources: I. F. Scheller, K. Lutz, C. Mertes, V. A. Yépez and J. Gagneur,
"Improved detection of aberrant splicing with FRASER 2.0 and the intron Jaccard index",
American Journal of Human Genetics 110 (2023), 2056–2067, Material and methods,
"Splicing quantification with the intron Jaccard index", "Denoising autoencoder" and
"Multiple-testing correction and effect-size cutoff", Figure 1,
https://doi.org/10.1016/j.ajhg.2023.10.014;
C. Mertes, I. F. Scheller, V. A. Yépez et al., "Detection of aberrant splicing events
in RNA-seq data using FRASER", Nature Communications 12 (2021), 529, Methods,
beta-binomial model, Equation (5), https://doi.org/10.1038/s41467-020-20573-7. -/
public theorem_wanted intronJaccard_spec {Site ι κ : Type*} [DecidableEq Site]
    [DecidableEq ι] [DecidableEq κ] (s m g latent : ℕ)
    (samples : Fin s → AlignedReads Site ι κ) (introns : Fin m → Site × Site)
    (hj : ∀ j, (introns j).1 ≠ (introns j).2)
    (I : Finset (Site × Site)) (hI : ∀ i r, r ∈ (samples i).split → (samples i).intron r ∈ I)
    (genes : Fin g → Finset (Fin m)) (hgenes : ∀ a, (genes a).Nonempty)
    (α : ℝ) (hα : 0 < α)
    (fit : (Fin s → Fin m → ℝ) → FittedAutoencoder m latent) (i : Fin s) (j : Fin m) :
    let x := samples i
    let J := introns j
    let D := x.donorObservations J.1
    let A := x.acceptorObservations J.2
    let k := (D ∩ A).card
    let n := (D ∪ A).card
    let input := fun a b =>
      let y := samples a
      let K := introns b
      let z := smoothedRatio (y.donorObservations K.1 ∩ y.acceptorObservations K.2).card
        (y.donorObservations K.1 ∪ y.acceptorObservations K.2).card α
      Real.log (z / (1 - z))
    let fitted := fit input
    let predicted := fun a b => (fitted.decoder (fitted.encoder (input a)) b).val
    let ρ := fun b => (fitted.dispersion b).val
    let law := fun a b =>
      let y := samples a
      let K := introns b
      ProbabilityTheory.betaBinomialPMF
        (y.donorObservations K.1 ∪ y.acceptorObservations K.2).card
        (predicted a b * ((1 - ρ b) / ρ b))
        ((1 - predicted a b) * ((1 - ρ b) / ρ b))
    let p := fun a b =>
      let y := samples a
      let K := introns b
      twoSidedCountPValue (y.donorObservations K.1 ∪ y.acceptorObservations K.2).card
        (law a b) (y.donorObservations K.1 ∩ y.acceptorObservations K.2).card
    let geneP := fun a => genePValue (genes a) (hgenes a) (p i)
    (D ∩ A = {r ∈ x.split | x.intron r = J}.map Function.Embedding.inl) ∧
    (∀ r ∈ x.nonSplit, J.1 ∈ x.spans r → J.2 ∈ x.spans r →
      Sum.inr (r, J.1) ∈ D ∧ Sum.inr (r, J.2) ∈ A ∧
        (Sum.inr (r, J.1) : ι ⊕ κ × Site) ≠ Sum.inr (r, J.2)) ∧
    (k = #{r ∈ x.split | x.intron r = J}) ∧
    ((n : ℝ) =
      ∑ K ∈ I with K.1 = J.1, (#{r ∈ x.split | x.intron r = K} : ℝ) +
      ∑ K ∈ I with K.2 = J.2, (#{r ∈ x.split | x.intron r = K} : ℝ) +
      ∑ t ∈ {J.1, J.2}, (#{r ∈ x.nonSplit | t ∈ x.spans r} : ℝ) -
      #{r ∈ x.split | x.intron r = J}) ∧
    ((0 < n) ↔ (∃ r ∈ x.split, (x.intron r).1 = J.1 ∨ (x.intron r).2 = J.2) ∨
      ∃ r ∈ x.nonSplit, J.1 ∈ x.spans r ∨ J.2 ∈ x.spans r) ∧
    ((rawIntronJaccard x J = none) ↔ n = 0) ∧
    (0 < n → rawIntronJaccard x J = some ((k : ℝ) / n) ∧
      x.intronJaccard J = (#{r ∈ x.split | x.intron r = J} : ℝ) /
        (∑ K ∈ I with K.1 = J.1, (#{r ∈ x.split | x.intron r = K} : ℝ) +
        ∑ K ∈ I with K.2 = J.2, (#{r ∈ x.split | x.intron r = K} : ℝ) +
        ∑ t ∈ {J.1, J.2}, (#{r ∈ x.nonSplit | t ∈ x.spans r} : ℝ) -
        #{r ∈ x.split | x.intron r = J}) ∧ x.intronJaccard J ∈ Set.Icc 0 1) ∧
    (0 < (n : ℝ) + 2 * α ∧ smoothedRatio k n α ∈ Set.Ioo 0 1) ∧
    (n = 0 → smoothedRatio k n α = 1 / 2) ∧
    (∑ t ∈ range (n + 1), (t : ℝ) * law i j t = n * predicted i j) ∧
    (∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ a : Fin g,
      a ∈ fraser2Rejections genes hgenes p q i ↔
        ∃ r ∈ Icc 1 g,
          r ≤ #{b : Fin g | geneP b ≤ (q / harmonic g) * (r : ℝ) / g} ∧
          geneP a ≤ (q / harmonic g) * (r : ℝ) / g)

end WantedExt.Biology.IntronJaccardWanted
