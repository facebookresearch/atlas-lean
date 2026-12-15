/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.NestedEffectsLikelihoodWanted

/-!
# Choosing the regularization weight of a nested effects model by AIC

The regularized posterior of a nested effects model weighs the marginal likelihood of a network
against a Laplace prior of weight `λ` around prior edge beliefs. Fröhlich et al. tune `λ` so that
the Akaike information criterion of the network optimizing the regularized posterior becomes
minimal. This module states the number of free edges of a network relative to the prior beliefs,
`freeEdgeCount`, that criterion, `akaikeCriterion`, on the operands of
`WantedExt.Biology.NestedEffectsLikelihoodWanted`, and the set of weights it selects among
supplied candidates, `aicRegularizationChoice`.
-/

@[expose] public section

namespace WantedExt.Biology.NestedEffectsAICWanted

open WantedExt.Biology.NestedEffectsLikelihoodWanted

/-- **Free edges of a nested effects network.** For prior edge beliefs `belief` and a network `Φ`
on `n` signaling genes, the number of ordered pairs `(a, b)` of distinct signaling genes at which
the edge value of `Φ` (`1` for an edge, `0` otherwise) differs from the prior belief `belief a b`.
Diagonal pairs `(a, a)` are not counted. With all prior beliefs `0`, this is the number of edges of
`Φ` between distinct genes.

Source: introduced here, for the number `d(λ, Φ_opt)` of free parameters, "the number of unknown
edges", of the network `Φ_opt` in H. Fröhlich, M. Fellmann, H. Sültmann, A. Poustka and
T. Beißbarth, "Large scale statistical inference of signaling pathways from RNAi and microarray
data", BMC Bioinformatics 8 (2007), 386, section "Regularization", the paragraph after Eq. (14),
https://doi.org/10.1186/1471-2105-8-386. The source does not define unknown edges further. This
count is the one computed by the authors' R package nem 2.60.0 (Bioconductor, commit
ded87f8d6a457bbfc5e4d8571601274ee1fd97e5), `R/network.AIC.R`, lines 2–9, as called from
`R/nemModelSelection.R`, lines 28–33; only the count is taken from the package. -/
noncomputable def freeEdgeCount {n : ℕ} (belief : Fin n → Fin n → ℝ) (Φ : Network n) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 ≠ p.2 ∧ edgeValue (Φ p.1 p.2) ≠ belief p.1 p.2).card

/-- **Akaike information criterion of a nested effects network.** For p-values `D`, alternative
parameters `π` and `β`, an attachment prior `w`, prior edge beliefs `belief` and a network `Φ`, the
criterion is `AIC(Φ) = -2 log P(D | Φ) + 2 d(Φ)`. Here `P(D | Φ)` is the marginal likelihood
`likelihood D π β w Φ`, not the regularized posterior, and `d(Φ)`, the number of free parameters,
is the number `freeEdgeCount belief Φ` of free edges of `Φ` relative to the prior beliefs. The
real logarithm is the logarithm of the likelihood only where the likelihood is positive.

Source: H. Fröhlich, M. Fellmann, H. Sültmann, A. Poustka and T. Beißbarth, "Large scale
statistical inference of signaling pathways from RNAi and microarray data", BMC Bioinformatics 8
(2007), 386, section "Regularization", the paragraph after Eq. (14),
https://doi.org/10.1186/1471-2105-8-386. -/
noncomputable def akaikeCriterion {n m : ℕ} (D : Fin m → Fin n → ℝ) (π β : Fin n → ℝ)
    (w : AttachmentPrior n m) (belief : Fin n → Fin n → ℝ) (Φ : Network n) : ℝ :=
  -2 * Real.log (likelihood D π β w Φ) + 2 * (freeEdgeCount belief Φ : ℝ)

/-- **Regularization weights chosen by the Akaike information criterion.** In the nested effects
model with p-values `D` in `[0, 1]`, alternative parameters `π k ∈ [0, 1]` and `β k > 0`, an
attachment prior `w` that is a probability distribution over signaling genes for each effect gene,
and prior edge beliefs in `[0, 1]`, supply a set `Λ` of nonnegative candidate weights and, for
each candidate `λ`, a network `fit λ` that maximizes the regularized posterior with Laplace edge
prior of weight `λ` (Eq. (14)) among all networks and has positive marginal likelihood. Define the
set of candidates `λ ∈ Λ` at which `AIC(λ, Φ_opt) = -2 log P(D | Φ_opt) + 2 d(λ, Φ_opt)`, with
`Φ_opt = fit λ` and `d(λ, Φ_opt)` the number of free edges of `Φ_opt` relative to the prior beliefs
(`akaikeCriterion`), is minimal over `Λ`. The criterion depends on `λ` only through `Φ_opt`.

The set may be empty, and no minimizer is asserted to exist or to be unique. When the posterior
has several maximizers, the set depends on the supplied fits. The candidates and the fits are
data: no search procedure, no joint optimization over weights and networks, and no property of
the selected weight are claimed.

Source: H. Fröhlich, M. Fellmann, H. Sültmann, A. Poustka and T. Beißbarth, "Large scale
statistical inference of signaling pathways from RNAi and microarray data", BMC Bioinformatics 8
(2007), 386, section "Regularization", Eqs. (12)–(14) and the paragraph after Eq. (14),
https://doi.org/10.1186/1471-2105-8-386. -/
public def_wanted aicRegularizationChoice
    (n m : ℕ) (D : Fin m → Fin n → ℝ) (hD : ∀ i k, D i k ∈ Set.Icc (0 : ℝ) 1)
    (π β : Fin n → ℝ) (hπ : ∀ k, π k ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ k, 0 < β k)
    (w : AttachmentPrior n m) (hw : ∀ Φ i j, 0 ≤ w Φ i j)
    (hw_sum : ∀ Φ i, ∑ j, w Φ i j = 1)
    (belief : Fin n → Fin n → ℝ) (hbelief : ∀ a b, belief a b ∈ Set.Icc (0 : ℝ) 1)
    (Λ : Set ℝ) (hΛ : ∀ lam ∈ Λ, 0 ≤ lam) (fit : ℝ → Network n)
    (hfit : ∀ lam ∈ Λ, ∀ Ψ : Network n,
      posterior D π β w lam belief Ψ ≤ posterior D π β w lam belief (fit lam))
    (hpos : ∀ lam ∈ Λ, 0 < likelihood D π β w (fit lam)) :
    {chosen : Set ℝ // ∀ lam, lam ∈ chosen ↔ lam ∈ Λ ∧
      ∀ lam' ∈ Λ, akaikeCriterion D π β w belief (fit lam) ≤
        akaikeCriterion D π β w belief (fit lam')}

end WantedExt.Biology.NestedEffectsAICWanted
