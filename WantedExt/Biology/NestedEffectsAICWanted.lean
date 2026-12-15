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
minimal. This module states that criterion, `akaikeCriterion`, on the operands of
`WantedExt.Biology.NestedEffectsLikelihoodWanted`, with the unknown edges it counts supplied with
the model, and the set of weights it selects among supplied candidates, `aicRegularizationChoice`.
-/

@[expose] public section

namespace WantedExt.Biology.NestedEffectsAICWanted

open WantedExt.Biology.NestedEffectsLikelihoodWanted

/-- **Akaike information criterion of a nested effects network.** For p-values `D`, alternative
parameters `π` and `β`, an attachment prior `w`, a weight `λ` and a network `Φ`, the criterion is
`AIC(λ, Φ) = -2 log P(D | Φ) + 2 d(λ, Φ)`. Here `P(D | Φ)` is the marginal likelihood
`likelihood D π β w Φ`, not the regularized posterior, and `d(λ, Φ)`, the number of free
parameters, is the number of unknown edges: the cardinality of the finite set
`unknownEdges λ Φ` of edge positions supplied with the model. The source leaves open what counts
as an unknown edge, for instance whether absent but free positions count and whether the set
depends on the fit, so the set is data rather than derived from the network. The real logarithm
is the logarithm of the likelihood only where the likelihood is positive.

Source: H. Fröhlich, M. Fellmann, H. Sültmann, A. Poustka and T. Beißbarth, "Large scale
statistical inference of signaling pathways from RNAi and microarray data", BMC Bioinformatics 8
(2007), 386, section "Regularization", the paragraph after Eq. (14),
https://doi.org/10.1186/1471-2105-8-386. -/
noncomputable def akaikeCriterion {n m : ℕ} (D : Fin m → Fin n → ℝ) (π β : Fin n → ℝ)
    (w : AttachmentPrior n m) (unknownEdges : ℝ → Network n → Finset (Fin n × Fin n))
    (lam : ℝ) (Φ : Network n) : ℝ :=
  -2 * Real.log (likelihood D π β w Φ) + 2 * ((unknownEdges lam Φ).card : ℝ)

/-- **Regularization weights chosen by the Akaike information criterion.** In the nested effects
model with p-values `D` in `[0, 1]`, alternative parameters `π k ∈ [0, 1]` and `β k > 0`, an
attachment prior `w` that is a probability distribution over signaling genes for each effect gene,
and prior edge beliefs in `[0, 1]`, supply a set `Λ` of nonnegative candidate weights and, for
each candidate `λ`, a network `fit λ` that maximizes the regularized posterior with Laplace edge
prior of weight `λ` (Eq. (14)) among all networks and has positive marginal likelihood. Supply
also, for each weight and network, the finite set `unknownEdges λ Φ` of unknown edges, since the
source leaves open what counts as one. Define the set of candidates `λ ∈ Λ` at which
`AIC(λ, Φ_opt) = -2 log P(D | Φ_opt) + 2 d(λ, Φ_opt)`, with `Φ_opt = fit λ` and
`d(λ, Φ_opt)` the cardinality of `unknownEdges λ Φ_opt` (`akaikeCriterion`), is minimal over `Λ`.

The set may be empty, and no minimizer is asserted to exist or to be unique. When the posterior
has several maximizers, the set depends on the supplied fits. The candidates, the fits and the
unknown edges are data: no search procedure, no joint optimization over weights and networks,
and no property of the selected weight are claimed.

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
    (unknownEdges : ℝ → Network n → Finset (Fin n × Fin n))
    (Λ : Set ℝ) (hΛ : ∀ lam ∈ Λ, 0 ≤ lam) (fit : ℝ → Network n)
    (hfit : ∀ lam ∈ Λ, ∀ Ψ : Network n,
      posterior D π β w lam belief Ψ ≤ posterior D π β w lam belief (fit lam))
    (hpos : ∀ lam ∈ Λ, 0 < likelihood D π β w (fit lam)) :
    {chosen : Set ℝ // ∀ lam, lam ∈ chosen ↔ lam ∈ Λ ∧
      ∀ lam' ∈ Λ, akaikeCriterion D π β w unknownEdges lam (fit lam) ≤
        akaikeCriterion D π β w unknownEdges lam' (fit lam')}

end WantedExt.Biology.NestedEffectsAICWanted
