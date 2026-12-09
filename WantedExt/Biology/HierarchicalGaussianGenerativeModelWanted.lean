/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.GaussianDensity
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

namespace WantedExt.Biology.HierarchicalGaussianGenerativeModelWanted

open Matrix
open scoped ContDiff

/-- The hierarchy state: the state at layer `0` is `y ∈ ℝ^{d_0}` and at a layer `ℓ` with
`1 ≤ ℓ ≤ L` it is `x_ℓ ∈ ℝ^{d_ℓ}`. -/
def hierarchyState {L : ℕ} (d : ℕ → ℕ) (y : EuclideanSpace ℝ (Fin (d 0)))
    (x : (l : Fin L) → EuclideanSpace ℝ (Fin (d (l.val + 1))))
    (l : Fin (L + 1)) : EuclideanSpace ℝ (Fin (d l.val)) :=
  Fin.cases y x l

/-- For a layer `ℓ < L` the prediction is the top-down prediction `g_{ℓ+1}(x_{ℓ+1}; θ_{ℓ+1})`
of the latent one layer up (`g l (θ l)` applied to `x l` for `l : Fin L`); at the top
layer `L` it is the prior mean `μp`. -/
def layerPrediction {L : ℕ} (d : ℕ → ℕ) (Θ : Fin L → Type*)
    (g : (l : Fin L) → Θ l → EuclideanSpace ℝ (Fin (d (l.val + 1))) →
      EuclideanSpace ℝ (Fin (d l.val)))
    (θ : (l : Fin L) → Θ l) (μp : EuclideanSpace ℝ (Fin (d L)))
    (x : (l : Fin L) → EuclideanSpace ℝ (Fin (d (l.val + 1))))
    (l : Fin (L + 1)) : EuclideanSpace ℝ (Fin (d l.val)) :=
  Fin.lastCases μp (fun k => g k (θ k) (x k)) l

/-- The product `N(x_L; μp, Σ_L) · ∏_{ℓ=1}^{L} N(x_{ℓ-1}; g_ℓ(x_ℓ; θ_ℓ), Σ_{ℓ-1})` with `x_0 = y`,
where `N(·; m, Σ)` is the multivariate Gaussian density with mean `m` and covariance `Σ`
(a probability density for positive definite `Σ`, by
`MetaMathlibExt.multivariateGaussian_eq_withDensity`). -/
noncomputable def jointDensity {L : ℕ} (d : ℕ → ℕ) (Θ : Fin L → Type*)
    (g : (l : Fin L) → Θ l → EuclideanSpace ℝ (Fin (d (l.val + 1))) →
      EuclideanSpace ℝ (Fin (d l.val)))
    (θ : (l : Fin L) → Θ l)
    (cov : (l : Fin (L + 1)) → Matrix (Fin (d l.val)) (Fin (d l.val)) ℝ)
    (μp : EuclideanSpace ℝ (Fin (d L))) (y : EuclideanSpace ℝ (Fin (d 0)))
    (x : (l : Fin L) → EuclideanSpace ℝ (Fin (d (l.val + 1)))) : ℝ :=
  MetaMathlibExt.multivariateGaussianPDFReal μp (cov (Fin.last L))
      (hierarchyState d y x (Fin.last L)) *
    ∏ l : Fin L, MetaMathlibExt.multivariateGaussianPDFReal (g l (θ l) (x l))
      (cov l.castSucc) (hierarchyState d y x l.castSucc)

/-- **Negative log joint density of the hierarchical Gaussian generative model.**
For depth $L \ge 1$, positive layer dimensions, smooth top-down maps $g_\ell(\cdot; \theta_\ell)$
with parameters $\theta_\ell$, a prior mean $\mu_p$ and symmetric positive definite covariances
$\Sigma$, the precisions $\Pi_\ell = \Sigma_\ell^{-1}$ are symmetric positive definite. For an
observation $y$ and latent states $x_\ell$, with $x_0 = y$, `jointDensity` is the prior
$N(x_L; \mu_p, \Sigma_L)$ times the conditionals
$N(x_\ell; g_{\ell+1}(x_{\ell+1}; \theta_{\ell+1}), \Sigma_\ell)$, where $N(\cdot; m, \Sigma)$ is
the multivariate Gaussian density. Its negative logarithm equals one half times the sum of the
prediction-error quadratic forms plus one half times the sum of the Gaussian log-determinant
normalizers. `layerPrediction` gives $\hat x_\ell = g_{\ell+1}(x_{\ell+1}; \theta_{\ell+1})$ below
the top and $\hat x_L = \mu_p$. Index $l \in \mathrm{Fin}\,L$ corresponds to hierarchy level
$\ell = l.\mathrm{val} + 1$; latent $x(l)$ is the state $x_{l.\mathrm{val} + 1}$ at that level.

The equality retains all normalization constants. The second sum is independent of the latent state,
so omitting it gives the energy up to constants independent of the latent states $x_\ell$.

Source: R. P. N. Rao and D. H. Ballard, "Predictive coding in the visual cortex: a functional
interpretation of some extra-classical receptive-field effects", Nature Neuroscience 2 (1999),
79–87, https://doi.org/10.1038/4580.

Source: K. Friston, "A theory of cortical responses", Philosophical Transactions of the Royal
Society B 360 (2005), 815–836, §3(e), Eqs. (3.8)–(3.10), https://doi.org/10.1098/rstb.2005.1622. The
source does not state the normalising constants.

Source: R. Bogacz, "A tutorial on the free-energy framework for modelling perception and learning",
Journal of Mathematical Psychology 76 (2017), 198–211, https://doi.org/10.1016/j.jmp.2015.11.003. -/
theorem_wanted neg_log_jointDensity_eq {L : ℕ} (hL : 1 ≤ L)
    (d : ℕ → ℕ) (hd : ∀ l ≤ L, 1 ≤ d l) (Θ : Fin L → Type*)
    (g : (l : Fin L) → Θ l → EuclideanSpace ℝ (Fin (d (l.val + 1))) →
      EuclideanSpace ℝ (Fin (d l.val)))
    (hg : ∀ l θ, ContDiff ℝ ∞ (g l θ)) (θ : (l : Fin L) → Θ l)
    (cov : (l : Fin (L + 1)) → Matrix (Fin (d l.val)) (Fin (d l.val)) ℝ)
    (hcov : ∀ l, (cov l).PosDef) (μp : EuclideanSpace ℝ (Fin (d L))) :
    (∀ l, ((cov l)⁻¹).PosDef) ∧
      ∀ (y : EuclideanSpace ℝ (Fin (d 0)))
        (x : (l : Fin L) → EuclideanSpace ℝ (Fin (d (l.val + 1)))),
        -Real.log (jointDensity d Θ g θ cov μp y x) =
          (1 / 2 : ℝ) * (∑ l : Fin (L + 1),
            let e := hierarchyState d y x l - layerPrediction d Θ g θ μp x l
            WithLp.ofLp e ⬝ᵥ (cov l)⁻¹ *ᵥ WithLp.ofLp e) +
          (1 / 2 : ℝ) * ∑ l : Fin (L + 1), Real.log (((2 * Real.pi) • cov l).det)

end WantedExt.Biology.HierarchicalGaussianGenerativeModelWanted
