# Explicit and implicit score matching objectives

Explicit score matching minimizes expected squared error against the unknown data score $\nabla \log p$, whereas implicit score matching replaces the unknown score with the model divergence $\nabla \cdot s_\theta$.

Let $d \ge 1$ be an integer, let $p$ be a strictly positive $C^1$ probability density on $\mathbb{R}^d$ with Stein score function $\psi_p(x) = \nabla \log p(x)$, and let $s_\theta : \mathbb{R}^d \to \mathbb{R}^d$ be a $C^1$ model score vector field indexed by parameters $\theta \in \Theta$.

1. **Explicit score matching (ESM) objective (Hyvärinen, Equation (2)).** Provided $s_\theta, \psi_p \in L^2(p)$, the Fisher-divergence training objective is

    $$
    J_{\mathrm{ESM}}(\theta) = \frac{1}{2} \int_{\mathbb{R}^d} \bigl\|s_\theta(x) - \nabla \log p(x)\bigr\|_2^2 \, p(x)\, dx.
    $$

2. **Implicit score matching (ISM) objective (Hyvärinen, Equation (3)).** Provided $\|s_\theta\|_2^2$ and $\nabla \cdot s_\theta = \sum_{i=1}^d \partial_{x_i} (s_\theta)_i$ belong to $L^1(p)$, the score-free implicit objective is

    $$
    J_{\mathrm{ISM}}(\theta) = \int_{\mathbb{R}^d} \left( \frac{1}{2} \|s_\theta(x)\|_2^2 + \nabla \cdot s_\theta(x) \right) p(x)\, dx.
    $$

Notice that $J_{\mathrm{ISM}}$ depends on $p$ only through expectations over data samples, eliminating the normalizing constant of an energy-based model $p_\theta(x) = \tilde{p}_\theta(x) / Z(\theta)$.

## Depends on

- [Divergence is the trace of the Jacobian](../divergence-eq-trace-jacobian.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)

## Proof depends on

- [Divergence is the trace of the Jacobian](../divergence-eq-trace-jacobian.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)

## Background

- [Score and optimal denoiser for Gaussian data](../gaussian-data-score-and-denoiser.md): Gaussian special case of score and denoiser

## Sources

- A. Hyvärinen, *Estimation of non-normalized statistical models by score matching*, Journal of Machine Learning Research 6(24) (2005), 695–709, Section 2, Equations (2) and (3). <https://jmlr.org/papers/v6/hyvarinen05a.html>
