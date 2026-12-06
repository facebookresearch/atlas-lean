# Gaussian integration by parts and spin-glass interpolation derivative

For two independent centered Gaussian Hamiltonians $X(\sigma)$ and $Y(\sigma)$ on a finite configuration space $\Sigma$, differentiating the free energy along $\sqrt{t}\, X + \sqrt{1 - t}\, Y$ yields an exact two-replica covariance difference.

Let $\Sigma$ be a finite nonempty configuration set, let $X = (X(\sigma))_{\sigma \in \Sigma}$ and $Y = (Y(\sigma))_{\sigma \in \Sigma}$ be independent centered Gaussian vectors with covariance matrices $C_X(\sigma^1, \sigma^2) = \mathbb{E}[X(\sigma^1) X(\sigma^2)]$ and $C_Y(\sigma^1, \sigma^2) = \mathbb{E}[Y(\sigma^1) Y(\sigma^2)]$, and let $h : \Sigma \to \mathbb{R}$ be deterministic. For $t \in [0, 1]$, define the interpolating Hamiltonian and quenched free energy

$$
H_t(\sigma) = \sqrt{t}\, X(\sigma) + \sqrt{1 - t}\, Y(\sigma) + h(\sigma),
\qquad
\varphi(t) = \mathbb{E} \log \sum_{\sigma \in \Sigma} e^{H_t(\sigma)},
$$

and let $\langle \cdot \rangle_t$ denote the Gibbs average with respect to $H_t$ (and its product over independent replicas $\sigma^1, \sigma^2$).

**Lemma (Gaussian integration by parts and smart-path derivative).**

1. (Multivariate Stein / Gaussian integration by parts.) For any centered Gaussian vector $G = (G_1, \dots, G_M)$ and $C^1$ function $F : \mathbb{R}^M \to \mathbb{R}$ of at most moderate (polynomial/exponential-controlled) growth,

$$
\mathbb{E}[G_i\, F(G)] = \sum_{j=1}^{M} \mathbb{E}[G_i G_j]\, \mathbb{E}[\partial_j F(G)].
$$

2. (Gaussian interpolation formula.) For every $t \in (0, 1)$, $\varphi$ is differentiable and

$$
\varphi'(t) = \frac{1}{2}\, \mathbb{E} \Big\langle \big(C_X(\sigma^1, \sigma^1) - C_Y(\sigma^1, \sigma^1)\big) - \big(C_X(\sigma^1, \sigma^2) - C_Y(\sigma^1, \sigma^2)\big) \Big\rangle_t.
$$

In particular, when $C_X(\sigma, \sigma) = C_Y(\sigma, \sigma)$ is constant on the diagonal and $C_X(\sigma^1, \sigma^2) \le C_Y(\sigma^1, \sigma^2)$ everywhere, $\varphi'(t) \ge 0$ so $\varphi(0) \le \varphi(1)$.

## Depends on

- [Partition function of a finite system](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/partition-function.md): finite-state partition function $\sum_{\sigma \in \Sigma} e^{H_t(\sigma)}$
- [The Gaussian integral equals √π](../../../Physics/quantum-mechanics/particle-in-a-box-and-one-dimensional-models/gaussian-moment-zero.md): one-dimensional Gaussian integration baseline

## Proof depends on

- [Partition function of a finite system](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/partition-function.md): differentiation of $\log \sum_\sigma e^{H_t(\sigma)}$
- [The Gaussian integral equals √π](../../../Physics/quantum-mechanics/particle-in-a-box-and-one-dimensional-models/gaussian-moment-zero.md): Gaussian integration by parts

## Background

- [Sherrington–Kirkpatrick Hamiltonian](../sherrington-kirkpatrick-model/hamiltonian.md): Sherrington–Kirkpatrick Gaussian Hamiltonian
- [Free energy of the SK model](../sherrington-kirkpatrick-model/free-energy.md): quenched free energy $\mathbb{E}\log Z_N$
- [Covariance function of the SK model](../sherrington-kirkpatrick-model/sk-covariance.md): overlap covariance structure of centered Gaussian spin Hamiltonians

## Sources

- D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer Monographs in Mathematics, 2013, Chapter 1, Lemma 1.1, [doi:10.1007/978-1-4614-6289-7](https://doi.org/10.1007/978-1-4614-6289-7).
- M. Talagrand, *Mean Field Models for Spin Glasses, Volume I*, Ergebnisse der Mathematik 54, Springer, 2011, Lemma 1.3.1, [doi:10.1007/978-3-642-15202-3](https://doi.org/10.1007/978-3-642-15202-3).
