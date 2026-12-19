# Identifiability of conditionally factorial variational autoencoders

Conditionally factorial exponential-family latent models with an injective mixing function are identifiable up to an affine transformation of the sufficient statistics, and up to componentwise maps under extra conditions; a variational autoencoder that fits the model in the infinite-data limit recovers this class.

**Theorem (identifiability of conditionally factorial latent-variable models).** Let observations $x \in \mathbb{R}^d$ be generated as $x = f(z) + \varepsilon$ with noise $\varepsilon \sim p_\varepsilon$ independent of $z$, where, conditionally on an observed auxiliary variable $u$, the latent $z \in \mathbb{R}^n$ has the factorized exponential-family density

$$
p_{T, \lambda}(z \mid u) = \prod_{i=1}^{n} \frac{Q_i(z_i)}{Z_i(u)} \exp\Bigl( \sum_{j=1}^{k} T_{i,j}(z_i) \lambda_{i,j}(u) \Bigr),
$$

with parameters $\theta = (f, T, \lambda)$. Assume: (i) the set where the characteristic function of $p_\varepsilon$ vanishes has measure zero; (ii) $f$ is injective; (iii) the $T_{i,j}$ are differentiable almost everywhere and, for each $i$, $(T_{i,j})_{1 \le j \le k}$ are linearly independent on every subset of positive measure; and (iv) there are $nk + 1$ values $u^0, \dots, u^{nk}$ such that the $nk \times nk$ matrix $\bigl( \lambda(u^1) - \lambda(u^0), \dots, \lambda(u^{nk}) - \lambda(u^0) \bigr)$ is invertible.

1. (Affine identifiability.) If $(f, T, \lambda)$ and $(\tilde f, \tilde T, \tilde\lambda)$ satisfying these assumptions give the same law of $x$ given $u$ for all $u$, then $T(f^{-1}(x)) = A \tilde T(\tilde f^{-1}(x)) + c$ on the range of $f$, for an invertible $nk \times nk$ matrix $A$ and a vector $c$.
2. (Componentwise identifiability.) If in addition $k \ge 2$, the $T_{i,j}$ are twice differentiable and $f$ has all second-order cross derivatives, or if $k = 1$, the $T_{i,1}$ are not monotonic and all partial derivatives of $f$ are continuous, then $A$ is a block permutation matrix, so the latent coordinates are recovered up to permutation and componentwise transformations.
3. (Consistency of the variational autoencoder.) If the variational family $q_\phi(z \mid x, u)$ contains the true posterior $p_{f, T, \lambda}(z \mid x, u)$ and the evidence lower bound $\mathcal{L}(\theta, \phi)$ is maximized over both $\theta$ and $\phi$, then in the limit of infinite data the learned parameters are equivalent to the true ones in the sense of item 1 (respectively item 2 under its conditions).

## Expansion

Item 1 deconvolves the noise using the nonvanishing characteristic function, takes logarithms of the conditional latent densities at the $nk + 1$ auxiliary values, and subtracts the equation at $u^0$ to eliminate normalizers; invertibility of the $\lambda$-difference matrix then solves for $T$ as an affine function of $\tilde T$, and linear independence of the statistics makes $A$ invertible. Item 2 differentiates this identity twice and uses the cross-derivative structure to force each block of $A$ to act on a single coordinate. Item 3 uses that, when the variational family contains the true posterior, maximizing the evidence lower bound in the infinite-data limit maximizes the likelihood, whose maximizers produce the true law of $x$ given $u$. Pages needed: deconvolution with nonvanishing characteristic functions, conditionally factorial exponential families, the affine identifiability argument, the block-permutation argument, and the tightness of the evidence lower bound.

## Depends on

- [Whitening and orthogonal reduction of linear ICA](../../../../InformationTheory/signal-processing/blind-source-separation-and-ica/whitening-and-orthogonal-reduction.md)

## Proof depends on

- [Whitening and orthogonal reduction of linear ICA](../../../../InformationTheory/signal-processing/blind-source-separation-and-ica/whitening-and-orthogonal-reduction.md)

## Sources

- I. Khemakhem, D. P. Kingma, R. P. Monti and A. Hyvarinen, *Variational autoencoders and nonlinear ICA: a unifying framework*, Proceedings of the 23rd International Conference on Artificial Intelligence and Statistics (AISTATS 2020), PMLR 108, 2207-2217, 2020; numbering of arXiv:1907.04809v4, Theorems 1, 2, 3 and 4. <https://arxiv.org/abs/1907.04809v4>
