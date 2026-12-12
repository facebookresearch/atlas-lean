# Infinitely wide neural networks converge to Gaussian processes

As the widths of a randomly initialized fully connected network tend to infinity, its outputs at finitely many inputs become a centered Gaussian process with an explicit layerwise kernel.

**Theorem (Gaussian-process limit of wide networks).** Fix depth $L \ge 1$, an input dimension $d_0$, and a continuous activation $\phi$ with $|\phi(t)| \le a + b |t|$. Let a network have hidden widths $n_1, \dots, n_L$ and pre-activations

$$
z^{(1)}(x) = W^{(1)} x + b^{(1)}, \qquad z^{(l+1)}(x) = W^{(l+1)} \phi\bigl( z^{(l)}(x) \bigr) + b^{(l+1)},
$$

with $n_0 = d_0$ and all entries of $W^{(l)}$ and $b^{(l)}$ independent, $W^{(l)}_{ij} \sim N(0, \sigma_w^2 / n_{l-1})$ and $b^{(l)}_i \sim N(0, \sigma_b^2)$, where $\sigma_w^2 > 0$ and $\sigma_b^2 \ge 0$. As $\min_l n_l \to \infty$, for every finite set of inputs $x_1, \dots, x_m$ the joint law of each output coordinate $\bigl( z^{(L+1)}_1(x_1), \dots, z^{(L+1)}_1(x_m) \bigr)$ converges to a centered Gaussian vector with covariance $K^{(L+1)}(x_a, x_b)$, where $K^{(1)}(x, x') = \sigma_b^2 + \sigma_w^2 \langle x, x' \rangle / d_0$ and

$$
K^{(l+1)}(x, x') = \sigma_b^2 + \sigma_w^2 \, \mathbb{E}\bigl[ \phi(u) \phi(v) \bigr], \qquad (u, v) \sim N\Bigl( 0, \begin{pmatrix} K^{(l)}(x,x) & K^{(l)}(x,x') \\ K^{(l)}(x',x) & K^{(l)}(x',x') \end{pmatrix} \Bigr).
$$

Distinct output coordinates become independent.

## Expansion

For one hidden layer this is the multivariate central limit theorem applied to a sum of i.i.d. terms; for several layers one conditions on the previous layer and shows that the empirical covariance of its activations converges in probability to the deterministic kernel, using exchangeability and a uniform integrability bound from the linear growth of $\phi$. Pages needed: the layerwise kernel recursion, the conditional Gaussianity of each layer given the previous one, convergence of empirical activation covariances, and the multivariate CLT for triangular arrays.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. M. Neal, *Bayesian Learning for Neural Networks*, Lecture Notes in Statistics 118, Springer, 1996, Chapter 2. <https://doi.org/10.1007/978-1-4612-0745-0>
- A. G. de G. Matthews, J. Hron, M. Rowland, R. E. Turner and Z. Ghahramani, *Gaussian process behaviour in wide deep neural networks*, International Conference on Learning Representations (ICLR 2018), 2018; numbering of arXiv:1804.11271v2, Theorem 4. <https://arxiv.org/abs/1804.11271v2>
