# Impossibility of unsupervised disentanglement

Without inductive biases, disentanglement cannot be learned from observations alone: for any factorized latent law there are infinitely many entangling bijections that leave the latent distribution unchanged.

**Theorem (impossibility of unsupervised disentanglement).** Let $d > 1$ and let $z \in \mathbb{R}^d$ have a factorized density $p(z) = \prod_{i=1}^{d} p(z_i)$. Then there is an infinite family of bijections $f : \operatorname{supp}(z) \to \operatorname{supp}(z)$ such that

$$
\frac{\partial f_i(u)}{\partial u_j} \ne 0 \quad \text{almost everywhere, for all } i, j, \qquad \text{and} \qquad f(z) \overset{d}{=} z .
$$

Consequently, for any generative model $x = g(z)$, the models $x = g(z)$ and $x = g(f(z))$ induce the same distribution of observations $x$, while the latent coordinates of the second are entangled with those of the first: every coordinate of $f(z)$ depends on every coordinate of $z$. Hence, from observations of $x$ alone, no method can identify a disentangled representation without inductive biases on the models and the data.

## Expansion

The proof transforms $z$ to a standard Gaussian vector coordinatewise through the cumulative distribution and Gaussian quantile functions, applies any rotation $R$ with all entries nonzero (which preserves the standard Gaussian law and mixes all coordinates), and maps back coordinatewise; the composition preserves $p$ and has all partial derivatives nonzero almost everywhere. Pages needed: the coordinatewise transport of a factorized law to a standard Gaussian, rotation invariance of the standard Gaussian, rotations with all entries nonzero, and the chain-rule computation of the partial derivatives.

## Depends on

None.

## Proof depends on

None.

## Sources

- F. Locatello, S. Bauer, M. Lucic, G. Raetsch, S. Gelly, B. Schoelkopf and O. Bachem, *Challenging common assumptions in the unsupervised learning of disentangled representations*, Proceedings of the 36th International Conference on Machine Learning (ICML 2019), PMLR 97, 4114-4124, 2019; numbering of arXiv:1811.12359v4, Theorem 1. <https://arxiv.org/abs/1811.12359v4>
