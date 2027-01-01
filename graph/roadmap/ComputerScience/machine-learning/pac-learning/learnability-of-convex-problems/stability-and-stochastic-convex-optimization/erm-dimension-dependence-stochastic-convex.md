# ERM sample complexity in stochastic convex optimization grows with dimension

In stochastic convex optimization over the Euclidean unit ball, some empirical risk minimizers need a number of samples growing linearly with the dimension, whereas one-pass stochastic gradient descent and regularized empirical risk minimization need only $O(1/\varepsilon^2)$.

For $d \ge 1$ let $\mathcal{W} = \{w \in \mathbb{R}^d : \|w\|_2 \le 1\}$ and consider distributions $\mathcal{D}$ over convex functions $f : \mathcal{W} \to [0, 1]$ that are $1$-Lipschitz with respect to $\|\cdot\|_2$; $F(w) = \mathbb{E}_{f \sim \mathcal{D}} f(w)$, the sample $f_1, \dots, f_n$ is drawn i.i.d. from $\mathcal{D}$, and an empirical risk minimizer is any $\hat w \in \arg\min_{w \in \mathcal{W}} \frac{1}{n}\sum_{i} f_i(w)$.

**Theorem (Feldman).** There are absolute constants $c, c' > 0$ such that for every $d$ and $\varepsilon \in (0, c')$ and every $n \le c\, d/\varepsilon$, there is a distribution $\mathcal{D}$ of convex $1$-Lipschitz functions on $\mathcal{W}$ for which, with probability at least $1/2$ over the sample, some empirical risk minimizer $\hat w$ satisfies $F(\hat w) - \min_{\mathcal{W}} F \ge \varepsilon$. Thus the uniform-convergence (and worst-case ERM) sample complexity is $\Omega(d/\varepsilon)$ (and $\Omega(\log d/\varepsilon^2)$ in the $\ell_1/\ell_\infty$ setting), while one-pass stochastic gradient descent (by online-to-batch conversion) and regularized ERM (by its stability) achieve excess risk $\varepsilon$ with $O(1/\varepsilon^2)$ samples independent of $d$.

## Expansion

The construction takes a large family of nearly orthogonal unit vectors (a packing on the sphere of size exponential in $d$), defines functions that are flat on most of these directions and penalize a random subset, and shows that with $n \ll d/\varepsilon$ samples some direction is untouched by every sampled function, so an empirical minimizer may move along it while the population risk increases by $\varepsilon$. A good expansion adds pages for the spherical packing lemma and the ERM lower-bound construction.

## Depends on

- [Stochastic convex optimization is learnable without uniform convergence](convex-learnability-without-uniform-convergence.md)
- [Convex-Lipschitz-bounded and convex-smooth-bounded learning problems](../convex-lipschitz-bounded-and-convex-smooth-bounded-learning.md)

## Proof depends on

- [Stochastic convex optimization is learnable without uniform convergence](convex-learnability-without-uniform-convergence.md)
- [SGD rates and learnability of convex-Lipschitz-bounded problems](../sgd-rates-and-learnability-of-convex-lipschitz-bounded-probl.md)

## Sources

- Vitaly Feldman, *Generalization of ERM in stochastic convex optimization: the dimension strikes back*, Advances in Neural Information Processing Systems 29 (NeurIPS 2016) (2016), Theorems 3.3 and 3.7 (dimension-dependent lower bounds for ERM in stochastic convex optimization). [https://proceedings.neurips.cc/paper_files/paper/2016/hash/8c01a75941549a705cf7275e41b21f0d-Abstract.html](https://proceedings.neurips.cc/paper_files/paper/2016/hash/8c01a75941549a705cf7275e41b21f0d-Abstract.html)
