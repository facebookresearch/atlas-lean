# Lower bounds for randomized incremental methods on finite sums

Randomized methods that query values, gradients and proximal maps of the components of a finite sum of m smooth convex functions need of order m + sqrt(m gamma B^2 / epsilon) queries, and more under strong convexity.

**Theorem (lower bounds for finite-sum optimization).** Let $m \ge 2$ and $F = \frac1m \sum_{i=1}^m f_i$ be minimized over a closed convex set $\mathcal{X} \subseteq \mathbb{R}^d$. An algorithm accesses the components only through the oracle

$$
h_F(x, i, \beta) = \Bigl( f_i(x), \ \nabla f_i(x), \ \operatorname{prox}_{f_i}(x, \beta) \Bigr), \qquad \operatorname{prox}_{f_i}(x, \beta) = \operatorname*{arg\,min}_{u \in \mathcal{X}} \Bigl\{ f_i(u) + \frac{\beta}{2} \|x - u\|^2 \Bigr\},
$$

choosing $(x, i, \beta)$ adaptively and possibly at random, and outputs $\hat x$. Let $x^* \in \arg\min_{\mathcal{X}} F$.

1. (Smooth convex.) For all $\gamma, B, \varepsilon > 0$ and every randomized algorithm there are a dimension $d$, and functions $f_1, \dots, f_m$ on $\mathcal{X} = \{ x \in \mathbb{R}^d : \|x\| \le B \}$ that are convex and $\gamma$-smooth, such that reaching $\mathbb{E}[F(\hat x) - F(x^*)] < \varepsilon$ requires

$$
\Omega\Bigl( m + \sqrt{\frac{m \gamma B^2}{\varepsilon}} \Bigr)
$$

oracle queries. The problem is constrained to the ball, so the minimizer may lie on its boundary and $F(0) - F(x^*)$ need not be small; the bound is not claimed for unconstrained problems.
2. (Smooth strongly convex.) For all $\gamma, \lambda > 0$ with $\gamma / \lambda > 161 m$, every $\varepsilon > 0$, every $\varepsilon_0 > 60 \varepsilon \sqrt{\gamma / (\lambda m)}$ and every randomized algorithm, there are a dimension $d$, a domain $\mathcal{X}$, a starting point $x_0$ and $\gamma$-smooth, $\lambda$-strongly convex $f_1, \dots, f_m$ with $F(x_0) - F(x^*) = \varepsilon_0$ such that reaching $\mathbb{E}[F(\hat x) - F(x^*)] < \varepsilon$ requires

$$
\Omega\Bigl( m + \sqrt{\frac{m \gamma}{\lambda}} \, \log\Bigl( \frac{\varepsilon_0}{\varepsilon} \sqrt{\frac{m \lambda}{\gamma}} \Bigr) \Bigr)
$$

queries.

These match the upper bounds of accelerated variance-reduced methods up to logarithmic factors.

## Expansion

The hard instance splits a high-dimensional chain-like quadratic into $m$ components acting on disjoint blocks of coordinates, so that each query to a component, including a proximal query, reveals at most one new coordinate of its block; a randomized algorithm must therefore make many queries per block in total. Random rotations and Yao's principle extend the deterministic argument to randomized algorithms, which is where the large dimension enters. The conditions $\gamma/\lambda > 161 m$ and $\varepsilon_0 > 60\varepsilon\sqrt{\gamma/(\lambda m)}$ make the logarithm positive and the condition number large compared with $m$. Pages needed: the block-separable chain construction, the information-propagation lemma for gradient and proximal oracles, the error bound for vectors with few nonzero blocks, and the randomization argument.

## Depends on

- [Lower complexity bound for smooth strongly convex minimisation](../../../../../Analysis/convex-analysis-and-variations/lower-complexity-bounds-for-first-order-methods/exists-lower-bound-strongly-convex.md)

## Proof depends on

- [Lower complexity bound for smooth strongly convex minimisation](../../../../../Analysis/convex-analysis-and-variations/lower-complexity-bounds-for-first-order-methods/exists-lower-bound-strongly-convex.md)

## Sources

- B. Woodworth and N. Srebro, *Tight complexity bounds for optimizing composite objectives*, Advances in Neural Information Processing Systems 29 (NeurIPS 2016), 2016; numbering of arXiv:1605.08003v3, Theorems 7 and 8. <https://arxiv.org/abs/1605.08003v3>
- G. Lan and Y. Zhou, *An optimal randomized incremental gradient method*, Mathematical Programming 171, 167-215, 2018, Theorem 3. <https://doi.org/10.1007/s10107-017-1173-0>
