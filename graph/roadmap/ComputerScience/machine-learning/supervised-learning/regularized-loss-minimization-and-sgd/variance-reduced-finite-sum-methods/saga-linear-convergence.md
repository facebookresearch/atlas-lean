# Linear convergence of SAGA for composite finite sums

SAGA, an incremental gradient method with a table of past component gradients, converges linearly on strongly convex composite finite sums and supports proximal steps.

**Theorem (SAGA).** Let $F(x) = \frac1n \sum_{i=1}^n f_i(x) + h(x)$ on $\mathbb{R}^d$, where each $f_i$ is $\mu$-strongly convex and $L$-smooth ($\mu > 0$) and $h$ is proper, closed and convex, with minimizer $x^*$. SAGA keeps a table $\phi_1, \dots, \phi_n$ initialized at $x_0$ and at step $k$ draws $j$ uniformly and independently of the past, sets

$$
w_{k+1} = x_k - \gamma \Bigl( \nabla f_j(x_k) - \nabla f_j(\phi_j^k) + \frac1n \sum_{i=1}^n \nabla f_i(\phi_i^k) \Bigr), \qquad x_{k+1} = \operatorname{prox}_{\gamma h}(w_{k+1}),
$$

and then replaces $\phi_j^{k+1} = x_k$. With $\gamma = 1/(2(\mu n + L))$,

$$
\mathbb{E}\, \|x_k - x^*\|^2 \le \Bigl( 1 - \frac{\mu}{2(\mu n + L)} \Bigr)^{k} \Bigl( \|x_0 - x^*\|^2 + \frac{n}{\mu n + L} \bigl[ f(x_0) - \langle \nabla f(x^*), x_0 - x^* \rangle - f(x^*) \bigr] \Bigr),
$$

where $f = \frac1n \sum_i f_i$. With step $\gamma = 1/(3L)$ it converges linearly with a rate adapted to $\mu$ without knowing it, and for $\mu = 0$ the averaged iterate converges at rate $O(n/k)$.

## Expansion

The proof constructs a Lyapunov function combining $\|x_k - x^*\|^2$ with a weighted sum over the table of Bregman divergences $f_i(\phi_i) - f_i(x^*) - \langle \nabla f_i(x^*), \phi_i - x^* \rangle$, and shows it contracts in expectation by the stated factor, using non-expansiveness of the proximal map and the unbiasedness of the SAGA estimator. Pages needed: the SAGA estimator and its unbiasedness, the variance bound through component Bregman divergences, the Lyapunov contraction lemma, and firm non-expansiveness of the proximal operator.

## Depends on

- [Proximal gradient (forward-backward) method](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/performance-estimation-and-verifiable-modeling/pep-rates-for-first-order-and-splitting-methods/proximal-gradient-method-definition.md)

## Proof depends on

- [Proximal gradient (forward-backward) method](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/performance-estimation-and-verifiable-modeling/pep-rates-for-first-order-and-splitting-methods/proximal-gradient-method-definition.md)

## Sources

- A. Defazio, F. Bach and S. Lacoste-Julien, *SAGA: a fast incremental gradient method with support for non-strongly convex composite objectives*, Advances in Neural Information Processing Systems 27 (NeurIPS 2014), 2014; numbering of arXiv:1407.0202v3, Theorems 1 and 2. <https://arxiv.org/abs/1407.0202v3>
