# Byzantine-robust gradient aggregation (Krum and coordinate-wise trimmed mean)

In distributed/federated SGD with $n$ workers of which at most $f$ are Byzantine, any linear aggregation rule fails under a single malicious worker, whereas Krum (for $n \ge 2f + 3$) and coordinate-wise trimmed mean / median (for $n > 2f$) achieve provable $(\alpha, f)$-Byzantine resilience and optimal statistical error rates.

Consider a distributed stochastic optimization system with $n$ workers in $\mathbb{R}^d$, where at each round honest workers ($n - f$ of them) report independent unbiased gradient estimates $V_i$ of $\nabla F(w)$ with bounded variance $\mathbb{E}\|V_i - \nabla F(w)\|_2^2 \le \sigma^2$, while up to $f$ **Byzantine** workers may transmit arbitrary (omniscient, colluding) vectors in $\mathbb{R}^d$.

1. **Impossibility of linear aggregation:** No non-degenerate linear combination $A(V_1, \dots, V_n) = \sum_{i=1}^n \lambda_i V_i$ is Byzantine-resilient even for $f = 1$: a single Byzantine worker can force $A$ to equal any target vector in $\mathbb{R}^d$.
2. **Krum aggregation (Blanchard–El Mhamdi–Guerraoui–Stainer):** Suppose $n \ge 2f + 3$. For each worker $i$, let $s(i) = \sum_{i \to j} \|V_i - V_j\|_2^2$ sum the squared Euclidean distances to the $n - f - 2$ nearest neighbors of $V_i$, and define $\mathrm{Krum}(V_1, \dots, V_n) = V_{i^*}$ where $i^* \in \arg\min_i s(i)$. Whenever $2\sqrt{2}\,\sigma \sqrt{d} < \|\nabla F(w)\|_2$ (more precisely, $\eta(n, f)\sqrt{d}\,\sigma < \|\nabla F(w)\|_2$ with $\eta(n, f) = \sqrt{2(n - f + \frac{f(n - f - 2) + f^2(n - f - 1)}{n - 2f - 2})}$), Krum is **$(\,\alpha, f)$-Byzantine resilient**: the expected aggregate aligns with $\nabla F(w)$ ($\langle \mathbb{E}[\mathrm{Krum}], \nabla F(w) \rangle \ge (1 - \sin\alpha)\|\nabla F(w)\|_2^2 > 0$) and guarantees almost-sure convergence of SGD to a stationary region.
3. **Coordinate-wise trimmed mean and median (Yin–Chen–Kannan–Bartlett):** For $\beta = f/n < 1/2$ and sub-exponential/bounded-moment gradients with $m$ samples per worker, removing the largest and smallest $\beta n$ values per coordinate and averaging the rest achieves order-optimal statistical estimation error $\tilde{O}(\beta / \sqrt{m} + 1/\sqrt{nm})$ up to logarithmic factors (and admits secure multiparty computation implementations preserving worker gradient privacy).

## Depends on

- [Secure two-party inference with a public architecture](../../privacy-preserving-machine-learning/inference-security-models/secure-inference-functionality.md)

## Proof depends on

- [Secure two-party inference with a public architecture](../../privacy-preserving-machine-learning/inference-security-models/secure-inference-functionality.md)

## Expansion

Break down into: (1) formal definition of $(\alpha, f)$-Byzantine resilience; (2) proof that any linear combination fails for $f = 1$; (3) pigeonhole bound showing that for $n \ge 2f + 3$, every worker's $n - f - 2$ nearest neighbors include at least $n - 2f - 2 \ge 1$ honest workers, bounding $\|V_{i^*} - \nabla F(w)\|_2$; (4) coordinate-wise trimmed-mean concentration bound for $\beta = f/n < 1/2$.

## Sources

- P. Blanchard, E. M. El Mhamdi, R. Guerraoui, and J. Stainer, "Machine learning with adversaries: Byzantine tolerant gradient descent", in *NeurIPS 2017*, pp. 119–129, [https://proceedings.neurips.cc/paper/2017/hash/f4b9ec30ad9f68f89b29639786cb62ef-Abstract.html](https://proceedings.neurips.cc/paper/2017/hash/f4b9ec30ad9f68f89b29639786cb62ef-Abstract.html), Proposition 1 and Theorem 1.
- D. Yin, Y. Chen, R. Kannan, and P. Bartlett, "Byzantine-robust distributed learning: towards optimal statistical rates", in *ICML 2018*, PMLR 80, pp. 5650–5659, [https://proceedings.mlr.press/v80/yin18a.html](https://proceedings.mlr.press/v80/yin18a.html), Theorem 1 and Theorem 2.
- L. He, S. P. Karimireddy, and M. Jaggi, "Secure Byzantine-robust machine learning", arXiv:2006.04747v2 (2020) / *ICLR 2022* workshop.
