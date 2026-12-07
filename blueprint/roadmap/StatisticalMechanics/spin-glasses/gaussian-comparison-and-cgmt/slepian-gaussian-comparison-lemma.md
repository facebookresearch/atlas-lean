# Slepian's Gaussian comparison lemma

If two centered Gaussian vectors $X, Y \in \mathbb{R}^n$ have equal coordinate variances and $X$ is at least as positively correlated as $Y$ entrywise, then $\max_i X_i$ is stochastically dominated by $\max_i Y_i$.

Let $n \ge 1$, and let $X = (X_1, \dots, X_n)$ and $Y = (Y_1, \dots, Y_n)$ be centered Gaussian vectors in $\mathbb{R}^n$.

**Theorem (Slepian, 1962; Vershynin, Theorem 7.2.1).** Assume that

$$
\mathbb{E}\bigl[X_i^2\bigr] = \mathbb{E}\bigl[Y_i^2\bigr] \quad \text{for all } 1 \le i \le n,
\qquad
\text{and}
\qquad
\mathbb{E}\bigl[X_i X_j\bigr] \ge \mathbb{E}\bigl[Y_i Y_j\bigr] \quad \text{for all } 1 \le i, j \le n
$$

(equivalently, $\mathbb{E}[(X_i - X_j)^2] \le \mathbb{E}[(Y_i - Y_j)^2]$ together with equal variances). Then:

1. (Orthant comparison.) For every vector of thresholds $(t_1, \dots, t_n) \in \mathbb{R}^n$,

$$
\mathbb{P}\bigl(\forall i \in \{1, \dots, n\},\ X_i \le t_i\bigr) \ge \mathbb{P}\bigl(\forall i \in \{1, \dots, n\},\ Y_i \le t_i\bigr).
$$

2. (Stochastic domination of the maximum.) Taking $t_1 = \dots = t_n = t$ yields, for every $t \in \mathbb{R}$,

$$
\mathbb{P}\Bigl(\max_{1 \le i \le n} X_i \ge t\Bigr) \le \mathbb{P}\Bigl(\max_{1 \le i \le n} Y_i \ge t\Bigr),
\qquad
\text{and hence}
\qquad
\mathbb{E}\Bigl[\max_{1 \le i \le n} X_i\Bigr] \le \mathbb{E}\Bigl[\max_{1 \le i \le n} Y_i\Bigr].
$$

*Proof idea.* Approximate the indicator $\prod_{i=1}^n \mathbf{1}\{x_i \le t_i\}$ from below and above by smooth product functions $f(x) = \prod_{i=1}^n h_i(x_i)$ with each $h_i : \mathbb{R} \to [0, 1]$ smooth and nonincreasing ($h_i' \le 0$). For every $i \neq j$, $\partial_i \partial_j f(x) = h_i'(x_i) h_j'(x_j) \prod_{k \neq i, j} h_k(x_k) \ge 0$. Applying Kahane's interpolation inequality with $\Sigma^X_{ii} = \Sigma^Y_{ii}$ and $\Sigma^X_{ij} \ge \Sigma^Y_{ij}$ gives $\frac{d}{dt}\mathbb{E}[f(Z(t))] \ge 0$, so $\mathbb{E}[f(X)] \ge \mathbb{E}[f(Y)]$. Passing to the indicator limit yields part 1, and integrating the tail yields part 2.

## Depends on

- [Kahane's Gaussian interpolation inequality](kahane-gaussian-interpolation-inequality.md): Kahane's Gaussian interpolation identity

## Proof depends on

- [Kahane's Gaussian interpolation inequality](kahane-gaussian-interpolation-inequality.md): sign of $\frac{d}{dt}\mathbb{E}[\prod_i h_i(Z_i(t))]$ under equal variances and $\Sigma^X_{ij} \ge \Sigma^Y_{ij}$

## Sources

- D. Slepian, "The One-Sided Barrier Problem for Gaussian Noise", *Bell System Technical Journal* 41 (1962), 463–501, Theorem 1, [doi:10.1002/j.1538-7305.1962.tb02419.x](https://doi.org/10.1002/j.1538-7305.1962.tb02419.x).
- R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018, Theorem 7.2.1, [doi:10.1017/9781108231596](https://doi.org/10.1017/9781108231596).
