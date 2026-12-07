# Sudakov–Fernique Gaussian comparison inequality

The Sudakov–Fernique inequality drops Slepian's equal-variance hypothesis: if two centered Gaussian vectors satisfy $\mathbb{E}[(X_i - X_j)^2] \le \mathbb{E}[(Y_i - Y_j)^2]$ for all pairs $(i, j)$, then $\mathbb{E}[\max_i X_i] \le \mathbb{E}[\max_i Y_i]$.

Let $n \ge 1$, and let $X = (X_1, \dots, X_n)$ and $Y = (Y_1, \dots, Y_n)$ be centered Gaussian vectors in $\mathbb{R}^n$ (without requiring $\mathbb{E}[X_i^2] = \mathbb{E}[Y_i^2]$).

**Theorem (Sudakov, 1971; Fernique, 1975; Vershynin, Theorem 7.2.11).** Assume that the canonical intrinsic metrics satisfy

$$
\mathbb{E}\bigl[(X_i - X_j)^2\bigr] \le \mathbb{E}\bigl[(Y_i - Y_j)^2\bigr] \qquad \text{for all } 1 \le i, j \le n.
$$

Then

$$
\mathbb{E}\Bigl[\max_{1 \le i \le n} X_i\Bigr] \le \mathbb{E}\Bigl[\max_{1 \le i \le n} Y_i\Bigr].
$$

More generally, for any separable centered Gaussian processes $(X_t)_{t \in T}$ and $(Y_t)_{t \in T}$ on an arbitrary nonempty index set $T$ satisfying $\mathbb{E}[(X_s - X_t)^2] \le \mathbb{E}[(Y_s - Y_t)^2]$ for all $s, t \in T$, $\mathbb{E}[\sup_{t \in T} X_t] \le \mathbb{E}[\sup_{t \in T} Y_t]$.

*Proof idea.* For $\beta > 0$, apply Kahane's Gaussian interpolation identity to the smooth log-sum-exp approximation $f_\beta(x) := \beta^{-1} \log \sum_{i = 1}^n e^{\beta x_i}$, which satisfies $\max_i x_i \le f_\beta(x) \le \max_i x_i + \beta^{-1}\log n$. With Gibbs weights $p_i(x) = e^{\beta x_i} / \sum_k e^{\beta x_k}$, the second derivatives are $\partial_i \partial_j f_\beta(x) = \beta (\delta_{ij} p_i - p_i p_j)$, which satisfy $\sum_{j=1}^n \partial_i \partial_j f_\beta(x) = 0$. Therefore, substituting $\Sigma_{ij} = \frac{1}{2}(\Sigma_{ii} + \Sigma_{jj} - d_{ij}^2)$ cancels all diagonal terms $\Sigma_{ii}$ identically:

$$
\frac{d}{dt}\, \mathbb{E}\bigl[f_\beta(Z(t))\bigr] = \frac{\beta}{4} \sum_{i, j = 1}^{n} \Bigl(\mathbb{E}\bigl[(X_i - X_j)^2\bigr] - \mathbb{E}\bigl[(Y_i - Y_j)^2\bigr]\Bigr)\, \mathbb{E}\bigl[p_i(Z(t))\, p_j(Z(t))\bigr] \le 0.
$$

Thus $\mathbb{E}[f_\beta(X)] \le \mathbb{E}[f_\beta(Y)]$, and letting $\beta \to \infty$ completes the proof.

## Depends on

- [Kahane's Gaussian interpolation inequality](kahane-gaussian-interpolation-inequality.md): Kahane's Gaussian interpolation identity

## Proof depends on

- [Kahane's Gaussian interpolation inequality](kahane-gaussian-interpolation-inequality.md): evaluation of $\frac{d}{dt}\mathbb{E}[f_\beta(Z(t))]$ on the softmax $f_\beta$ and cancellation of diagonal variances

## Background

- [Slepian's Gaussian comparison lemma](slepian-gaussian-comparison-lemma.md): tail-comparison strengthening under equal coordinate variances
- [Sudakov minoration](../../../Probability/high-dimensional-probability/generic-chaining-and-gaussian-processes/sudakov-minoration.md): Sudakov minoration as the lower-bound companion via independent Gaussians
- [Majorizing measure theorem](../../../Probability/high-dimensional-probability/generic-chaining-and-gaussian-processes/majorizing-measure.md): majorizing measure theorem characterizing $\mathbb{E}[\sup_t X_t]$ via the canonical metric

## Sources

- V. N. Sudakov, "Gaussian random processes and measures of solid angles in Hilbert space", *Doklady Akademii Nauk SSSR* 197 (1971), 43–45.
- X. Fernique, "Régularité des trajectoires des fonctions aléatoires gaussiennes", *École d'Été de Probabilités de Saint-Flour IV-1974*, Lecture Notes in Mathematics 480, Springer, 1975, pp. 1–96, Theorem 2.1.2, [doi:10.1007/BFb0080190](https://doi.org/10.1007/BFb0080190).
- R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018, Theorem 7.2.11, [doi:10.1017/9781108231596](https://doi.org/10.1017/9781108231596).
