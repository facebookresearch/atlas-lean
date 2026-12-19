# The importance-weighted evidence bound is monotone and consistent

The importance-weighted evidence bound with k samples never exceeds the log evidence and is nondecreasing in k, and it converges to the log evidence when the importance weights are bounded above and have integrable logarithm.

**Theorem (monotonicity and consistency of the importance-weighted bound).** Let $p(x, h)$ be a latent-variable model with evidence $p(x) = \int p(x, h) \, dh \in (0, \infty)$ and let $q(h \mid x)$ be a proposal density with $q(h \mid x) > 0$ wherever $p(x, h) > 0$. Write $w(h) = p(x, h) / q(h \mid x)$ for the importance weight, so $\mathbb{E}_q w = p(x)$, and for $k \ge 1$ define, as an element of $[-\infty, \infty)$,

$$
\mathcal{L}_k = \mathbb{E}_{h_1, \dots, h_k \overset{\text{i.i.d.}}{\sim} q(\cdot \mid x)} \Bigl[ \log \frac1k \sum_{i=1}^{k} w(h_i) \Bigr],
$$

so that $\mathcal{L}_1$ is the evidence lower bound. Then for all $k \ge 1$, in the extended reals,

$$
\log p(x) \ge \mathcal{L}_{k+1} \ge \mathcal{L}_k .
$$

If moreover $w$ is bounded above, $w \le b$ $q$-almost surely, and $\mathbb{E}_q |\log w| < \infty$ (equivalently $\mathcal{L}_1 > -\infty$), then $\mathcal{L}_k \to \log p(x)$ as $k \to \infty$.

The integrability condition cannot be dropped: if $q$ is uniform on $[0, 1]$ and $p(x, h) = 2 \cdot \mathbf{1}\{ h \le \frac12 \}$, then $p(x) = 1$ and $w \le 2$, but all $k$ weights vanish with probability $2^{-k} > 0$, so $\mathcal{L}_k = -\infty$ for every $k$.

## Expansion

The bound $\log p(x) \ge \mathcal{L}_k$ is Jensen's inequality, since the average of the importance weights has mean $p(x)$. Monotonicity writes the $(k+1)$-sample average as the average over all $k$-element subsets of $k$-sample averages and applies Jensen's inequality to the concave logarithm; both sides may equal $-\infty$. For consistency, the strong law of large numbers gives $\log \frac1k \sum_i w(h_i) \to \log p(x)$ almost surely; the positive parts are bounded by $\log b$, and by concavity the negative parts are bounded by $\frac1k \sum_i (\log w(h_i))^-$, an average of i.i.d. integrable variables and hence uniformly integrable, so Vitali's theorem gives convergence of the expectations. Pages needed: the importance-sampling identity, Jensen's inequality, the subset-average identity, the strong law of large numbers, and Vitali's convergence theorem.

## Depends on

- [The ELBO is a lower bound](../../bayesian-inference-and-sampling/mean-field-variational-inference/elbo-le-log-evidence.md)

## Proof depends on

- [The ELBO is a lower bound](../../bayesian-inference-and-sampling/mean-field-variational-inference/elbo-le-log-evidence.md)

## Sources

- Y. Burda, R. Grosse and R. Salakhutdinov, *Importance weighted autoencoders*, International Conference on Learning Representations (ICLR 2016), 2016; numbering of arXiv:1509.00519v4, Theorem 1. <https://arxiv.org/abs/1509.00519v4>
