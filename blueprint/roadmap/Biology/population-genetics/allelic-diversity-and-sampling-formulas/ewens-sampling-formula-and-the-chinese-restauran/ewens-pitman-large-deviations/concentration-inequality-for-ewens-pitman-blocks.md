# Concentration inequality for Ewens–Pitman blocks

This page concerns the number of blocks of a random partition of $\{1,\dots,n\}$ drawn from the two-parameter Ewens–Pitman model. It bounds the probability that the proportion of blocks is at least a given level, for every sample size $n$ rather than only asymptotically.

**Model.** The Ewens–Pitman (two-parameter Chinese restaurant) model with $\alpha \in [0,1)$ and $\theta > -\alpha$ is the exchangeable random partition of $\{1,\dots,n\}$ built sequentially: given $k$ blocks of sizes $n_1,\dots,n_k$ among the first $m$ elements, element $m+1$ starts a new block with probability $\frac{\theta + k\alpha}{\theta + m}$ and joins block $j$ with probability $\frac{n_j - \alpha}{\theta + m}$. Let $K_n$ be the number of blocks, and write $\mathbb{P}$ for the law of this partition with parameters $\alpha, \theta$.

**Rate function.** For $\alpha \in (0,1)$ let

$$I_\alpha(x) = \sup_{t \in \mathbb{R}}\{xt - L_\alpha(t)\}, \qquad L_\alpha(t) = \begin{cases} -\log\big(1 - (1 - e^{-t})^{1/\alpha}\big) & t > 0,\\ 0 & t \le 0,\end{cases}$$

the rate function of the [Feng–Hoppe LDP for the Ewens–Pitman block count](feng-hoppe-ldp-for-the-ewens-pitman-block-count.md).

**Theorem.** For $\alpha \in (0,1)$, $\theta \ge 0$, every $x \in (0,1)$ and every $n \ge 1$,

$$\mathbb{P}\Big(\frac{K_n}{n} \ge x\Big) \le \frac{P_n(\alpha,\theta)\,c_n(\alpha,\theta)}{\alpha}\,e^{-nI_\alpha(x)},$$

where $P_n(\alpha,\theta) = (\lfloor\theta/\alpha\rfloor + n)^{\theta/\alpha}$ if $\theta > 0$ and $P_n = 1$ if $\theta = 0$, with $\lfloor\theta/\alpha\rfloor$ the integer part of $\theta/\alpha$, and

$$c_n(\alpha,\theta) = \frac{\Gamma(n)\,\Gamma(\theta + 1)}{\Gamma(\theta/\alpha + 1)\,\Gamma(n + \theta)},$$

with $\Gamma$ the Euler gamma function; for $\theta = 0$ the prefactor $P_n c_n/\alpha$ reduces to $1/\alpha$. The prefactor grows at most polynomially in $n$, so the bound has the exact LDP exponent.

## Depends on

- [Feng–Hoppe LDP for the Ewens–Pitman block count](feng-hoppe-ldp-for-the-ewens-pitman-block-count.md)

## Proof depends on

None.

## Expansion

For $\theta = 0$, Chernoff's bound with the exact (non-asymptotic) moment generating function of $K_n$, which has an integral representation in terms of the one-parameter Mittag-Leffler function $E_\alpha$, gives the concentration inequality. The case $\theta > 0$ reduces to $\theta = 0$ through Pitman's change-of-measure formula linking $\mathbb{P}_{\alpha,\theta}$ to $\mathbb{P}_{\alpha,0}$; it contributes only the prefactor $P_n c_n$ and leaves the exponential rate unchanged.

The source states the bound for all $\theta > -\alpha$. For $-\alpha < \theta < 0$, though, its argument relies on a comparison that holds only when $K_n \ge 3$, and the bound with $P_n = 1$ fails in that range: for $\alpha = 1/2$, $\theta = -1/4$, $n = 1$ and $x = 3/4$ the left side is $1$ (since $K_1 = 1$), while the right side is about $0.887$. The theorem above is therefore restricted to $\theta \ge 0$.

## Sources

- Bernard Bercu and Stefano Favaro, "A new look on large deviations and concentration inequalities for Ewens-Pitman model", *Bollettino dell'Unione Matematica Italiana* (2026), <https://doi.org/10.1007/s40574-026-00537-3>. Numbering as in the preprint arXiv:2503.06783v1, <https://arxiv.org/abs/2503.06783v1>: Theorem 1.2.
