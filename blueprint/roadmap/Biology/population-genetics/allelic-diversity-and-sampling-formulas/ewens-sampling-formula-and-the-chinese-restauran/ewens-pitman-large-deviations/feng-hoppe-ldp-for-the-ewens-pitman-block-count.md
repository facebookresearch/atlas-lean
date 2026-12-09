# Feng–Hoppe LDP for the Ewens–Pitman block count

This page concerns the number of blocks of a random partition of $\{1,\dots,n\}$ drawn from the two-parameter Ewens–Pitman model. It asks at what exponential rate in $n$ the proportion of blocks can deviate from its typical value as the sample size $n$ grows.

**Model.** The Ewens–Pitman (two-parameter Chinese restaurant) model with $\alpha \in [0,1)$ and $\theta > -\alpha$ is the exchangeable random partition of $\{1,\dots,n\}$ built sequentially: given $k$ blocks of sizes $n_1,\dots,n_k$ among the first $m$ elements, element $m+1$ starts a new block with probability $\frac{\theta + k\alpha}{\theta + m}$ and joins block $j$ with probability $\frac{n_j - \alpha}{\theta + m}$. For $\alpha = 0$ it is the Ewens sampling formula of neutral population genetics (blocks are allelic types in a sample of $n$ genes, $\theta$ the scaled mutation rate). Let $K_n$ be the number of blocks; for $\alpha \in (0,1)$, $K_n/n^\alpha$ converges almost surely to a Mittag-Leffler type limit, so $K_n/n \to 0$. Write $\mathbb{P}$ for the law of this partition with parameters $\alpha, \theta$.

**Large deviations.** A rate function is a lower semicontinuous function $I : \mathbb{R} \to [0,\infty]$; it is good when its sublevel sets $\{x : I(x) \le c\}$, $c \ge 0$, are compact. The sequence $(K_n/n)_{n \ge 1}$ satisfies a large deviation principle with rate function $I$ if, for every Borel set $A \subseteq \mathbb{R}$ with interior $A^\circ$ and closure $\bar A$,

$$-\inf_{x \in A^\circ} I(x) \le \liminf_{n\to\infty} \frac1n \log \mathbb{P}\Big(\frac{K_n}{n} \in A\Big) \le \limsup_{n\to\infty} \frac1n \log \mathbb{P}\Big(\frac{K_n}{n} \in A\Big) \le -\inf_{x \in \bar A} I(x).$$

**Theorem.** For $\alpha \in (0,1)$ and $\theta > -\alpha$, $(K_n/n)_{n \ge 1}$ satisfies a large deviation principle with good rate function

$$I_\alpha(x) = \sup_{t \in \mathbb{R}}\{xt - L_\alpha(t)\}, \qquad L_\alpha(t) = \begin{cases} -\log\big(1 - (1 - e^{-t})^{1/\alpha}\big) & t > 0,\\ 0 & t \le 0,\end{cases}$$

independent of $\theta$.

## Depends on

- [Large deviation principle for a sequence of measures](../../../../../Probability/large-deviations/large-deviation-principle/satisfies-ldp.md)
- [Good rate function](../../../../../Probability/large-deviations/large-deviation-principle/is-good-rate-function.md)

## Proof depends on

- [Gärtner–Ellis theorem (differentiable case)](../../../../../Probability/large-deviations/satisfies-ldp-of-tendsto-scaled-cgf.md)

## Expansion

For $\theta = 0$ the moment generating function of $K_n$ has an integral representation in terms of the one-parameter Mittag-Leffler function $E_\alpha$, and a sharp asymptotic expansion of $E_\alpha$ gives $\frac1n\log\mathbb{E}e^{tK_n} \to L_\alpha(t)$; the Gärtner–Ellis theorem then yields the LDP. The case $\theta \neq 0$ reduces to $\theta = 0$ through Pitman's change-of-measure formula linking $\mathbb{P}_{\alpha,\theta}$ to $\mathbb{P}_{\alpha,0}$, which leaves the exponential rate unchanged.

## Sources

- Bernard Bercu and Stefano Favaro, "A new look on large deviations and concentration inequalities for Ewens-Pitman model", *Bollettino dell'Unione Matematica Italiana* (2026), <https://doi.org/10.1007/s40574-026-00537-3>. Numbering as in the preprint arXiv:2503.06783v1, <https://arxiv.org/abs/2503.06783v1>: Theorem 1.1.
