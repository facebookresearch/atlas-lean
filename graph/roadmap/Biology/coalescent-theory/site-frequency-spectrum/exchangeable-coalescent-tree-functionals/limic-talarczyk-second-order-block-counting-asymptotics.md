# Limic and Talarczyk's second-order asymptotics for the block counting process of regularly varying Lambda-coalescents

If $\Lambda$ has a density behaving like $Ay^{-\beta}$ near $0$, the relative fluctuations of the number of blocks around the speed $v_t$ are of order $t^{1/(1+\beta)}$ and converge to an explicit $(1+\beta)$-stable process.

Let $\Lambda$ be a probability measure on $[0,1]$ with $\Lambda(\{0\}) = \Lambda(\{1\}) = 0$ and $\Lambda(dy) = g(y)dy$ on some $[0,y_0]$, where $g(y)y^{\beta} \to A$ as $y \downarrow 0$ with $0 \lt \beta \lt 1$ and $0 \lt A \lt \infty$. Let $\Psi(q) = \int_0^1((1-y)^q - 1 + qy)\,y^{-2}\Lambda(dy)$, define $v_t$ by $t = \int_{v_t}^\infty dq/\Psi(q)$, let $N_t$ be the block count of the standard $\Lambda$-coalescent, and set $X_\varepsilon(t) = \varepsilon^{-1/(1+\beta)}(N_{\varepsilon t}/v_{\varepsilon t} - 1)$ for $t \gt 0$, $X_\varepsilon(0) = 0$. Let $M$ be the independently scattered $(1+\beta)$-stable random measure on $\mathbb R$ with $\mathbb E[e^{izM(B)}] = \exp\bigl(-|B||z|^{1+\beta}(1 - i\operatorname{sign}(z)\tan(\pi(1+\beta)/2))\bigr)$.

**Theorem (Limic and Talarczyk, 2015).** As $\varepsilon \to 0$, $X_\varepsilon$ converges in law in the Skorokhod space $D([0,\infty))$ with the $J_1$ topology to

$$
Z(t) = -\frac{K}{t}\int_0^t u\,M(du) \ \ (t \gt 0), \quad Z(0) = 0, \qquad K = \Bigl(-A\int_0^\infty (e^{-y} - 1 + y)\,y^{-2-\beta}\,dy\,\cos\frac{\pi(1+\beta)}{2}\Bigr)^{1/(1+\beta)}.
$$

Since $\cos(\pi(1+\beta)/2) \lt 0$, the constant $K$ is positive, and $Z$ solves $Z(t) = -\int_0^t s^{-1}Z(s)\,ds - KL(t)$ for a totally skewed $(1+\beta)$-stable Lévy process $L$. Under the hypothesis $v_t \sim ((1+\beta)/(A\Gamma(1-\beta)))^{1/\beta}t^{-1/\beta}$; the Beta coalescents that come down from infinity satisfy it.

## Depends on

- [The speed of coming down from infinity](../../multiple-merger-coalescents/speed-of-coming-down-from-infinity/speed.md)
- [Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings](../../../../Probability/convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)

## Proof depends on

- [Poisson construction of the Λ-coalescent](../../coalescents/poisson-construction-of-lambda-coalescents.md)
- [$\alpha$-stable Lévy processes and self-similarity](../../../../Probability/infinite-divisibility-regular-variation/levy-processes-and-functional-limits/alpha-stable-levy-processes-and-scaling.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The functions $\Psi$ and $v_t$, their asymptotics under the density hypothesis, and the law of large numbers $N_t/v_t \to 1$.
2. Poisson construction of the coalescent and a semimartingale decomposition of $\log N_t - \log v_t$ whose jump part is in the domain of attraction of a $(1+\beta)$-stable law.
3. Tightness in $D([0,\infty))$, identification of the limit through the stable random measure and the constant $K$, and the Ornstein-Uhlenbeck-type equation.

## Sources

- [Limic and Talarczyk, *Second-order asymptotics for the block counting process in a class of regularly varying Lambda-coalescents*, The Annals of Probability (2015)](https://doi.org/10.1214/13-AOP902)
