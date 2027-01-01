# Lower bounds for nonconvex stochastic optimization

Any algorithm using unbiased bounded-variance stochastic gradients needs of order Delta L sigma^2 epsilon^{-4} queries to make the expected gradient norm at most epsilon on a smooth nonconvex function, and of order epsilon^{-3} under mean-squared smoothness.

**Theorem (lower bounds for nonconvex stochastic optimization).** Let $\mathcal{F}(\Delta, L)$ be the class of $F : \mathbb{R}^d \to \mathbb{R}$ with $L$-Lipschitz gradient and $F(0) - \inf F \le \Delta$, for any dimension $d$. A bounded-variance oracle returns $g(x, z)$ with $z$ drawn independently at each round, $\mathbb{E}_z g(x, z) = \nabla F(x)$ and $\mathbb{E}_z\|g(x, z) - \nabla F(x)\|^2 \le \sigma^2$; a mean-squared smooth oracle satisfies in addition $\mathbb{E}_z \|g(x, z) - g(y, z)\|^2 \le \bar L^2 \|x - y\|^2$. In each round a randomized algorithm submits $K$ query points that are all answered with the same sample $z$, and after $T$ rounds it outputs $x^{(T)}$. Let $m(K, \Delta, L, \sigma^2)$ be the distributional complexity: the least $T$ such that some algorithm achieves

$$
\mathbb{E}\, \|\nabla F(x^{(T)})\| \le \varepsilon
$$

for every distribution over $F \in \mathcal{F}(\Delta, L)$ and every oracle in the class, the expectation being over $F$, the oracle and the algorithm; define $\bar m(K, \Delta, \bar L, \sigma^2)$ likewise for mean-squared smooth oracles. There are numerical constants $c, c' > 0$ such that:

1. for all $L, \Delta, \sigma^2 > 0$ and $0 < \varepsilon \le c' \sqrt{L \Delta}$,

$$
m(K, \Delta, L, \sigma^2) \ge c \, \frac{\Delta L \sigma^2}{\varepsilon^4} ;
$$

2. for all $\bar L, \Delta, \sigma^2 > 0$ and $0 < \varepsilon \le c' \sqrt{\bar L \Delta}$,

$$
\bar m(K, \Delta, \bar L, \sigma^2) \ge c \Bigl( \frac{\Delta \bar L \sigma}{\varepsilon^3} + \frac{\sigma^2}{\varepsilon^2} \Bigr) .
$$

A lower bound $m > T$ on the distributional complexity implies a minimax lower bound: for every algorithm there are an oracle in the class and a function $F \in \mathcal{F}(\Delta, L)$, both of which may depend on the algorithm, with $\mathbb{E}\|\nabla F(x^{(T)})\| > \varepsilon$. Since an exact gradient oracle belongs to both oracle classes, the deterministic first-order lower bounds of order $\Delta L \varepsilon^{-2}$ and $\Delta \bar L \varepsilon^{-2}$ apply as well, so the displays above are the stochastic parts of the bounds. Adding them, the lower bounds are matched up to constants by SGD, whose complexity is $O(\Delta L \sigma^2 \varepsilon^{-4} + \Delta L \varepsilon^{-2})$, and by variance-reduced methods under mean-squared smoothness. The bounds above count rounds. SGD takes one gradient per round ($K = 1$) and variance-reduced methods query two points with the same sample ($K = 2$), so rounds and gradients agree up to the factor $K$.

## Expansion

The hard function is a scaled zero-chain function: progress to the next coordinate is possible only through the gradient of the current last coordinate, and the stochastic oracle reveals that coordinate only with small probability $p$ while keeping the variance at most $\sigma^2$, so the expected number of rounds to make $T$ steps of progress is $T/p$; queries sharing a sample in a round do not help, because they all see the same coin. Choosing the scaling so that $\varepsilon$-stationarity requires progress across order $\Delta L \varepsilon^{-2}$ coordinates gives the bound; the restriction $\varepsilon \le c'\sqrt{L\Delta}$ ensures the scaled chain fits in the class. Pages needed: the zero-chain function and its large-gradient property, the probability-$p$ zero-respecting oracle, the progress argument for randomized algorithms in high dimension, and the parameter tuning.

## Depends on

- [Nonconvex SGD stationarity rate for smooth objectives](nonconvex-sgd-stationarity-rate.md)

## Proof depends on

- [Nonconvex SGD stationarity rate for smooth objectives](nonconvex-sgd-stationarity-rate.md)

## Sources

- Y. Arjevani, Y. Carmon, J. C. Duchi, D. J. Foster, N. Srebro and B. Woodworth, *Lower bounds for non-convex stochastic optimization*, Mathematical Programming 199, 165-214, 2023, Theorem 3, with the complexity measures (7) and (8), with numbering as in arXiv:1912.02365v2. <https://doi.org/10.1007/s10107-022-01822-7>
