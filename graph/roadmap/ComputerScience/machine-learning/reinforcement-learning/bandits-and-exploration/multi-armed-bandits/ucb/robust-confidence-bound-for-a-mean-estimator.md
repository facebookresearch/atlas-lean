# Robust confidence bound for a mean estimator

Let $\hat\mu$ be a mean estimator, that is,
a family of measurable functions $\hat\mu(n, \delta) : \mathbb{R}^n \to \mathbb{R}$, one for each
$n \ge 1$ and each $\delta \in (0, 1)$. Let $P$ be a measure on $\mathbb{R}$ and $\varepsilon$, $c$,
$v$ real numbers. The estimator satisfies the
robust confidence bound with parameters $(\varepsilon, c, v)$ for $P$ if $P$ is a probability
measure with finite mean $\mu = \int x \, dP(x)$, if $\varepsilon \in (0, 1]$, $c > 0$ and
$v > 0$, and if, for every $n \ge 1$ and every $\delta \in (0, 1)$, when $X_1, \dots, X_n$ are
independent random variables with law $P$ and $\hat\mu = \hat\mu(n, \delta)(X_1, \dots, X_n)$,
$\hat\mu \le \mu + r$ with probability at least $1 - \delta$ and $\mu \le \hat\mu + r$ with
probability at least $1 - \delta$, where

$$r = v^{1/(1+\varepsilon)} \Big(\frac{c \log(1/\delta)}{n}\Big)^{\varepsilon/(1+\varepsilon)}.$$

Here $\log$ is the natural logarithm, $y^a$ is the real power of $y > 0$, and the probability of
an event about $(X_1, \dots, X_n)$ is its measure under the product law $P^{\otimes n}$ on
$\mathbb{R}^n$. The ranges of $\varepsilon$, $c$ and $v$, and the requirement that $P$ be a
probability measure with finite mean, are part of the condition, which fails otherwise.

## Sources

- [S. Bubeck, N. Cesa-Bianchi and G. Lugosi, *Bandits With Heavy Tail* (§II, Assumption 1, p. 7712)](<https://doi.org/10.1109/TIT.2013.2277869>) (not read; unverified)
