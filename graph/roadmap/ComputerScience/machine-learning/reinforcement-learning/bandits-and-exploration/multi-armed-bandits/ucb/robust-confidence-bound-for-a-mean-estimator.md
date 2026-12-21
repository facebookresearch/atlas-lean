# Robust confidence bound for a mean estimator

Let $\varepsilon \in (0, 1]$ and let $c > 0$ and $v > 0$ be constants. A mean estimator is a family of measurable
functions $\hat\mu(n, \delta) : \mathbb{R}^n \to \mathbb{R}$, for the sample sizes $n \ge 1$ and the confidence
levels $\delta \in (0, 1)$, which estimates the mean of a law from $n$ samples of it. Let $P$ be a probability
distribution on $\mathbb{R}$ with finite mean $\mu = \int x \, dP(x)$. The estimator *satisfies the robust confidence bound* with
parameters $(\varepsilon, c, v)$ for $P$ if, for every $n \ge 1$ and every $\delta \in (0, 1)$, when
$X_1, \dots, X_n$ are independent random variables with law $P$ and $\hat\mu = \hat\mu(n, \delta)(X_1, \dots, X_n)$,

$$
\hat\mu \le \mu + v^{1/(1+\varepsilon)}\Big(\frac{c\log(1/\delta)}{n}\Big)^{\varepsilon/(1+\varepsilon)}
\quad \text{with probability at least } 1 - \delta,
$$

and also

$$
\mu \le \hat\mu + v^{1/(1+\varepsilon)}\Big(\frac{c\log(1/\delta)}{n}\Big)^{\varepsilon/(1+\varepsilon)}
\quad \text{with probability at least } 1 - \delta.
$$

Here $\log$ is the
[real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
and $y^{a}$, for $y \ge 0$, the
[real power](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md).

## Depends on

- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real power of a real number](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Probability measure](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Sources

- S. Bubeck, N. Cesa-Bianchi and G. Lugosi, "Bandits With Heavy Tail", IEEE Transactions on Information Theory 59(11) (2013), 7711–7717, Section II, Assumption 1, p. 7712. The version read is the published text. <https://doi.org/10.1109/TIT.2013.2277869>
