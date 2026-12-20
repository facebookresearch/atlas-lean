# Weakly Lipschitz function

Let $\ell$ be a [dissimilarity](dissimilarity.md) on a nonempty set $\mathcal X$ and $f$ the
[mean-payoff function](mean-payoff-function.md) of a family $(\nu_x)_{x \in \mathcal X}$ of measures on $[0, 1]$, such
as the laws of the rewards at the points of $\mathcal X$, with [best mean payoff](best-mean-payoff.md)
$f^* = \sup_{\mathcal X} f$, the supremum in $\mathbb R$, taken to be $0$ when $f$ is not bounded above (for
[probability measures](../../../../../../../Probability/foundations/probability-measures/is-probability-measure.md) $f$
takes values in $[0, 1]$). The function $f$ is *weakly Lipschitz* with respect to $\ell$ if, for all
$x, y \in \mathcal X$,

$$
f^* - f(y) \le f^* - f(x) + \max\{f^* - f(x), \ \ell(x, y)\}.
$$

## Remarks

*The source.* Bubeck, Munos, Stoltz and Szepesvári (p. 1659) work over a measurable space $\mathcal X$ of arms with, at
each arm $x$, a probability law $M_x$ on the reals that has a first moment, the mean payoff being
$f(x) = \int y \, dM_x(y)$; every $M_x$ is taken to be supported in one fixed bounded interval, for instance $[0, 1]$,
and the resulting $f$ to be measurable. Their Assumption A2 (Eq. (4), p. 1666) requires
$f^* - f(y) \le f^* - f(x) + \max\{f^* - f(x), \ell(x, y)\}$ for all $x, y \in \mathcal X$, and on p. 1667 they call
$f$ weakly Lipschitz relative to $\ell$ when A2 holds. This page takes any family
of measures on $[0, 1]$ indexed by a set. For probability measures, as in the source, $f$ takes values in $[0, 1]$, so
the convention for the supremum is never used.

*Two forms.* Equivalently, $f(x) - f(y) \le \max\{f^* - f(x), \ell(x, y)\}$ for all $x$ and $y$, the source's
Eq. (5) (p. 1667). If $\lvert f(x) - f(y) \rvert \le \ell(x, y)$ for all $x, y$, then $f$ is weakly Lipschitz; the
source explains its name this way (p. 1667): a function that is 1-Lipschitz for $\ell$, meaning $\lvert f(x) - f(y)
\rvert \le \ell(x, y)$ for all $x, y \in \mathcal X$, is in particular weakly Lipschitz for $\ell$.

*Near a maximum.* The source points out (p. 1667) that weak Lipschitzness forces a one-sided local 1-Lipschitz bound
at each global maximum: at an arm $x^*$ with $f(x^*) = f^*$, criterion (4) becomes $f(x^*) - f(y) \le \ell(x^*, y)$.
Its Figure 3 caption (p. 1668) describes the picture near an $\varepsilon$-optimal point $x$: there $f(y)$ must exceed
$f^* - 2\varepsilon$ when $\ell(x, y) \le \varepsilon$, and exceed $f(x) - \ell(x, y)$ otherwise.

*Noisy evaluations.* For the [noisy evaluations](noisy-evaluations.md) of the interaction pages, a Markov kernel from a
nonempty measurable space to $[0, 1]$, the family is $x \mapsto \nu_x$, made of probability measures.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12
  (2011), 1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>: Section 2 (p. 1659); Section 4.1, Assumption A2 and
  Eq. (4) (p. 1666), Eq. (5) and the discussion of weak Lipschitzness (p. 1667), and Figure 3 (p. 1668).
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.4.2, Assumption 5.
