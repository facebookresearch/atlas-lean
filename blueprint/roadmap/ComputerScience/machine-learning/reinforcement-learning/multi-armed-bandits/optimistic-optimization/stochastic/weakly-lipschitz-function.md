# Weakly Lipschitz function

Let $\ell$ be a [dissimilarity](dissimilarity.md) on a nonempty set $\mathcal X$ and $f$ the
[mean-payoff function](mean-payoff-function.md) of a family $(\nu_x)_{x \in \mathcal X}$ of measures on $[0, 1]$, such
as the laws of the rewards at the points of $\mathcal X$, with [best mean payoff](best-mean-payoff.md)
$f^* = \sup_{\mathcal X} f$, the supremum in $\mathbb R$, taken to be $0$ when $f$ is not bounded above (for
[probability measures](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md) $f$
takes values in $[0, 1]$). The function $f$ is *weakly Lipschitz* with respect to $\ell$ if, for all
$x, y \in \mathcal X$,

$$
f^* - f(y) \le f^* - f(x) + \max\{f^* - f(x), \ \ell(x, y)\}.
$$

## Remarks

*The source.* Bubeck, Munos, Stoltz and Szepesvári take "a measurable space of arms" $\mathcal X$ and, at each arm $x$,
a probability distribution $M_x$ on the reals that "admits a first-order moment", with mean payoff
$f(x) = \int y \, dM_x(y)$; they "assume that all $M_x$ have bounded
supports, included in some fixed bounded interval, say, the unit interval $[0, 1]$", and "the mean-payoff function $f$
thus defined is assumed to be measurable" (p. 1659). Their Assumption A2
reads: "The mean-payoff function $f$ satisfies that for all $x, y \in \mathcal X$,
$f^* - f(y) \le f^* - f(x) + \max\{f^* - f(x), \ell(x, y)\}$" (Eq. (4), p. 1666), and "when Assumption A2 is
satisfied, we say that $f$ is weakly Lipschitz with respect to (w.r.t.) $\ell$" (p. 1667). This page takes any family
of measures on $[0, 1]$ indexed by a set. For probability measures, as in the source, $f$ takes values in $[0, 1]$, so
the convention for the supremum is never used.

*Two forms.* Equivalently, $f(x) - f(y) \le \max\{f^* - f(x), \ell(x, y)\}$ for all $x$ and $y$, the source's
Eq. (5) (p. 1667). If $\lvert f(x) - f(y) \rvert \le \ell(x, y)$ for all $x, y$, then $f$ is weakly Lipschitz: "The
choice of this terminology follows from the fact that if $f$ is 1-Lipschitz w.r.t. $\ell$, that is, for all
$x, y \in \mathcal X$, one has $\lvert f(x) - f(y) \rvert \le \ell(x, y)$, then it is also weakly Lipschitz w.r.t.
$\ell$" (p. 1667).

*Near a maximum.* The source notes that weak Lipschitzness "implies local (one-sided) 1-Lipschitzness at any global
maximum, since at any arm $x^*$ such that $f(x^*) = f^*$, the criterion (4) rewrites to
$f(x^*) - f(y) \le \ell(x^*, y)$" (p. 1667). The caption of its Figure 3 adds: "Around any $\varepsilon$-optimal point
$x$ the values $f(y)$ should be larger than $f^* - 2\varepsilon$ for $\ell(x, y) \le \varepsilon$ and larger than
$f(x) - \ell(x, y)$ elsewhere" (p. 1668).

*Noisy evaluations.* For the [noisy evaluations](noisy-evaluations.md) of the interaction pages, a Markov kernel from a
nonempty measurable space to $[0, 1]$, the family is $x \mapsto \nu_x$, made of probability measures.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12
  (2011), 1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>: Section 2 (p. 1659); Section 4.1, Assumption A2 and
  Eq. (4) (p. 1666), Eq. (5) and the discussion of weak Lipschitzness (p. 1667), and Figure 3 (p. 1668).
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.4.2, Assumption 5.
