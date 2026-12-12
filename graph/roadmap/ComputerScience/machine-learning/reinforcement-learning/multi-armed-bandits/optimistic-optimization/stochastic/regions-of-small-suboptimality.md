# Regions of small suboptimality

Let $(P_{h,i})$ be a [tree of coverings](trees-of-coverings/tree-of-coverings.md) of a nonempty measurable space
$\mathcal X$ and $\ell$ a [dissimilarity](dissimilarity.md) on $\mathcal X$ such that the regions
[shrink geometrically](geometrically-shrinking-regions.md) with constants $\nu_1$, $\rho$ and $\nu_2$, and let $f$ be
the [mean-payoff function](mean-payoff-function.md) of a family $(\nu_x)_{x \in \mathcal X}$ of
[probability measures](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md) on
$[0, 1]$, [weakly Lipschitz](weakly-lipschitz-function.md) with respect to $\ell$, with
[best mean payoff](best-mean-payoff.md) $f^* = \sup_{\mathcal X} f$. For a node $(h, i)$, let
$f^*_{h,i} = \sup_{P_{h,i}} f$ and let $\Delta_{h,i} = f^* - f^*_{h,i}$ be the suboptimality of the node. If
$\Delta_{h,i} \le c \nu_1 \rho^h$ for a real number $c$, then every arm of $P_{h,i}$ is
$\max\{2c, c + 1\} \nu_1 \rho^h$-optimal:

$$
f(y) \ge f^* - \max\{2c, c + 1\} \nu_1 \rho^h \quad \text{for every } y \in P_{h,i}.
$$

## Remarks

*The source.* Bubeck, Munos, Stoltz and Szepesvári state: "Lemma 3 Under Assumptions A1 and A2, if the suboptimality
factor $\Delta_{h,i}$ of a region $P_{h,i}$ is bounded by $c \nu_1 \rho^h$ for some $c \ge 0$, then all arms in
$P_{h,i}$ are $\max\{2c, c + 1\} \nu_1 \rho^h$-optimal, that is,
$P_{h,i} \subset \mathcal X_{\max\{2c, c+1\} \nu_1 \rho^h}$" (Section 4.1, p. 1668). Their Assumption A1
(pp. 1665–1666) is the condition of geometrically shrinking regions, and their Assumption A2 (p. 1666) the weak
Lipschitz condition. They apply the lemma with $c = 0$ in the proof of their Lemma 15: "Lemma 3 with $c = 0$ ensures
that $f^* - f(x) \le \nu_1 \rho^h$ for all arms $x \in P_{h,i}$" (p. 1679); and with $c = 2$ in the proof of their
Theorem 6: "when $(h, i) \in I_h$, one has $\Delta_{h,i} \le 2 \nu_1 \rho^h$, so that by Lemma 3 the inclusion
$P_{h,i} \subset \mathcal X_{4 \nu_1 \rho^h}$ holds" (p. 1682).

*An extension.* The source states the lemma for $c \ge 0$, and its uses with $c = 0$ and $c = 2$ are within that
statement. The statement above takes every real number $c$, an extension to $c < 0$.

*The setting.* The source takes "a measurable space of arms" and, at each arm $x$, a probability distribution $M_x$ on
the reals, and assumes "that all $M_x$ have bounded supports, included in some fixed bounded interval, say, the unit
interval $[0, 1]$", and that "the mean-payoff function $f$ thus defined is assumed to be measurable" (p. 1659). The
statement above takes any family of probability measures on $[0, 1]$, and asks no measurability of $x \mapsto \nu_x$ or
of $f$. For the [noisy evaluations](noisy-evaluations.md) of the interaction pages, a Markov kernel from a nonempty
measurable space to $[0, 1]$, the family is $x \mapsto \nu_x$. As on the page of geometrically shrinking regions, the
powers $\rho^h$ are real powers.

## Proof

The region is nonempty, as geometrically shrinking regions are, and $f \le 1$, so $f^*_{h,i}$ is a real number. Let
$r = \nu_1 \rho^h$. By condition 1 of geometrically shrinking regions, $\ell(x, y) \le r$ for all $x, y \in P_{h,i}$,
and $r \ge \ell(y, y) = 0$. Let $\eta > 0$ and choose $x \in P_{h,i}$ with $f(x) \ge f^*_{h,i} - \eta$, so that
$f^* - f(x) \le \Delta_{h,i} + \eta \le c r + \eta$. For $y \in P_{h,i}$, the weak Lipschitz condition gives
$f^* - f(y) \le f^* - f(x) + \max\{f^* - f(x), \ell(x, y)\} \le c r + \max\{c r, r\} + 2 \eta$. Letting
$\eta \to 0$ gives $f^* - f(y) \le c r + \max\{c r, r\}$, which is $\max\{2c, c + 1\} r$ as $r \ge 0$.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12
  (2011), 1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>: Section 2 (p. 1659); Section 4.1, Lemma 3 and its
  proof (p. 1668); the proofs of Lemma 15 (p. 1679) and Theorem 6 (p. 1682).
