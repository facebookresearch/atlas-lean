# Interaction of a strategy with noisy evaluations

Let $\nu$ be a Markov kernel from a measurable space $\mathcal X$ to $[0, 1]$, giving
[noisy evaluations](../noisy-evaluations.md), let $(\pi_t)_{t \ge 1}$ be a [strategy](strategy.md), and let $n$ be a
number of rounds. Their *interaction* over $n$ rounds is the
[probability measure](../../../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
$\mathbb P = \mathbb P_n$ on the [histories](history.md) of length $n$, with coordinates $X_1, Y_1, \dots, X_n, Y_n$,
obtained by composing the kernels $\pi_1, \nu, \pi_2, \nu, \dots, \pi_n, \nu$ in this order: $\mathbb P_0$ is the
probability measure on the one-point set of the empty history and, for $1 \le t \le n$, $\mathbb P_t$ is the
probability measure on the histories of length $t$ with

$$
\mathbb P_t(A \times B \times E) = \int_A \int_B \nu_x(E) \, \pi_t(h, dx) \, \mathbb P_{t-1}(dh)
$$

for all measurable sets $A$ of histories of length $t - 1$ and $B \subseteq \mathcal X$ and all Borel sets
$E \subseteq [0, 1]$. The history before round $t$ is $H_{t-1} = (X_1, Y_1, \dots, X_{t-1}, Y_{t-1})$. In the formal
statement, $\mathbb P_t$ is the image of $(\mathbb P_{t-1} \otimes \pi_t) \otimes \nu$ (the reward kernel maps $(h, x)$
to $\nu_x$) under appending the new point and reward to the history, and rounds are counted from $0$: the coordinate
$t$ of a history holds $(X_{t+1}, Y_{t+1})$, and the kernel of the strategy indexed by $t$ is $\pi_{t+1}$.

## Remarks

The integrals in the display are
[lower Lebesgue integrals](../../../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
of nonnegative functions. The display is a consequence of the definition of $\mathbb P_t$ as an image measure: the
image of the product set $A \times B \times E$ under appending is the set of histories of length $t$ whose first
$t - 1$ rounds lie in $A$, whose last point lies in $B$ and whose last reward lies in $E$.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 2.
- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Section 4.7 (the
  interaction law by the Ionescu-Tulcea theorem). <https://tor-lattimore.com/downloads/book/book.pdf>
