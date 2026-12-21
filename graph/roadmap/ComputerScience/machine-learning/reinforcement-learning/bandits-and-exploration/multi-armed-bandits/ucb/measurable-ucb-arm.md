# The arm chosen by UCB(δ) is measurable

Let $k \ge 1$, let $\delta$ be a real number and let $t \ge 1$. The [arm chosen by UCB$(\delta)$](ucb-arm.md) after a
history of $t - 1$ rounds is a
[measurable function](../../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
of the history, for the $\sigma$-algebra of the [histories](../canonical-bandit-model/history.md) and the discrete
$\sigma$-algebra on the arms.

## Remarks

The source takes $\delta \in (0, 1]$, a special case. In the formal statement, the histories have $t$ rounds, and the
arm chosen after them is that of round $t + 1$: the source's round $t$ is the formal round $t + 1$.

## Proof

The pull count $T_i(t - 1)$ and the sum of the rewards of arm $i$ are finite sums of measurable functions of the
coordinates of the history, so each index $\mathrm{UCB}_i(t - 1, \delta)$ is a measurable function with values in
$\mathbb R \cup \{+\infty\}$. The arm chosen is $i$ exactly when
$\mathrm{UCB}_j(t - 1, \delta) < \mathrm{UCB}_i(t - 1, \delta)$ for every $j < i$ and
$\mathrm{UCB}_j(t - 1, \delta) \le \mathrm{UCB}_i(t - 1, \delta)$ for every $j > i$, a finite intersection of measurable
sets.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Section 4.6,
  Definition 4.7, where a policy is a sequence of probability kernels from the histories to the arms, and Algorithm 3,
  which defines UCB$(\delta)$ as a policy, <https://tor-lattimore.com/downloads/book/book.pdf>.
