# The median procedure needs nearly N rationales

Let $X = \{1, \dots, N\}$ with its natural order, and let $\mathcal D$ be the family of subsets of $X$ with an odd number of elements. The *median procedure* is the choice function $\mathrm{med}$ on $\mathcal D$ that picks from each $A \in \mathcal D$ its median element in the natural order. Its [rationalization number](rationalization-by-multiple-rationales.md) $r(\mathrm{med})$ is taken in the domain variant (the RMR condition is required for every $A \in \mathcal D$).

**Proposition.** For every $N \ge 1$,

$$N - 6\sqrt N < r(\mathrm{med}) \le N - \sqrt N + 1.$$

## Depends on

- [Rationalization by multiple rationales](rationalization-by-multiple-rationales.md)

## Proof depends on

*Upper bound (source, proof of Proposition 4, p. 2486).* Taking $t = \sqrt N - 1$, build $N - t$ strict linear orders whose top elements are $t + 1, \dots, N$, placing each $j \in \{1, \dots, t\}$ in second place in $j$ distinct orders (using $\sum_{j=1}^t j = t(t+1)/2 \le N - t$ orders): any odd menu with median $c \ge t + 1$ is rationalized by the order with $c$ first, and any odd menu with median $j \le t$ has at most $j - 1$ elements above $j$, so at least one order with $j$ second has its top element outside the menu.

*Lower bound.* The source argues from a lemma: if $r(\mathrm{med}) = K$, there is an RMR with $K$ orders whose top elements are distinct and form an interval $\{j, \dots, j + K - 1\}$ of the natural order. Assuming $K \le N - 6\sqrt N$, it builds a menu $Y \in \mathcal D$ whose median $z$ lies in a block of about $\sqrt N$ elements just below that interval, such that no order of the RMR ranks $z$ first in $Y$.

## Sources

- G. Kalai, A. Rubinstein and R. Spiegler, "Rationalizing choice functions by multiple rationales", *Econometrica* 70(6) (2002), 2481–2488, <https://doi.org/10.1111/j.1468-0262.2002.00446.x>, Section 3.2 (the median procedure, defined on sets with an odd number of elements), Proposition 4, Lemma 1 and their proofs, pp. 2486–2487.
