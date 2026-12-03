# The median procedure needs nearly N rationales

Let $X = \{1, \dots, N\}$ with its natural order, and let $\mathcal D$ be the family of subsets of $X$ with an odd number of elements. The *median procedure* is the choice function $\mathrm{med}$ on $\mathcal D$ that picks from each $A \in \mathcal D$ its median element in the natural order. Its [rationalization number](rationalization-by-multiple-rationales.md) $r(\mathrm{med})$ is taken in the domain variant (the RMR condition is required for every $A \in \mathcal D$).

**Proposition.** For every $N \ge 1$,

$$N - 6\sqrt N < r(\mathrm{med}) \le N - \sqrt N + 1.$$

## Depends on

- [Rationalization by multiple rationales](rationalization-by-multiple-rationales.md)

## Proof depends on

*Upper bound.* Put $s = \lceil \sqrt N \rceil - 1$. Then $s(s+3)/2 \le N$: for $N \ge 9$, $s < \sqrt N$ gives $s(s+3)/2 < (N + 3\sqrt N)/2 \le N$; for $N \le 8$, $s \le 2$ and $s(s+3)/2 \in \{0, 2, 5\}$ is at most $N$ in each case ($s = 0$ for $N = 1$, $s = 1$ for $2 \le N \le 4$, $s = 2$ for $5 \le N \le 8$). Take $N - s$ strict linear orders $\succ_k$, $k = s + 1, \dots, N$, with $k$ the top element of $\succ_k$, and choose their second elements so that each $j \in \{1, \dots, s\}$ is the second element of exactly $j$ of them; this uses $s(s+1)/2 \le N - s$ orders, since $s(s+3)/2 \le N$. Let $A \in \mathcal D$ with $|A| = 2m + 1$ and $c = \mathrm{med}(A)$.

- If $c \ge s + 1$, then $\succ_c$ ranks $c$ first.
- If $c = j \le s$, the $m$ elements of $A$ below $j$ lie in $\{1, \dots, j - 1\}$, so $m \le j - 1$, and $A$ has $m \le j - 1$ elements above $j$. The $j$ orders with $j$ second have distinct top elements, all greater than $s \ge j$, so at most $j - 1$ of those tops lie in $A$. In an order whose top is not in $A$, only the top is ranked above $j$, so $j$ is the greatest element of $A$.

Hence

$$r(\mathrm{med}) \le N - s = N + 1 - \lceil \sqrt N \rceil \le N - \sqrt N + 1.$$

*Lower bound.* The source argues from a lemma: if $r(\mathrm{med}) = K$, there is an RMR with $K$ orders whose top elements are distinct and form an interval $\{j, \dots, j + K - 1\}$ of the natural order. Assuming $K \le N - 6\sqrt N$, it builds a menu $Y \in \mathcal D$ whose median $z$ lies in a block of about $\sqrt N$ elements just below that interval, such that no order of the RMR ranks $z$ first in $Y$.

## Sources

- G. Kalai, A. Rubinstein and R. Spiegler, "Rationalizing choice functions by multiple rationales", *Econometrica* 70(6) (2002), 2481–2488, <https://doi.org/10.1111/j.1468-0262.2002.00446.x>, Section 3.2 (the median procedure, defined on sets with an odd number of elements), Proposition 4, Lemma 1 and their proofs, pp. 2486–2487.
