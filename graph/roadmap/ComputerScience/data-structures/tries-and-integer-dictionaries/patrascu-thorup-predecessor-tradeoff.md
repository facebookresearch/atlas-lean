# Pătraşcu–Thorup: time–space tradeoff for static predecessor search

Pătraşcu and Thorup determined, up to constant factors, the optimal query time of static predecessor search for every space bound, word length and key length, with deterministic queries, proving optimal a combination of fusion trees, van Emde Boas recursion and two refinements of the Beame–Fich method.

**Theorem (Pătraşcu–Thorup, 2006).** In *static predecessor search*, a set $Y$ of $n \ge 1$ integers of $\ell$ bits each is preprocessed so that, for every $\ell$-bit query $x$, the answer $\mathrm{pred}(x) = \max\{y \in Y : y \le x\}$ is returned, or a designated null answer if $x \lt \min Y$. In the *colored* version each element of $Y$ is colored red or blue and a query returns only the color of $\mathrm{pred}(x)$ (an arbitrary fixed answer when there is no predecessor). The parameters satisfy $\lg n \le \ell \le w$, where $w$ is the word (cell) length, and the structure uses $S \ge n$ words of $w$ bits. Throughout, $\lg x = \lceil \log_2(x + 2) \rceil$, so that $\lg x \ge 1$ for every $x \ge 0$, and

$$
a = \lg \frac{S}{n} + \lg w .
$$

Then the optimal worst-case query time is, up to constant factors,

$$
\max\left\{ 1,\ \min\left\{ \frac{\lg n}{\lg w}, \ \lg \frac{\ell - \lg n}{a}, \ \frac{\lg \frac{\ell}{a}}{\lg\left(\frac{a}{\lg n} \cdot \lg \frac{\ell}{a}\right)}, \ \frac{\lg \frac{\ell}{a}}{\lg\left(\lg \frac{\ell}{a} \big/ \lg \frac{\lg n}{a}\right)} \right\}\right\}.
$$

The outer maximum is needed: even the colored answer depends on the stored data, so every query needs at least one probe, while the minimum alone can tend to $0$. For $S = n$, $\ell = \lg n$ and $w = 2^{n}$, for example, $a$ has order $n$ and the first and third branches tend to $0$. Precisely: (upper bound) on a unit-cost word RAM with $w$-bit words, $w = \Omega(\lg n)$, there is a structure of $O(S)$ words with a deterministic query algorithm achieving this bound, constructible from the sorted list of $Y$ by a randomized algorithm in expected time $O(S)$; (lower bound) in the cell-probe model with $w$-bit cells and $S$ cells, every deterministic query algorithm for the colored predecessor problem, and hence for predecessor search, needs this many probes for some set $Y$ and some query. When $S \ge n^{1 + \varepsilon}$ for a constant $\varepsilon \gt 0$, the lower bound also holds in the stronger communication-game model, even for randomized protocols with two-sided error. In particular, for $w = \ell = \gamma \lg n$ with a constant $\gamma \gt 1$ and space $S = n (\lg n)^{O(1)}$, the optimal query time is $\Theta(\lg \ell)$, attained by van Emde Boas' structure.

## Expansion

The lower bound uses round elimination in the asymmetric communication game between the querier and the table, strengthened by a cell-probe elimination lemma based on the direct-sum (multiple-query) simulation: an algorithm for many independent predecessor subproblems is simulated by a communication protocol with fewer rounds, and hard distributions combining long and short keys bound what each round can reveal. The upper bounds come from fusion trees and B-trees (first branch), van Emde Boas recursion stopped at key length $a$ by complete tabulation and started by a table lookup on the first $\lg n$ bits (second branch), and two refinements of the Beame–Fich recursion (third and fourth branches), the last one designed for space close to linear.

Key unstated prerequisites needed before this node is ready for formalization:

- The static predecessor problem, fusion trees and van Emde Boas trees.
- Cell-probe lower bounds via asymmetric communication complexity and round elimination.
- The direct-sum (multiple-query) simulation for cell-probe structures.

## Depends on

- [Static predecessor problem on word keys](fusion-trees/static-predecessor-problem.md)
- [The cell-probe model](../range-query-and-spatial-structures/advanced-data-structures/the-cell-probe-model.md)

## Proof depends on

- [Static predecessor problem on word keys](fusion-trees/static-predecessor-problem.md)
- [The cell-probe model](../range-query-and-spatial-structures/advanced-data-structures/the-cell-probe-model.md)
- [Fusion trees answer predecessor queries in O(log_w n) time](fusion-trees/fusion-tree-predecessor-bound.md)
- [Predecessor in doubly logarithmic time](van-emde-boas-tree/predecessor-in-doubly-logarithmic-time.md)
- [Direct-sum simulation of many parallel queries](../../../TheoryOfComputation/communication-complexity/asymmetric-communication-and-static-data-structures/direct-sum-simulation.md)

## Sources

- M. Pătraşcu and M. Thorup, “Time-space trade-offs for predecessor search”, *Proceedings of the 38th Annual ACM Symposium on Theory of Computing (STOC 2006)* (2006), 232–240, [doi:10.1145/1132516.1132551](https://doi.org/10.1145/1132516.1132551) (Section 1.3, equation (1), with the conventions $\lg x = \lceil \log_2(x + 2) \rceil$ and $a = \lg(S/n) + \lg w$, the statement of the computational models below it, and the consequence for polynomial universes in the abstract, in the author version [https://arxiv.org/abs/cs/0603043](https://arxiv.org/abs/cs/0603043)).
