# Arora–Barak–Steurer subexponential algorithm for Unique Games and Small-Set Expansion

There is an absolute constant $\alpha > 0$ such that a $(1 - \varepsilon)$-satisfiable Unique Games instance with alphabet size $k$ can be satisfied to within $1 - \varepsilon^{\alpha}$ in time $\exp(k\, n^{\varepsilon^{\alpha}})$, with a corresponding subexponential algorithm for Small-Set Expansion.

## Statement

1. *Unique Games* (Theorem 1.1): there is an absolute constant $\alpha > 0$ and an algorithm running in time $\exp(k\, n^{\varepsilon^{\alpha}})$ that, given $\varepsilon > 0$ and an $n$-variable Unique Games instance with alphabet size $k$ in which a $1 - \varepsilon$ fraction of the constraints can be satisfied, outputs an assignment satisfying at least a $1 - \varepsilon^{\alpha}$ fraction of the constraints. In particular it satisfies at least half of them whenever $\varepsilon^{\alpha} \le 1/2$.
2. *Small-Set Expansion* (Theorem 2.1): for every $\beta \in (0, 1)$, $\varepsilon > 0$ and $\delta > 0$ there is an algorithm running in time $\exp\bigl(n^{O(\varepsilon^{1 - \beta})}\bigr)\, \mathrm{poly}(n)$ that, given a regular $n$-vertex graph $G$ containing a set $S$ of at most $\delta n$ vertices with edge expansion $\Phi(S) \le \varepsilon$, finds a set $S'$ of at most $\delta n$ vertices with $\Phi(S') \le O(\varepsilon^{\beta/3})$.

Consequently, if 3-SAT on $N$ variables requires time $2^{\Omega(N)}$, a reduction from 3-SAT to $(1 - \varepsilon)$-satisfiable Unique Games instances (with the soundness needed for the Unique Games Conjecture) of size $N^{c(\varepsilon)}$ must have $c(\varepsilon)$ growing without bound as $\varepsilon \to 0$, at least of order $\varepsilon^{-\alpha}$; for each fixed $\varepsilon$ the reduction may still be polynomial.

## Expansion

Decompose the Arora–Barak–Steurer algorithm into four modular components:

1. *Threshold-rank graph decomposition*: prove that any $n$-vertex regular graph can be partitioned by removing at most an $\varepsilon$-fraction of edges into components each having $(1 - \eta)$-threshold rank at most $n^{O(\varepsilon / \eta)}$.
2. *Subspace enumeration for low threshold-rank Unique Games*: given a Unique Games instance whose label-extended graph has $(1 - \eta)$-threshold rank $r$, solve the instance by enumerating over an $\varepsilon$-net of the $r$-dimensional top eigenspace in time $\exp(O(r))$.
3. *Cheeger-type bound for high-rank graphs*: prove that graphs with many eigenvalues near $1$ contain a small sparse cut (via random-walk return probabilities and local spectral sweep), driving the iterative decomposition of step 1.
4. *ETH blow-up corollary*: deduce that under ETH, no reduction from 3-SAT whose size exponent is bounded independently of $\varepsilon$ can produce $(1 - \varepsilon)$-satisfiable Unique Games instances with the required soundness for arbitrarily small $\varepsilon$.

## Depends on

- [The Unique Games Conjecture](../../../pcp-and-inapproximability/pcp-constructions/the-unique-games-conjecture.md)
- [The small-set expansion hypothesis](../../../pcp-and-inapproximability/sdp-optimality-and-approximation-resistance/small-set-expansion-hypothesis.md)
- [Exponential Time Hypothesis and Strong Exponential Time Hypothesis](../../../fine-grained-complexity/fine-grained-hypotheses/exponential-time-hypothesis-and-strong.md)

## Proof depends on

- [The Unique Games Conjecture](../../../pcp-and-inapproximability/pcp-constructions/the-unique-games-conjecture.md)
- [The small-set expansion hypothesis](../../../pcp-and-inapproximability/sdp-optimality-and-approximation-resistance/small-set-expansion-hypothesis.md)
- [Exponential Time Hypothesis and Strong Exponential Time Hypothesis](../../../fine-grained-complexity/fine-grained-hypotheses/exponential-time-hypothesis-and-strong.md)

## Background

- [Raghavendra–Steurer: small-set expansion hypothesis implies the Unique Games Conjecture](../../../pcp-and-inapproximability/sdp-optimality-and-approximation-resistance/sse-implies-ugc.md): Raghavendra–Steurer reduction from Small-Set Expansion to Unique Games.

## Sources

- S. Arora, B. Barak, and D. Steurer, "Subexponential algorithms for Unique Games and related problems", *Journal of the ACM* 62(5):42:1–42:25, 2015, Theorem 1.1 and Theorem 2.1 (author version numbering), [https://doi.org/10.1145/2775105](https://doi.org/10.1145/2775105).
- P. Raghavendra and D. Steurer, "Graph expansion and the unique games conjecture", *Proceedings of the 42nd Annual ACM Symposium on Theory of Computing (STOC)*, pp. 755–764, 2010, [https://doi.org/10.1145/1806689.1806792](https://doi.org/10.1145/1806689.1806792).
