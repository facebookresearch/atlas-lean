# Arora–Barak–Steurer subexponential algorithm for Unique Games and Small-Set Expansion

For every $\varepsilon \in (0, 1/2)$ and alphabet size $k$, Unique Games with completeness $1 - \varepsilon$ and soundness $1/2$ is solvable in subexponential time $\exp(k \cdot n^{O(\varepsilon^{1/3})})$, and similarly for Small-Set Expansion.

## Statement

There exists an absolute constant $C > 0$ such that for every $\varepsilon \in (0, 1/2)$ and alphabet size $k \ge 2$:

1. Given an $n$-vertex Unique Games instance over alphabet $[k]$ with optimal value at least $1 - \varepsilon$, there is a deterministic algorithm running in time $\exp\bigl(k \cdot n^{C \varepsilon^{1/3}}\bigr)$ that finds a labeling satisfying at least $1 - O(\varepsilon^{1/3})$ (in particular at least $1/2$ for small $\varepsilon$) of the constraints.
2. Given a $d$-regular $n$-vertex graph $G$ containing a set $S$ of volume $\delta \in (0, 1/2)$ with edge expansion $\Phi(S) \le \varepsilon$, there is a deterministic algorithm running in time $\exp(n^{O(\varepsilon / \eta)} / \delta)$ finding a set of small volume with expansion at most $\eta$.

Consequently, assuming the Exponential Time Hypothesis, any NP-hardness reduction from 3-SAT to $(1 - \varepsilon, 1/2)$-Unique Games must incur a superpolynomial blow-up of at least $n^{\Omega(1 / \varepsilon^{1/3})}$.

## Expansion

Decompose the Arora–Barak–Steurer algorithm into four modular components:

1. *Threshold-rank graph decomposition*: prove that any $n$-vertex regular graph can be partitioned by removing at most an $\varepsilon$-fraction of edges into components each having $(1 - \eta)$-threshold rank at most $n^{O(\varepsilon / \eta)}$.
2. *Subspace enumeration for low threshold-rank Unique Games*: given a Unique Games instance whose label-extended graph has $(1 - \eta)$-threshold rank $r$, solve the instance by enumerating over an $\varepsilon$-net of the $r$-dimensional top eigenspace in time $\exp(O(r))$.
3. *Cheeger-type bound for high-rank graphs*: prove that graphs with many eigenvalues near $1$ contain a small sparse cut (via random-walk return probabilities and local spectral sweep), driving the iterative decomposition of step 1.
4. *ETH blow-up corollary*: deduce that under ETH, no linear- or polynomial-size reduction from 3-SAT can produce $(1 - \varepsilon, 1/2)$-Unique Games instances for arbitrarily small $\varepsilon$.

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

- S. Arora, B. Barak, and D. Steurer, "Subexponential algorithms for Unique Games and related problems", *Journal of the ACM* 62(5):42:1–42:25, 2015, Theorem 1.1 and Theorem 1.2, [https://doi.org/10.1145/2775105](https://doi.org/10.1145/2775105).
- P. Raghavendra and D. Steurer, "Graph expansion and the unique games conjecture", *Proceedings of the 42nd Annual ACM Symposium on Theory of Computing (STOC)*, pp. 755–764, 2010, [https://doi.org/10.1145/1806689.1806792](https://doi.org/10.1145/1806689.1806792).
