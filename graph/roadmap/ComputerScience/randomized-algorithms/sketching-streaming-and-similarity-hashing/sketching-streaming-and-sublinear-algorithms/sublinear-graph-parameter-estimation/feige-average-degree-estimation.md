# Feige: estimating the average degree in sublinear time

Feige showed that, using degree queries on about $\sqrt{n/d_0}/\varepsilon$ random vertices, where $d_0$ is a lower bound on the average degree, the average degree of an $n$-vertex graph can be approximated within a factor $2 + \varepsilon$, and that no algorithm with $o(n)$ degree queries beats factor 2.

**Theorem (Feige, 2006).** (a) Let $X_1, \dots, X_k$ be independent nonnegative random variables with $\mathbb{E}[X_i] \le 1$ for all $i$. Then $\Pr\bigl[\sum_{i=1}^{k} X_i < k + 1\bigr] \ge \frac{1}{13}$. (b) Let $G$ be a graph on $n$ vertices with average degree $\bar d \ge d_0 \ge 1$, accessed only through queries returning the degree of a given vertex. For every $\varepsilon \in (0, 1)$ there is an algorithm making $O\bigl(\sqrt{n/d_0}/\varepsilon\bigr)$ degree queries that outputs $\hat d$ with $\bar d/(2 + \varepsilon) \le \hat d \le \bar d$ with probability at least $2/3$. (c) For every constant $\delta \in (0, 1]$, every algorithm that uses $o(n)$ degree queries fails, on some graph and with constant probability, to output $\hat d$ with $\bar d/(2 - \delta) \le \hat d \le \bar d$.

## Expansion

The algorithm takes the minimum, over a constant number of groups, of the average degree of $O(\sqrt{n/d_0}/\varepsilon)$ uniformly random vertices, after a downward rescaling. In particular, for groups of size $k$, part (a) applied to degrees divided by $\bar d$ gives a constant chance that an average is below $(1+1/k)\bar d$, not necessarily below $\bar d$. Scale by $k/(k+1)$ and allow for that factor in the lower-tail estimate. The averages do not underestimate by much more than a factor $2$: only few vertices have a very high degree, so only few edges join two of them, and the other vertices carry at least about half of the edge endpoints. The contribution of these low-degree vertices has a small variance and concentrates, and a union bound over the groups finishes the estimate. The lower bound for factor $2$ compares a graph with a small dense part to one without it.

Key unstated prerequisites needed before this node is ready for formalization:

- Markov's inequality and tail bounds for sums of independent nonnegative variables with unbounded variance.
- Degree sums, edge counting and the distribution of degrees in graphs.
- Query-model lower bounds by hiding a small dense subgraph.

## Depends on

None.

## Proof depends on

- [Markov abs pow](../../../../../Probability/laws-of-large-numbers/classical-inequalities-and-limit-theorems/markov-abs-pow.md)
- [Variance of the sample mean under pairwise independence](../../../../../Probability/laws-of-large-numbers/variance-sample-mean-of-pairwise.md)

## Sources

- U. Feige, “On Sums of Independent Random Variables with Unbounded Variance and Estimating the Average Degree in a Graph”, *SIAM Journal on Computing* 35(4) (2006), 964–984, [doi:10.1137/s0097539704447304](https://doi.org/10.1137/s0097539704447304) (main theorems).
