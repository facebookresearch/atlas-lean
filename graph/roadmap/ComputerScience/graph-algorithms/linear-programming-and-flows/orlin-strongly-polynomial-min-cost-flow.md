# Orlin's faster strongly polynomial minimum-cost flow

Orlin's enhanced capacity scaling algorithm solves the uncapacitated minimum-cost flow problem with $O(n \log n)$ shortest-path computations, giving a strongly polynomial bound of $O(n \log n\,(m + n \log n))$ operations; the capacitated problem takes $O(m \log n\,(m + n \log n))$.

**Theorem (Orlin, 1993).** Let $G = (V, A)$ be a directed graph with $n = |V| \ge 2$ vertices and $m = |A|$ arcs, let $c \colon A \to \mathbb{R}$ be arc costs and $b \colon V \to \mathbb{R}$ supplies with $\sum_{v \in V} b(v) = 0$. The *uncapacitated minimum-cost flow problem* asks for $x \colon A \to \mathbb{R}_{\ge 0}$ minimizing $\sum_{a \in A} c(a)\,x(a)$ subject to flow conservation

$$
\sum_{a \in \delta^{+}(v)} x(a) - \sum_{a \in \delta^{-}(v)} x(a) = b(v) \quad \text{for every } v \in V,
$$

where $\delta^{+}(v)$ and $\delta^{-}(v)$ are the arcs leaving and entering $v$. There is an algorithm that, on every instance having an optimal solution, returns an optimal $x$ using $O(n \log n\,(m + n \log n))$ additions, subtractions, multiplications, divisions and comparisons of real numbers, the bound depending on $n$ and $m$ only. If moreover each arc carries an upper capacity $u(a) \in \mathbb{R}_{\ge 0} \cup \{\infty\}$ and the constraint $x(a) \le u(a)$ is added, an optimal solution of every instance that has one is found with $O(m \log n\,(m + n \log n))$ such operations.

## Expansion

The algorithm maintains a pseudoflow and vertex potentials satisfying the reduced-cost optimality conditions, and works in scaling phases with parameter $\Delta$. In each phase it augments $\Delta$ units along shortest paths with respect to nonnegative reduced costs (Dijkstra's algorithm with Fibonacci heaps, in $O(m + n \log n)$ time) between vertices of large excess and large deficit. The new ingredient is contraction: once an arc carries flow exceeding $4n\Delta$ it remains positive in some optimal solution, so complementary slackness lets its endpoints be merged. A potential argument shows that after $O(\log n)$ phases some vertex becomes *active* and forces a contraction, which bounds the number of augmentations by $O(n \log n)$ independently of the data. The capacitated case reduces to the uncapacitated case on a bipartite network with $n + m$ vertices in which the augmentation count stays $O(m \log n)$ while shortest paths are still computed in $O(m + n \log n)$ time.

A formalization therefore needs the reduced-cost optimality criterion, the contraction lemma for abundant arcs, the phase-counting lemma and the capacitated-to-uncapacitated reduction.

Key unstated prerequisites needed before this node is ready for formalization:

- Reduced-cost optimality: a feasible flow is optimal if and only if there are potentials $\pi$ with $c(a) - \pi(\text{tail}) + \pi(\text{head}) \ge 0$ on every residual arc.
- Abundant-arc lemma: an arc whose flow exceeds $4n\Delta$ at the end of a $\Delta$-phase carries positive flow in some optimal solution, so its endpoints may be contracted.
- Strongly polynomial phase count: every $O(\log n)$ consecutive scaling phases contain a contraction, giving $O(n \log n)$ augmentations in total.
- Transformation of a capacitated network into an uncapacitated bipartite transshipment network preserving optimal costs.

## Depends on

- [Optimality conditions for minimum-cost flows](optimality-conditions-for-minimum-cost-flows.md)

## Proof depends on

- [Optimality conditions for minimum-cost flows](optimality-conditions-for-minimum-cost-flows.md)
- [Negative-cycle optimality criterion for minimum-cost flows](../../../GraphTheory/matchings-and-flows/t-joins-dijoins-and-network-flows/negative-cycle-optimality-for-min-cost-flow.md)
- [Dijkstra's algorithm with a Fibonacci heap in O(m + n log n) word-RAM time](../shortest-paths/dijkstra-priority-queue-costs/dijkstra-fibonacci-heap-word-ram.md)

## Sources

- J. B. Orlin, "A faster strongly polynomial minimum cost flow algorithm", Operations Research 41(2) (1993), 338–350, [https://doi.org/10.1287/opre.41.2.338](https://doi.org/10.1287/opre.41.2.338) (main results as stated in the abstract and introduction: the uncapacitated bound $O(n \log n\,S(n,m))$ and the capacitated bound $O(m \log n\,S(n,m))$ with $S(n,m) = O(m + n \log n)$).
