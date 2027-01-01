# Feldman–Mehta–Mirrokni–Muthukrishnan: online stochastic matching beats $1 - 1/e$

Feldman, Mehta, Mirrokni and Muthukrishnan showed that when online vertices are drawn i.i.d. from a known distribution with integral expected arrival counts, and the expected optimum is at least $\beta n$ for a fixed $\beta > 0$, the two-suggested-matchings algorithm, which follows a plan computed offline, matches about $0.670$ of the optimum with high probability, beating the adversarial bound $1 - 1/e$.

**Theorem (Feldman–Mehta–Mirrokni–Muthukrishnan, 2009).** Let $G = (A \cup I, E)$ be a bipartite graph of offline vertices $A$ and online types $I$, and for each type $i \in I$ let $e_i \ge 1$ be an integer; put $n = \sum_{i \in I} e_i$ and let $\mathcal{D}$ be the distribution on $I$ with $\Pr[i] = e_i/n$. The graph and the numbers $e_i$ are known in advance. Then $n$ online vertices arrive, their types drawn independently from $\mathcal{D}$; each must be matched irrevocably on arrival to an unmatched neighbour of its type in $A$, or left unmatched. Let $\mathrm{OPT}$ be the maximum matching size of the realized graph, in which each arrival is adjacent to the neighbours of its type. Let $\alpha = \frac{1 - 2/e^2}{4/3 - 2/(3e)} \approx 0.67029$. For every $\varepsilon > 0$ and $\beta > 0$ there are $c, n_0 > 0$ such that the two-suggested-matchings algorithm described below satisfies, on every instance with $n \ge n_0$ and $\mathbb{E}[\mathrm{OPT}] \ge \beta n$,

$$
\Pr\Bigl[\mathrm{ALG} \ge (\alpha - \varepsilon)\,\mathrm{OPT}\Bigr] \ge 1 - e^{-c n},
$$

hence also $\mathbb{E}[\mathrm{ALG}]/\mathbb{E}[\mathrm{OPT}] \ge \alpha - \varepsilon - o(1)$ as $n \to \infty$. Moreover, there is an instance (a $6$-cycle with three equally likely types and $n = 3$) on which every online algorithm, deterministic or randomized, has $\mathbb{E}[\mathrm{ALG}/\mathrm{OPT}] \le 26/27$.

## Expansion

*Reduction to unit counts.* Replace each type $i$ by $e_i$ clones with the same neighbours; an arrival of type $i$ is assigned independently to a uniformly random one of its clones. The clones are then $n$ types, each of probability $1/n$, and the realized graph, hence $\mathrm{OPT}$, is unchanged. (Without this cloning a single type with $e_i = n$ could use only two suggested partners and would match at most $2$ of $n$ arrivals.)

*Offline flow and colouring.* In the cloned instance compute an integral maximum flow from a source to a sink in which each offline vertex has capacity $2$ from the source, each edge $(a, i) \in E$ has capacity $1$, and each type has capacity $2$ to the sink. The edges carrying flow form vertex-disjoint paths and cycles; colour cycles alternately. On odd-length paths alternate starting and ending blue, so an isolated edge is blue. On even paths with endpoints in $A$, alternate starting blue. On even paths with endpoints in $I$, colour the first two edges blue, then alternate red and blue. Thus each type has at most one blue and at most one red edge. *Online rule.* The first arrival of a type tries its blue partner and the second tries its red partner, being matched if that partner is still free; later arrivals of the same type are dropped.

*Analysis.* For an offline vertex with a blue edge to $i_b$ and a red edge to $i_r$, it is matched whenever $i_b$ arrives at least once or $i_r$ arrives at least twice; balls-into-bins estimates with Azuma concentration give lower bounds on the number of matched offline vertices of each colour pattern, such as $(1 - 2/e^2)$ for the vertices with one blue and one red edge, each up to $\varepsilon n$ with probability $1 - e^{-\Omega(n)}$. The minimum cut of the flow network yields, with high probability, an upper bound on $\mathrm{OPT}$ in terms of the same pattern counts, and combining the two gives the ratio $\alpha$. The $26/27$ bound: conditional on matching the first arrival of type $x$ to $a$, let $y$ be the other type adjacent to $a$. If the next two arrivals are both of type $y$, any algorithm matches at most two vertices while $\mathrm{OPT} = 3$; this event has conditional probability $1/9$. If the first arrival is skipped, choose either of its neighbours for $a$; the same event still costs one match.

Key unstated prerequisites needed before this node is ready for formalization:

- The known i.i.d. model with integral expected counts and the clone reduction preserving the realized graph.
- Integral maximum flows, the max-flow min-cut theorem and the reachability minimum cut, used to bound $\mathrm{OPT}$ from above.
- Decomposition of a flow with capacities $2$ at the endpoints into paths and cycles and the blue–red colouring rule.
- Balls-into-bins estimates with Azuma-type concentration for the probabilities that bins receive at least one or at least two balls.

## Depends on

None.

## Proof depends on

- [Max-flow min-cut theorem](../../../GraphTheory/matchings-and-flows/network-flows/max-flow-min-cut-theorem/max-flow-min-cut.md)

## Sources

- J. Feldman, A. Mehta, V. Mirrokni and S. Muthukrishnan, “Online Stochastic Matching: Beating 1-1/e”, *2009 50th Annual IEEE Symposium on Foundations of Computer Science* (2009), 117–126, [doi:10.1109/focs.2009.72](https://doi.org/10.1109/focs.2009.72) (in the full version, arXiv:0905.4100: Theorem 5 for the two-suggested-matchings algorithm with the reduction to $e_i = 1$, and Theorem 3 with the $6$-cycle instance for the $26/27$ bound).
