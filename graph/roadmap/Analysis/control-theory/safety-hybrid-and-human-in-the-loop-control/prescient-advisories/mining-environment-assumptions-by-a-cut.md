# Mining environment assumptions by a cut

Let $D$ be the condensed counterstrategy graph, with initial vertices $I$ and failure-prone vertices $B$. Fix an integer response time $T\ge 1$. Define

$$
B_T=\{v:\text{a walk of at most }T-1\text{ edges leads from }v\text{ to }B\}.
$$

Length zero counts. Assume $I\cap B_T=\varnothing$. Delete $B_T$ and its incident edges. Use the sources and terminals of the remaining graph, meaning all vertices of indegree zero and all vertices of outdegree zero there.

With nonnegative weights $w(e)$ on the remaining edges as in the counterstrategy cost model, add a new source $s$ with arcs to the sources and a new sink $t$ with arcs from the terminals. Give the added arcs sufficiently large weights to exclude them from a minimum cut whenever a cut using only original edges exists. The mining step seeks the original edges $E_\phi$ of such a minimum $s$-$t$ cut, with cost $\sum_{e\in E_\phi}w(e)$.

For each selected edge $e$, let $a_e$ describe its current input and output valuations and $b_e$ the forbidden next environment inputs. The mined assumption is

$$
\phi=\bigwedge_{e\in E_\phi}\mathbf G(a_e\to\neg\mathbf X b_e).
$$

An advisory is requested when a current valuation satisfies $a_e$ and the next input satisfies $b_e$ for some selected edge. No next output is tested. This definition requires a cut consisting of original edges and the corresponding transition predicates.

## Depends on

- [Safety failure labels on a counterstrategy graph](safety-failure-labels-and-condensation.md)
- [Walks of a given length](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/adjacency-list/walk.md)
- [Source–sink cut](../../../../GraphTheory/matchings-and-flows/network-flows/max-flow-min-cut-theorem/is-stcut.md)
- [Cut capacity](../../../../GraphTheory/matchings-and-flows/network-flows/max-flow-min-cut-theorem/cut-capacity.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [The always operator of LTL](../../../../Logic/temporal-logic/linear-temporal-logic/always.md)
- [Implication in LTL](../../../../Logic/temporal-logic/linear-temporal-logic/imp.md)

## Sources

- W. Li, D. Sadigh, S. S. Sastry and S. A. Seshia, [*Synthesis for Human-in-the-Loop Control Systems*](https://sites.bu.edu/depend/files/2017/02/hilp-tacas14.pdf#page=10), TACAS 2014, §5.1, p. 10 for the weights, §5.2, pp. 10–11 for the reduction and assumptions, and Algorithm 1, p. 12 (authors' pagination).
