# Parsimony implies Pareto-optimality, not converse

This page compares two notions of optimality for reconciliations of a gene tree with a dated species tree under the duplication-transfer-loss (DTL) model. One is Pareto optimality of event count vectors. The other is parsimony for a positive cost vector. It asks whether one notion implies the other.

Let $G$ be a gene tree and $S'$ a subdivided dated species tree. A reconciliation $\alpha$ of $G$ with $S'$ (built from speciation, duplication, transfer, speciation-loss, transfer-loss and no-event steps) has an **event count vector** $v(\alpha) = (d, t, l) \in \mathbb{N}^3$ counting its duplications, transfers and losses. Order vectors componentwise, with $v < v'$ meaning $v \le v'$ and $v \ne v'$.

- $\alpha$ is **Pareto-optimal** if no reconciliation $\alpha'$ has $v(\alpha') < v(\alpha)$.
- For a cost vector $c = (\delta, \tau, \lambda)$ of strictly positive reals, where $\delta$, $\tau$ and $\lambda$ are the costs of a duplication, a transfer and a loss, $\operatorname{cost}(\alpha, c) = v(\alpha) \cdot c$ (the dot product). $\alpha$ is **parsimonious** for $c$ if no reconciliation has strictly smaller cost.

**Theorem.** Every reconciliation parsimonious for some positive cost vector is Pareto-optimal, but the converse fails: there are gene and species trees with a Pareto-optimal reconciliation of event count vector $(1, 2, 4)$ that is parsimonious for no strictly positive cost vector.

## Expansion

If $v(\alpha') < v(\alpha)$ then $v(\alpha') \cdot c < v(\alpha) \cdot c$ for any strictly positive $c$, so a dominated reconciliation is never parsimonious. Conversely, parsimonious reconciliations for positive costs are exactly the Pareto points on the lower convex hull of the attainable event count vectors. A Pareto point strictly inside the hull is optimal for no linear cost.

## Sources

- T.-H. To, E. Jacox, V. Ranwez and C. Scornavacca, *A fast method for calculating reliable event supports in tree reconciliations via Pareto optimality*, BMC Bioinformatics 16 (2015), 384, Remark 2 (section "Parsimonious reconciliation with respect to a cost range") and Fig. 3. <https://doi.org/10.1186/s12859-015-0803-x> (PMCID: PMC4647304)
