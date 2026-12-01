# Concave generalized flow problem

Let $G = (V, E)$ be a finite directed graph without parallel or oppositely directed arcs. Each arc $ij \in E$ has capacities $l_{ij} \le u_{ij}$ and a continuous, increasing, concave *gain function* $\Gamma_{ij} : [l_{ij}, u_{ij}] \to \mathbb{R} \cup \{-\infty\}$: if $\alpha$ units of flow enter the arc, $\Gamma_{ij}(\alpha)$ units leave it. Each node $i$ has a demand $b_i \in \mathbb{R}$. A *pseudoflow* is a function $f : E \to \mathbb{R}$ with $l \le f \le u$; its *excess* at node $i$ is

$$e_i = \sum_{j : ji \in E} \Gamma_{ji}(f_{ji}) - \sum_{j : ij \in E} f_{ij} - b_i.$$

- In the *sink formulation* there is a distinguished node $t$. A pseudoflow is *feasible* if $e_i \ge 0$ for every $i \ne t$ and $e_t > -\infty$, and the problem is to maximize $e_t$ over feasible pseudoflows.
- In the *symmetric formulation* each node has a penalty factor $M_i > 0$, and the problem is to minimize the *excess discrepancy* $\sum_{i \in V} M_i \lambda_i$ over pseudoflows $f$ and $\lambda \ge 0$ with $e_i + \lambda_i \ge 0$ for every $i \in V$.

With linear gains $\Gamma_{ij}(\alpha) = \gamma_{ij}\alpha$, $\gamma_{ij} > 0$, this is the classical generalized flow problem. Each excess $e_i$ is a sum of concave functions of single arc flows minus a linear function of $f$, so it is concave in $f$, and the constraints $e_i \ge 0$ and $e_i + \lambda_i \ge 0$ define convex sets: both formulations maximize a concave or minimize a linear objective over a convex set. Gains equal to $-\infty$ are allowed, as for $\Gamma_{ij}(\alpha) = c_{ij} \log \alpha$, which the market applications use, so feasibility forces flow onto such arcs.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. A. Végh, "Concave generalized flows with applications to market equilibria", *Mathematics of Operations Research* 39(2):573–596, 2014, <https://doi.org/10.1287/moor.2013.0623>: Section 2 (the linear and concave sink formulations, the symmetric formulation, the complexity model and Theorem 1) and Section 3 (the market applications). The source writes $\Gamma$ for the gain functions.
