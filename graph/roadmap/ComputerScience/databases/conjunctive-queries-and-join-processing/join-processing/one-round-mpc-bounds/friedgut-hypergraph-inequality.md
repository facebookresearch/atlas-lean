# Friedgut's inequality for fractional edge covers

Let $q(x_1, \dots, x_k) = S_1(\bar{x}_1), \dots, S_\ell(\bar{x}_\ell)$ be a full conjunctive query with $k \ge 1$ distinct variables, $\ell \ge 1$ atoms, no constants, and no repeated variables within any atom, so that each atom $S_j$ has arity $r_j = |\mathrm{vars}(S_j)| \ge 1$. Fix an integer $n \ge 1$. For each $j \in \{1, \dots, \ell\}$, let $w_j \colon [n]^{r_j} \to \mathbb{R}_{\ge 0}$ be a nonnegative weight function. For any tuple $\mathbf{a} = (a_1, \dots, a_k) \in [n]^k$, write $\mathbf{a}_j \in [n]^{r_j}$ for the projection of $\mathbf{a}$ onto the variables of $S_j$ in their atom order. Let $\mathbf{u} = (u_1, \dots, u_\ell)$ be a fractional edge cover of the query hypergraph of $q$, meaning $u_j \ge 0$ for all $j \in \{1, \dots, \ell\}$ and $\sum_{j : x_i \in \mathrm{vars}(S_j)} u_j \ge 1$ for every $i \in \{1, \dots, k\}$. Then

$$
\sum_{\mathbf{a} \in [n]^k} \prod_{j=1}^\ell w_j(\mathbf{a}_j) \le \prod_{j=1}^\ell \left(\sum_{\mathbf{a}_j \in [n]^{r_j}} w_j(\mathbf{a}_j)^{1/u_j}\right)^{u_j},
$$

where any factor with $u_j = 0$ is interpreted via the limit $\lim_{u \to 0^+} \bigl(\sum_{\mathbf{a}_j \in [n]^{r_j}} w_j(\mathbf{a}_j)^{1/u}\bigr)^u = \max_{\mathbf{a}_j \in [n]^{r_j}} w_j(\mathbf{a}_j)$.

## Depends on

- [Query](../../conjunctive-queries/query.md)
- [Natural join queries, their hypergraphs and fractional edge covers](../natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)

## Proof depends on

- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)

## Sources

- P. Beame, P. Koutris and D. Suciu, *Communication Steps for Parallel Query Processing*, Proc. 32nd ACM PODS (2013), pp. 273–284, [authors' copy, §2.6, eq. (4), p. 5](https://homes.cs.washington.edu/~beame/papers/mpcpods.pdf#page=5), crediting E. Friedgut, *Hypergraphs, entropy, and inequalities*, *Amer. Math. Monthly* 111(9) (2004), pp. 749–760 (not read; unverified).
- P. Koutris, *Query Processing for Massively Parallel Systems*, Ph.D. dissertation, University of Washington (2015), [§2.4, eq. (2.9), p. 16](https://pages.cs.wisc.edu/~paris/papers/thesis.pdf#page=26).
- H. Q. Ngo, *Worst-Case Optimal Join Algorithms: Techniques, Results, and Open Problems*, [arXiv:1803.09930v3, §4.1, Theorem 4.1, pp. 9–10](https://arxiv.org/pdf/1803.09930v3#page=9) (equivalent weighted form proved by induction on the number of variables via generalized Hölder's inequality).
