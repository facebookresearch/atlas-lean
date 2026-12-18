# Lovász theta semidefinite optimization on perfect graphs

Lovász's theta number $\vartheta(G)$ is expressed by a Slater-strictly-feasible semidefinite program whose optimal value is sandwiched between the independence number and the clique cover number, yielding polynomial-time algorithms for maximum independent set, maximum clique, and minimum vertex coloring on perfect graphs.

Let $G = (V, E)$ be a finite simple undirected graph on $n = |V| \ge 1$ vertices with nonnegative vertex weights $w : V \to \mathbb{Z}_{\ge 0}$, and let $J_w = \sqrt{w} (\sqrt{w})^\top \in \mathbb{S}^V$.

1. (**Primal–dual SDP formulation of weighted $\vartheta$**) The weighted Lovász theta number $\vartheta(G, w) = \max \{ w^\top x : x \in \mathrm{TH}(G) \}$ equals the common optimal value of the strictly feasible dual pair of SDPs

$$
\max \bigl\{ \langle J_w, X \rangle : \operatorname{tr}(X) = 1,\; X_{uv} = 0 \; (\{u, v\} \in E),\; X \succeq 0 \bigr\}
$$

and

$$
\min \bigl\{ t \in \mathbb{R} : Z \in \mathbb{S}^V,\; t I - Z \succeq 0,\; Z_{vv} = w_v \; (v \in V),\; Z_{uv} = \sqrt{w_u w_v} \; (u \ne v,\; \{u, v\} \notin E) \bigr\}.
$$

Both SDPs satisfy Slater's condition (taking $X = \frac{1}{n} I \succ 0$ and large $t > 0$), so strong duality holds and $\vartheta(G, w)$ can be computed to any additive accuracy $\varepsilon > 0$ in time polynomial in $n$, $\log(1 + \max_v w_v)$, and $\log(1/\varepsilon)$ via the ellipsoid method.

2. (**Polynomial-time optimization on perfect graphs**) When $G$ is a perfect graph, $\alpha(G, w) = \vartheta(G, w) = \bar{\chi}(G, w)$ (by Lovász's sandwich theorem and equality on perfect graphs). Computing $\vartheta(G, w)$ to accuracy $< 1/2$ determines the exact integer maximum weight $\alpha(G, w)$ of an independent set; self-reducibility by vertex deletion and rounding then finds a maximum-weight independent set, a maximum-weight clique (in $\bar{G}$, which is also perfect), and an optimal vertex coloring in polynomial time.

## Proof idea

Strict feasibility of $X = \frac{1}{n} I \succ 0$ for the primal SDP and of $t I - J_w \succ 0$ for $t > \sum_v w_v$ for the dual SDP implies strong SDP duality by Slater's condition, and the dual formulation coincides with the orthogonal-labeling / theta-body maximum $\max_{x \in \mathrm{TH}(G)} w^\top x$. The ellipsoid method separates the PSD cone via Cholesky factorization / minimum eigenvectors in polynomial time, approximating $\vartheta(G, w)$ to within $1/4$. For a perfect graph $G$ with integer weights $w$, $\vartheta(G, w) = \alpha(G, w) \in \mathbb{Z}$, so rounding to the nearest integer gives $\alpha(G, w)$ exactly. Testing whether $\alpha(G - v, w) = \alpha(G, w)$ identifies removable vertices one by one until an optimal independent set remains; iterating independent-set extraction on weighted subgraphs (or using the anti-blocker $\mathrm{STAB}(\bar{G})$ via the ellipsoid method) constructs a minimum coloring in polynomial time.

## Depends on

- [Theta body](../../../GraphTheory/graph-invariants-and-labelings/theta-function-of-a-graph/th.md)
- [Lovász's sandwich theorem](../../../GraphTheory/graph-invariants-and-labelings/theta-function-of-a-graph/sandwich.md)
- [Theta equals the independence number on perfect graphs](../../../GraphTheory/graph-invariants-and-labelings/theta-function-of-a-graph/lovasz-theta-eq-indep-num-of-is-perfect.md)
- [Semidefinite programming duality under Slater's condition](sdp-duality-and-slater-qualification.md)

## Proof depends on

- [Lovász's sandwich theorem](../../../GraphTheory/graph-invariants-and-labelings/theta-function-of-a-graph/sandwich.md)
- [Theta is the maximum of the coordinate sum over the theta body](../../../GraphTheory/graph-invariants-and-labelings/theta-function-of-a-graph/lovasz-theta-eq-s-sup-th.md)
- [Theta equals the independence number on perfect graphs](../../../GraphTheory/graph-invariants-and-labelings/theta-function-of-a-graph/lovasz-theta-eq-indep-num-of-is-perfect.md)
- [Semidefinite programming duality under Slater's condition](sdp-duality-and-slater-qualification.md)
- [The ellipsoid method finds a point](../../../Analysis/convex-analysis-and-variations/convex-optimization-algorithms/ellipsoid-method/ellipsoid-run-finds-point.md)

## Sources

- L. Lovász, "On the Shannon capacity of a graph", *IEEE Transactions on Information Theory* 25(1) (1979), 1–7 (§2–3), <https://doi.org/10.1109/TIT.1979.1055985>
- M. Grötschel, L. Lovász, and A. Schrijver, "The ellipsoid method and its consequences in combinatorial optimization", *Combinatorica* 1(2) (1981), 169–197, §4, <https://doi.org/10.1007/BF02579273>
- M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*, 2nd corrected ed., Algorithms and Combinatorics 2, Springer, 1993, Ch. 9 (§9.3), <https://doi.org/10.1007/978-3-642-78240-4>
