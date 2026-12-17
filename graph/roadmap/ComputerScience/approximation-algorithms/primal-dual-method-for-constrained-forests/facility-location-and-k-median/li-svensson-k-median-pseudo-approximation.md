# Li–Svensson k-median via pseudo-approximation

Li and Svensson showed that a $k$-median algorithm opening $k + O(1)$ facilities with cost at most $\alpha$ times the optimum can be turned into an $(\alpha+\varepsilon)$-approximation that opens only $k$ facilities, and gave such a pseudo-approximation with $\alpha = 1 + \sqrt{3} + \varepsilon$.

**Theorem (Li and Svensson, 2016).** A *$k$-median instance* $I = (k, F, C, d)$ consists of a finite nonempty set $F$ of facilities, a finite set $C$ of clients, a metric $d$ on $F \cup C$ with rational values, and an integer $k$ with $1 \le k \le |F|$. For $S \subseteq F$ nonempty put $\operatorname{cost}_I(S) = \sum_{j \in C} \min_{i \in S} d(j, i)$, and let $\mathrm{OPT}_I$ be the minimum of $\operatorname{cost}_I(S)$ over nonempty $S \subseteq F$ with $|S| \le k$. Let $n = |F \cup C|$ and let $L$ be the encoding length of $I$.

(1) Let $c \ge 0$ be an integer, $\alpha \ge 1$ a real number, and $A$ an algorithm that on every instance $I$ outputs a nonempty $S \subseteq F$ with $|S| \le k + c$ and $\operatorname{cost}_I(S) \le \alpha \cdot \mathrm{OPT}_I$. Then for every $\varepsilon > 0$ there is an algorithm that, using $A$ as a subroutine, outputs on every instance $I$ a nonempty $S \subseteq F$ with $|S| \le k$ and $\operatorname{cost}_I(S) \le (\alpha + \varepsilon)\,\mathrm{OPT}_I$, in time $n^{O(c/\varepsilon)}$ times the running time of $A$ (the constant in the exponent is absolute).

(2) For every $\varepsilon > 0$ there is a polynomial-time algorithm that on every instance outputs a nonempty $S \subseteq F$ with $|S| \le k + O(1/\varepsilon)$ and $\operatorname{cost}_I(S) \le (1 + \sqrt{3} + \varepsilon)\,\mathrm{OPT}_I$, where the implied constant does not depend on $I$.

(3) Consequently, for every $\varepsilon > 0$ there is a deterministic algorithm that on every instance outputs a nonempty $S \subseteq F$ with $|S| \le k$ and

$$
\operatorname{cost}_I(S) \le \bigl(1 + \sqrt{3} + \varepsilon\bigr)\,\mathrm{OPT}_I ,
$$

in time $L^{O(1/\varepsilon^{2})}$, which is polynomial for each fixed $\varepsilon$; here $1 + \sqrt{3} \approx 2.732$.

## Expansion

Part (1) is a structural reduction. Call an instance *sparse* when no small ball around a facility of an optimal solution contains clients contributing a large share of the optimal cost. By guessing $O(c/\varepsilon)$ "dense" facilities of an optimal solution and the radii of their balls, one reduces to a sparse sub-instance; on sparse instances, a solution with $k + c$ facilities can be pruned to $k$ facilities at the price of an additive $\varepsilon \cdot \mathrm{OPT}$, because each removed facility serves only a small fraction of the cost and its clients can be reassigned cheaply by the triangle inequality. Part (2) solves the standard LP relaxation, converts its solution (losing a factor $2$, following Jain and Vazirani) into a *bi-point solution*, a convex combination $aF_1 + bF_2$ of two integral solutions with $|F_1| \le k \le |F_2|$, and rounds the bi-point solution by grouping $F_2$ into stars around their nearest facilities of $F_1$ and opening facilities by a dependent randomized rounding (derandomized by conditional expectations), opening $O(1/\varepsilon)$ extra facilities to handle stars of different sizes. Combining the two parts with $c = O(1/\varepsilon)$ gives (3).

A formalization needs the $k$-median LP and its bi-point decomposition, the star rounding with its $(1+\sqrt{3})/2$ analysis relative to the bi-point cost, the sparsification lemma and the pruning argument for sparse instances.

Key unstated prerequisites needed before this node is ready for formalization:

- The $k$-median LP relaxation and the Jain–Vazirani reduction from a fractional solution to a bi-point solution of cost at most $2\,\mathrm{OPT}$.
- Star rounding of a bi-point solution: opening at most $k + O(1/\varepsilon)$ facilities with cost at most $\bigl((1+\sqrt{3})/2 + \varepsilon\bigr)$ times the bi-point cost.
- Sparse instances: definition via balls around optimal facilities, and the reduction of a general instance to polynomially many sparse sub-instances by guessing $O(c/\varepsilon)$ dense facilities.
- Pruning lemma: on a sparse instance, a solution with $k + c$ facilities can be reduced to $k$ facilities while increasing the cost by at most $\varepsilon \cdot \mathrm{OPT}$.

## Depends on

None.

## Proof depends on

- [Approximation algorithms and approximation ratios](../../approximation-algorithms-and-approximation-ratios.md)
- [Integrality gaps of linear programming relaxations](../../lp-based-approximation/integrality-gaps-of-linear-programming.md)
- [Linear programs are solvable in polynomial time](../../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/linear-programs-are-solvable-in-polynomial-time.md)
- [Jain–Vazirani primal-dual facility location and k-median](jain-vazirani-facility-location-k-median.md)

## Sources

- S. Li and O. Svensson, "Approximating $k$-median via pseudo-approximation", SIAM Journal on Computing 45(2) (2016), 530–547, [https://doi.org/10.1137/130938645](https://doi.org/10.1137/130938645) (main results as stated in the abstract and in Section 1.1: the reduction with running time $n^{O(c/\varepsilon)}$ times that of the pseudo-approximation, the pseudo-approximation opening $k + O(1/\varepsilon)$ facilities, and the $(1+\sqrt{3}+\varepsilon)$-approximation in time $n^{O(1/\varepsilon^{2})}$).
