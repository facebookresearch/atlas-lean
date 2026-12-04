# Schauder–Tychonoff fixed-point theorem

Let $L$ be a Hausdorff locally convex real topological vector space, let $K \subset L$ be nonempty, compact and convex, and let $f : K \to K$ be continuous. Then $f$ has a fixed point.

*Proof.* Write $\mathcal{U}$ for the family of convex, balanced, open neighbourhoods of $0$ in $L$; since $L$ is locally convex, every neighbourhood of $0$ contains a member of $\mathcal{U}$.

*Step 1: the gauge of $U \in \mathcal{U}$.* For $U \in \mathcal{U}$ let $p_U(x) = \inf\{t > 0 : x \in tU\}$, which is finite because $U$ is absorbing.

- *Subadditivity.* If $s, t > 0$, $x \in sU$ and $y \in tU$, then by convexity

    $$x + y = (s + t)\Bigl(\frac{s}{s+t}\cdot\frac xs + \frac{t}{s+t}\cdot\frac yt\Bigr) \in (s + t)U,$$

    so $p_U(x + y) \le p_U(x) + p_U(y)$. Since $U$ is balanced, $p_U(-x) = p_U(x)$.

- *Continuity.* Hence $|p_U(x) - p_U(y)| \le p_U(x - y)$, and $p_U \le \varepsilon$ on the neighbourhood $\varepsilon U$ of $0$. So $p_U$ is continuous.
- *Unit ball.* $U = \{p_U < 1\}$. If $p_U(x) < 1$, then $x \in tU \subset U$ for some $t < 1$, because $U$ is balanced. Conversely, if $x \in U$, openness gives $(1 + \eta)x \in U$ for some $\eta > 0$, so $p_U(x) \le 1/(1 + \eta) < 1$.

*Step 2: approximate fixed points.* Fix $U \in \mathcal{U}$. By compactness, $K \subset \bigcup_{i=1}^n(x_i + U)$ for some $x_1, \dots, x_n \in K$.

- *Weights.* Put $\varphi_i(x) = \max\{0, 1 - p_U(x - x_i)\}$, which is continuous by step 1. For $x \in K$, $\varphi_i(x) > 0$ exactly when $x - x_i \in U$, and $\sum_i\varphi_i(x) > 0$ because some $x - x_i \in U$. So $w(x) = (\varphi_i(x)/\sum_k\varphi_k(x))_i$ is a continuous map from $K$ to the simplex $\Delta_n$ of probability vectors on $\{1, \dots, n\}$, by the [continuity criterion for maps into a simplex](../../../Topology/algebraic-topology/fixed-points-antipodal-maps/brouwer-fixed-point-theorem/continuous-of-continuous-weights.md).
- *A self-map of the simplex.* For $\lambda \in \Delta_n$ put $x_\lambda = \sum_i\lambda_ix_i$, which lies in $K$ by convexity and depends continuously on $\lambda$ because the vector operations are continuous. Then $g(\lambda) = w(f(x_\lambda))$ is a continuous self-map of $\Delta_n$.
- *Brouwer.* By [Brouwer's fixed-point theorem for simplices with any finite vertex set](../../../Topology/algebraic-topology/fixed-points-antipodal-maps/brouwer-fixed-point-theorem/exists-fixed-point-of-finite.md), there is $\lambda^*$ with $g(\lambda^*) = \lambda^*$. Put $y_U = x_{\lambda^*} \in K$ and $z = f(y_U)$, so $w(z) = \lambda^*$ and $y_U = \sum_iw_i(z)x_i$.
- *The estimate.* Hence $f(y_U) - y_U = \sum_iw_i(z)(z - x_i)$. Every $i$ with $w_i(z) > 0$ has $z - x_i \in U$, so $f(y_U) - y_U$ is a convex combination of points of $U$, and lies in $U$.

*Step 3: a fixed point.* For $U \in \mathcal{U}$ let $F_U = \{x \in K : f(x) - x \in \bar U\}$.

- *The sets $F_U$.* Each $F_U$ is closed in $K$ because $x \mapsto f(x) - x$ is continuous, and nonempty by step 2.
- *Finite intersections.* For $U_1, \dots, U_m \in \mathcal{U}$, the intersection $U' = U_1 \cap \dots \cap U_m$ is again in $\mathcal{U}$, and $F_{U'} \subset F_{U_k}$ for each $k$. So $F_{U_1} \cap \dots \cap F_{U_m}$ contains $F_{U'} \ne \emptyset$.
- *Compactness.* By compactness of $K$ there is $y \in \bigcap_{U \in \mathcal{U}}F_U$.
- *Hausdorff separation.* Suppose $f(y) \ne y$. Since $L$ is Hausdorff, there is an open neighbourhood $W$ of $0$ with $f(y) - y \notin W$. By continuity of addition and local convexity, there is $V \in \mathcal{U}$ with $V + V \subset W$. Then $\bar V \subset V + V$: if $a \in \bar V$, then $a - V$ is a neighbourhood of $a$, so it meets $V$ at some $b$, and $a = b + (a - b) \in V + V$. So $f(y) - y \in \bar V \subset W$, a contradiction. Hence $f(y) = y$. $\square$

The theorem is classical (J. Schauder, 1930, in normed spaces; A. Tychonoff, 1935, in locally convex spaces). The proof here is this page's own, reducing to the finite simplex form of Brouwer's theorem through Schauder's projection. It is applied in the existence proof of J. Miao, "Competitive equilibria of economies with a continuum of consumers and aggregate shocks", where $K$ is a compact convex set of sequences of probability measures.

## Depends on

None.

## Proof depends on

- [Brouwer's fixed-point theorem for simplices with any finite vertex set](../../../Topology/algebraic-topology/fixed-points-antipodal-maps/brouwer-fixed-point-theorem/exists-fixed-point-of-finite.md)
- [Continuity criterion for maps into a simplex](../../../Topology/algebraic-topology/fixed-points-antipodal-maps/brouwer-fixed-point-theorem/continuous-of-continuous-weights.md)

## Sources

- J. Yu, N.-F. Wang and Z. Yang, "Equivalence results between Nash equilibrium theorem and some fixed point theorems", *Fixed Point Theory and Applications* 2016:69, <https://doi.org/10.1186/s13663-016-0562-z>, Theorem 4.2 (p.10), stated for a compact convex subset of a locally convex Hausdorff topological vector space. This page states the case of a real space and a nonempty set.
- Application: J. Miao, "Competitive equilibria of economies with a continuum of consumers and aggregate shocks", *Journal of Economic Theory* 128(1):274–298, 2006, <https://doi.org/10.1016/j.jet.2005.01.005>; read from the author's March 2003 working paper version, Section 3.3 and the proof of Theorem 1 (WP pp.13–14 and 26), where the theorem is applied.
