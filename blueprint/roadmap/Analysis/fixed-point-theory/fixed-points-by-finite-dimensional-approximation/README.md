# Fixed points by finite-dimensional approximation

How can Brouwer's theorem say anything about a map whose domain is infinite-dimensional? The idea is to approximate the **values of the map**, not to project the whole ambient space onto a linear subspace. A small error in a locally convex space is measured by a neighbourhood of zero. For each neighbourhood one can use a different finite set of points.

Let $C$ be convex in a Hausdorff locally convex real vector space $E$, and suppose the values to be approximated lie in a nonempty compact set $K\subseteq C$. Given a neighbourhood $U$ of zero, choose a continuous seminorm $p$ and $r>0$ with $\{v:p(v)<r\}\subseteq U$. This is possible because finitely many seminorm bounds can be combined by taking the maximum of the rescaled seminorms. Finitely many open $p$-balls of radius $r$ centred at $a_1,\ldots,a_m\in K$ cover $K$. A nearest-centre choice need not be continuous; use weights instead. For $y\in K$, put

$$
 h_i(y)=\max\{0,r-p(y-a_i)\},\qquad
 w_i(y)=\frac{h_i(y)}{\sum_{j=1}^m h_j(y)},\qquad
 P(y)=\sum_{i=1}^m w_i(y)a_i.
$$

The cover makes the denominator positive. Hence $P$ is continuous and takes values in the polytope $Q=\operatorname{conv}\{a_1,\ldots,a_m\}\subseteq C$. Only centres within $p$-distance $r$ receive positive weight, so

$$p(P(y)-y)\leq\sum_i w_i(y)p(a_i-y)<r.$$

For a continuous $f:C\to C$ with $f(C)\subseteq K$, the composite $P\circ f$ is thus a continuous approximation to $f$, with range in $Q$ and error in $U$ everywhere. It need not be linear, and $P$ need not be a retraction. On $Q$, the composite is a **self-map**: this is where [finite-dimensional Brouwer](../../../Topology/algebraic-topology/fixed-points-antipodal-maps/brouwer-fixed-point-theorem/README.md) applies. Its fixed point is an approximate fixed point of $f$, not necessarily an exact one.

- [Schauder–Tychonoff fixed-point theorem](schauder-tychonoff.md): on a compact convex domain, approximate fixed points in every neighbourhood of zero give an exact fixed point.
- [Schauder's compact-image fixed-point theorem](schauder-compact-image.md): on a closed convex domain in a Banach space, relative compactness of the image supplies an invariant compact convex domain.

## Sources

- S. Cobzaș, [“Fixed point theorems in locally convex spaces—the Schauder mapping method”](https://doi.org/10.1155/FPTA/2006/57950), *Fixed Point Theory and Applications* (2006), Article 57950, Proposition 1.1(c), Corollary 1.2, Lemma 2.1 and Theorem 2.3.
- The [Tau Ceti transfer-operator roadmap, §3.1](https://github.com/TauCetiProject/TauCetiRoadmap/tree/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/ProbabilisticAndMetricNumberTheoryPartII) describes finite-dimensional approximation as a route to the Schauder–Tychonoff theorem.
