# Zero-divisor cup-length lower bound for topological complexity

For any field $\mathbb{F}$, if the kernel of the cohomology cup product $\smile : H^*(X; \mathbb{F})^{\otimes 2} \to H^*(X; \mathbb{F})$ contains $m$ classes with nonzero product in $H^*(X \times X; \mathbb{F})$, then Farber's unreduced topological complexity satisfies $\mathrm{TC}(X) \ge m + 1$.

Let $X$ be a path-connected space with finitely generated cohomology over a field $\mathbb{F}$, so the Künneth isomorphism identifies $H^*(X \times X; \mathbb{F})$ with the graded tensor-product algebra $H^*(X; \mathbb{F}) \otimes_{\mathbb{F}} H^*(X; \mathbb{F})$, whose multiplication obeys the Koszul graded sign rule

$$
(a \otimes b)(c \otimes d) = (-1)^{\deg(b)\deg(c)} (a \smile c) \otimes (b \smile d).
$$

Under this identification, the pullback along the diagonal $\Delta : X \to X \times X$ is the cup product

$$
\smile : H^*(X; \mathbb{F}) \otimes_{\mathbb{F}} H^*(X; \mathbb{F}) \to H^*(X; \mathbb{F}).
$$

Elements of $\ker(\smile)$ are called **zero-divisors** of $H^*(X; \mathbb{F})$, and the **zero-divisor cup-length** $\operatorname{zcl}_{\mathbb{F}}(X)$ is the largest integer $m \ge 0$ such that there exist $u_1, \dots, u_m \in \ker(\smile)$ whose product $u_1 u_2 \cdots u_m \in H^*(X \times X; \mathbb{F})$ is nonzero.

**Theorem (Farber, 2003).** For every field $\mathbb{F}$ and path-connected space $X$ with finitely generated cohomology over $\mathbb{F}$,

$$
\mathrm{TC}(X) \ge \operatorname{zcl}_{\mathbb{F}}(X) + 1.
$$

**Proof.** Suppose $\mathrm{TC}(X) = k < \infty$, and let $U_1, \dots, U_k$ be an open cover of $X \times X$ admitting continuous sections $s_i : U_i \to PX$. For each $i$, the homotopy $H_i((a, b), t) = (a, s_i(a, b)(1 - t))$ deforms the inclusion $U_i \hookrightarrow X \times X$ into the diagonal $\Delta(X) \subset X \times X$. Hence the restriction homomorphism $H^*(X \times X; \mathbb{F}) \to H^*(U_i; \mathbb{F})$ factors through $\Delta^* = \smile$, so every zero-divisor $u_i \in \ker(\smile)$ maps to $0$ in $H^*(U_i; \mathbb{F})$. By exactness of the pair $(X \times X, U_i)$, each $u_i$ lifts to a relative class $\tilde u_i \in H^*(X \times X, U_i; \mathbb{F})$. For any $k$ zero-divisors $u_1, \dots, u_k$, their relative cup product $\tilde u_1 \smile \dots \smile \tilde u_k$ lies in $H^*(X \times X, X \times X; \mathbb{F}) = 0$ (since $\bigcup_{i=1}^k U_i = X \times X$), so $u_1 \cdots u_k = 0$ in $H^*(X \times X; \mathbb{F})$. Thus $\operatorname{zcl}_{\mathbb{F}}(X) \le k - 1$, giving $\mathrm{TC}(X) \ge \operatorname{zcl}_{\mathbb{F}}(X) + 1$.

## Depends on

- [Farber's topological complexity of a configuration space](farber-topological-complexity.md)
- [The cup product in singular cohomology](../../../../Topology/algebraic-topology/homology-cohomology/singular-cohomology-and-cup-products/cup-product.md)
- [Graded commutativity of the cup product](../../../../Topology/algebraic-topology/homology-cohomology/singular-cohomology-and-cup-products/cup-product-graded-commutativity.md)

## Proof depends on

- [Farber's topological complexity of a configuration space](farber-topological-complexity.md)
- [The cup product in singular cohomology](../../../../Topology/algebraic-topology/homology-cohomology/singular-cohomology-and-cup-products/cup-product.md)
- [Graded commutativity of the cup product](../../../../Topology/algebraic-topology/homology-cohomology/singular-cohomology-and-cup-products/cup-product-graded-commutativity.md)

## Sources

- M. Farber, *Topological Complexity of Motion Planning*, Discrete & Computational Geometry 29(2) (2003), 211–221, [doi:10.1007/s00454-002-0760-9](https://doi.org/10.1007/s00454-002-0760-9), cohomological zero-divisor cup-length lower bound.
- M. Farber, *Invitation to Topological Robotics*, Zurich Lectures in Advanced Mathematics, European Mathematical Society, 2008, [doi:10.4171/054](https://doi.org/10.4171/054), zero-divisor cup-length lower bound for topological complexity.
