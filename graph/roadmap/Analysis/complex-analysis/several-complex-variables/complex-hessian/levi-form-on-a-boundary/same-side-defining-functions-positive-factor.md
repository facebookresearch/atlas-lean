# Same-side defining functions differ by a positive smooth factor

**Lemma (Lebl, §2.2, Exercise 2.2.2(a), p. 56, and the hint to Exercise 2.2.4, p. 59).** Let $U\subseteq\mathbb C^n$ be open with smooth boundary, and let $p\in\partial U$. Suppose $r$ and $\widetilde r$ are smooth real defining functions for $\partial U$ near $p$: each has zero set $\partial U$ locally and nonzero differential at $p$. If both are negative on $U$ near $p$, then there is a smooth real function $g>0$ on a neighborhood of $p$ such that $\widetilde r=gr$ there.

## Depends on

- [Is Local Defining Function](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md)

## Proof

Since $dr(p)\ne 0$, choose local real coordinates $(x,s)$ centered at $p$ with $s=r$. Write $F(x,s)$ for $\widetilde r$ in these coordinates. The functions have the same zero set, so $F(x,0)=0$. On a product neighborhood of the origin, the fundamental theorem of calculus gives

$$
F(x,s)=sG(x,s),\qquad G(x,s)=\int_0^1 \frac{\partial F}{\partial s}(x,ts)\,dt.
$$

The integral defines a smooth function. In the original coordinates this gives $\widetilde r=gr$. Differentiating at $p$, where $r(p)=0$, gives $d\widetilde r(p)=g(p)\,dr(p)$, so $g(p)\ne 0$. At nearby points of $U$, the quotient $g=\widetilde r/r$ is positive. Such points approach $p$, so continuity gives $g(p)\ge 0$. It follows that $g(p)>0$, and shrinking the neighborhood makes $g$ positive throughout it.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*, v4.5, §2.2](https://www.jirka.org/scv/scv.pdf#page=56): Definition 2.2.1, p. 54, for the local defining functions; Exercise 2.2.2(a) and its hint, p. 56, for smooth factorization; and the hint to Exercise 2.2.4, p. 59, for positivity when the functions define the same side.
