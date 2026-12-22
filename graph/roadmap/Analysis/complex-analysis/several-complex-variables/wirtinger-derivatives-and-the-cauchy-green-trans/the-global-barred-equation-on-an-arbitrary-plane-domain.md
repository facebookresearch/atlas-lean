# The global barred equation on a plane domain

Let $U\subseteq\mathbb C$ be a domain and let $g:U\to\mathbb C$ be smooth in the real variables $x,y$, where $z=x+iy$. There is a smooth complex-valued function $u$ on all of $U$ satisfying

$$\frac{\partial u}{\partial\bar z}=\frac12\left(\frac{\partial u}{\partial x}+i\frac{\partial u}{\partial y}\right)=g.$$

Equivalently, $H^{0,1}_{\bar\partial}(U)=0$: every smooth form $g\,d\bar z$ is closed in complex dimension one, and the equation says it is exact. Neither compact support of $g$ nor a smooth boundary of $U$ is required.

## Depends on

- [Is Plane Domain](../../geometric-function-theory/univalent-functions/hayman-problem694-source-formulation/is-plane-domain.md): the given open set is connected; it need not be a disc or simply connected.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the coefficient and the solution are smooth over the real scalars on the domain, not necessarily up to its boundary.
- [The Wirtinger derivative with respect to z̄](../hartogs-extension-theorem/bar-deriv.md): the operator here is the barred Wirtinger derivative in one complex variable.
- [Dolbeault complex and cohomology](../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md): there are no $(0,2)$-forms in one complex dimension. Thus $H^{0,1}$ is the space of smooth $(0,1)$-forms modulo barred differentials of smooth functions.

## Proof depends on

- [Compact exhaustion preserving complementary components](../../cauchy-theory/meromorphic-functions-on-the-riemann-sphere/runge-exhaustions/exhaustion-preserving-complement-components.md): Lebl, *Guide to Cultivating Complex Analysis*, version 1.10, Lemma 9.2.5, p. 213, gives the exhaustion to which Runge approximation applies.
- [A bounded-domain area integral solves the scalar barred equation in the interior](dolbeault-exactness-on-product-discs/area-primitive-on-a-bounded-open-set.md): Lebl's Lemma 4.4.6 (p. 141), which solves the equation near each compact set of the exhaustion.
- [Runge’s theorem with prescribed pole locations](../../cauchy-theory/meromorphic-functions-on-the-riemann-sphere/rational-approximation-with-prescribed-poles/runge-approximation-with-prescribed-poles.md): applied on each compact set of the exhaustion with poles outside $U$ (Lebl states it as Theorem B.30, p. 213).

## Expansion

Lebl poses the global proof as an exercise in Exercise 4.4.19 (p. 145). Still missing: assembling one global solution from the local solutions by successive holomorphic corrections.

## Related topics

- [The `∂̄`-equation on a disc](../../cauchy-theory/cauchy-green-transform-and-the-d-bar-equation/exists-cont-diff-bar-deriv-eq-on-ball.md): this local result solves the equation on a smaller disc; it does not by itself produce a solution on an arbitrary domain.
- [Solving the ∂̄-equation for compactly supported C¹ data](../hartogs-extension-theorem/exists-differentiable-bar-deriv-eq-of-ha.md): this whole-plane result assumes compactly supported, continuously differentiable data and gives a real-differentiable solution.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=141), v4.5 (December 9, 2026), §4.4, prose following Lemma 4.4.6, printed p. 141. The vanishing and scalar formulation are stated there; its proof is posed as an exercise in [Exercise 4.4.19, p. 145](https://www.jirka.org/scv/scv.pdf#page=145). For smooth forms and bidegrees see [Definition 4.4.1, p. 138](https://www.jirka.org/scv/scv.pdf#page=138).
