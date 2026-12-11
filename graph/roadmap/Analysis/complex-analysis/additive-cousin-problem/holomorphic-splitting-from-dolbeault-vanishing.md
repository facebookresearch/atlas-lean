# Vanishing first Dolbeault cohomology solves the additive Cousin problem

Let $U\subseteq\mathbb C^n$ be a domain. Suppose $H^{0,1}_{\bar\partial}(U)=0$, so that each smooth $\bar\partial$-closed $(0,1)$-form on $U$ is $\bar\partial$ of a globally defined smooth function. Then all holomorphic additive Cousin data on every open cover of $U$ have holomorphic solutions on the same cover.

## Depends on

- [Additive Cousin data and their solutions](additive-difference-data.md)
- [Dolbeault complex and cohomology](../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md)

## Proof depends on

- [Cont Diff On of differentiable On of is Open](../several-complex-variables/holomorphic-functions-of-several-variables-are-a/cont-diff-on-of-differentiable-on-of-is.md): the holomorphic differences are also smooth.
- [Smooth additive Cousin data split on every open set](smooth-splitting.md): first choose smooth $a_i$. On overlaps, $\bar\partial a_i-\bar\partial a_j=\bar\partial h_{ij}=0$. Hence the local forms give one closed form on $U$ since $\bar\partial^2=0$.
- [Bar Deriv Along eq zero of differentiable At](../several-complex-variables/wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-eq-zero-of-differentiabl.md): holomorphy makes all the barred derivatives of each difference vanish.
- [Cauchy–Riemann criterion for complex differentiability](../several-complex-variables/hartogs-extension-theorem/differentiable-at-of-bar-deriv-eq-zero.md): choose a global $b$ with $\bar\partial b=\bar\partial a_i$ on every $U_i$. The coordinate tests for $a_i-b$ give a complex-linear real differential on the whole coordinate basis; thus $a_i-b$ is holomorphic, and subtracting the same $b$ preserves all differences.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §4.6, Theorem 4.6.5, pp. 153–154. This is the stated implication; the reverse implication is Exercise 4.6.2, p. 154.
