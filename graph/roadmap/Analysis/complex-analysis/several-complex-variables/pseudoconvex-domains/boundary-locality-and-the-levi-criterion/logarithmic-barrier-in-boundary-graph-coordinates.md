# A logarithmic plurisubharmonic barrier in boundary graph coordinates

Suppose $U\subset\mathbb C^n$ has smooth Levi-pseudoconvex boundary near $p$. Thus for a defining function negative in $U$ its complex Hessian is nonnegative on the complex tangent space at each nearby boundary point. Translate $p$ to zero and choose the unitary graph coordinates of the boundary. Use the defining function

$$ r(z)=\varphi(z',\overline{z'},\operatorname{Re}z_n)-\operatorname{Im}z_n,\qquad U=\{r<0\}\quad\text{locally}.$$

Then for a sufficiently large constant $A>0$, the function $-\log(-r(z))+A\|z\|^2$ is plurisubharmonic on the part of $U$ in a neighborhood of zero. It tends to $+\infty$ on approach from inside to the actual boundary there. This assertion concerns this graph defining function and does not assert blow-up at the edge of an auxiliary coordinate ball.

## Depends on

- [Is Local Defining Function](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md)
- [Complex Hessian](../../complex-hessian/complex-hessian.md): the linked matrix places the holomorphic derivative in the row; its transpose has the barred-row convention used here.
- [Is Semipositive Hessian](../../../../../AlgebraicGeometry/arakelov-geometry/adelic-metrics-and-heights/model-metrics-and-local-chern-currents/hermitian-local-chern-models/is-semipositive-hessian.md)
- [Is Plurisubharmonic](../../../../../AlgebraicGeometry/arakelov-geometry/adelic-metrics-and-heights/model-metrics-and-local-chern-currents/hermitian-local-chern-models/is-plurisubharmonic.md): the smooth barrier is tested by the submean inequality on affine complex lines.
- [Real logarithm](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Leibniz rule for Wirtinger derivatives](../../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-fun-mul.md): differentiate the logarithm in the displayed graph coordinates. The barrier Hessian on $c$ is $|\partial r(c)|^2/r^2+H_r(c,c)/|r|+A\|c\|^2$, with $H_r(c,c)=\sum_{j,k}\overline{c_j}r_{\bar z_j z_k}c_k$. The first and second derivatives of $r$ are independent of $\operatorname{Im}z_n$, so tangential semipositivity transfers from the nearby boundary point with the same graph coordinates.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): decompose $c$ orthogonally into its component in $\ker\partial r$ and its complex normal component $b$. Nonvanishing of $\partial r$ near zero bounds $\|b\|$ by a constant times $|\partial r(c)|$.
- [Bounded linear operator between normed spaces, and its operator norm](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): the Hessian of $r$ is bounded near zero. Expanding in the tangential and normal parts as in (2.7) bounds $H_r(c,c)$ below by a negative constant times $\|c\|\,|\partial r(c)|$. A sufficiently large $A$ makes the resulting quadratic nonnegative, so the smooth Hessian criterion applies.
- [Tangential Levi semipositivity transfers to interior points in boundary graph coordinates](tangential-levi-semipositivity-transfers-to-interior.md)
- [A complex Hessian lower bound in boundary graph coordinates](complex-hessian-lower-bound-in-boundary-graph-coordinates.md)
- [A semipositive complex Hessian makes a C² function plurisubharmonic](../../complex-hessian/line-tests-for-plurisubharmonicity/semipositive-hessian-implies-plurisubharmonic.md)

## Expansion


The graph-coordinate lemmas give tangential semipositivity at interior points and a uniform lower bound for the complex Hessian of the defining function. The remaining dependency is the proof of the [smooth complex-Hessian criterion](../../complex-hessian/line-tests-for-plurisubharmonicity/semipositive-hessian-implies-plurisubharmonic.md) via the one-variable Laplacian test on affine complex lines (Proposition 2.4.9, §2.4, p. 85).

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=94), version 4.5 (December 9, 2026), §2.5, construction in the proof of Theorem 2.5.8, pp. 96–98, (2.5)–(2.7) and the following Hessian calculation. The smooth Hessian test is Proposition 2.4.9, p. 85. No replacement of the graph defining function by an arbitrary defining function is asserted.
