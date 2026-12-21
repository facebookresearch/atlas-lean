# Local straightening at a nonzero vector

Suppose $M\subseteq\mathbb R^n$ is open, $f:M\to\mathbb R^n$ is $C^k$ with $k\ge1$, and $f(p)\ne0$. There is a neighborhood of $p$ with a $C^k$ coordinate change $y=\varphi(x)$ onto an open neighborhood of zero, with $C^k$ inverse, for which

$$
D\varphi(x)f(x)=e_1.
$$

Thus in these coordinates the autonomous equation $\dot x=f(x)$ becomes $\dot y=(1,0,\ldots,0)$ with the original time variable. The coordinate change is local to the nonzero point.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Local flow](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-and-flows/exists-mem-nhds-ioo-prod-subset-maximal.md)
- [Smooth dependence on initial data](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/cont-diff-on-solutions.md)
- [Jacobian of the flow parameter map at the base point](jacobian-of-the-flow-parameter-map.md)
- [Time direction of the flow parameter map](time-direction-of-the-flow-parameter-map.md)
- [Inverse function theorem](../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md): apply it to the map from time and initial hyperplane coordinates, and use its inverse as the straightening chart.
- [Chain rule for Jacobian matrices](../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)

## Expansion

Attach the initial translation and invertible linear coordinate change taking the nonzero vector at the base point to $e_1$, as used in Lemma 6.2, p. 190.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=201), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §6.2, Lemma 6.2, pp. 190–191, (6.12), using local-flow smoothness in Theorem 6.1, pp. 189–190.
