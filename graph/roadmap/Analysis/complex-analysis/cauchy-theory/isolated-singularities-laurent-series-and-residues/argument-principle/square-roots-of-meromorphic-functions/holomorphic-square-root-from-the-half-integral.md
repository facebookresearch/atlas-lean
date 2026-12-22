# The half-integral defines a holomorphic square root away from zeros and poles

Let $D\subseteq\mathbb C$ be a simply connected domain. Let $f$ be meromorphic on $D$ (holomorphic except for isolated poles), not identically zero, with all zeros and poles of even order. Write $U$ for $D$ with those zeros and poles removed. Choose $z_0\in U$ and $c_0\in\mathbb C$ with $\exp(2c_0)=f(z_0)$.

For $z\in U$, let $g(z)$ be the common value

$$
g(z)=\exp\!\left(c_0+\frac12\int_\gamma\frac{f'(\zeta)}{f(\zeta)}\,d\zeta\right)
$$

over piecewise $C^1$ paths $\gamma$ in $U$ from $z_0$ to $z$. The claim attributed to Wilkins (not read; unverified) is that $g$ is holomorphic on $U$ and $g(z)^2=f(z)$ for every $z\in U$.

## Depends on

- [Plane domain](../../../../geometric-function-theory/univalent-functions/hayman-problem694-source-formulation/is-plane-domain.md)
- [Simply connected space](../../../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Meromorphic function on a region](../../isolated-singularities/meromorphic-function-on-a-region.md)
- [Multiplicity of a root of $f=w$](../../../../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md): take $w=0$.
- [Multiplicity of a pole](../../../../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/pole-mult.md)
- [Path independence of the exponential of a half-integral](path-independence-of-the-half-integral-exponential.md): the paths exist and the value defining $g$ is single-valued. Paths may have zero velocity; the contour integral sums the oriented parameter integrals over the smooth pieces.
- [Logarithmic derivative of a complex function](../complex-logarithmic-derivative.md)
- [Complex exponential in real coordinates](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)
- [Holomorphic function](../../../cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Holomorphic functions are infinitely differentiable](../../../cauchy-integral-theorem-and-formula/holomorphic-is-infinitely-differentiable.md): $f'$ is holomorphic on $U$, where $f$ never vanishes.
- [A holomorphic function on an open disc has a primitive](primitive-on-an-open-disc.md): on a disc centred at $a\in U$ and contained in $U$, choose $P$ with $P'=f'/f$.
- [Concatenation of piecewise $C^1$ paths](../../../winding-numbers-of-closed-piecewise-c1-paths/trans.md): append the straight segment from $a$ to a point $z$ of the disc to a fixed path from $z_0$ to $a$.
- [Fundamental theorem of contour integration](../../../contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): the final segment contributes $P(z)-P(a)$ to the integral.
- [Addition law for the complex exponential](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md): thus $g(z)=g(a)\exp((P(z)-P(a))/2)$ on the disc.
- [The complex exponential is its own derivative](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md) and [the chain rule](../../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): this local expression is holomorphic with $g'=gf'/(2f)$.
- [Product rule for holomorphic functions](../../../../../calculus-in-normed-spaces/frechet-derivatives/product-rule-holomorphic.md): $2gg'f-g^2 f'=0$, so $(g^2/f)'=0$.
- [A function with zero derivative on a region is constant](../../../cauchy-riemann-equations/zero-derivative-on-region-is-constant.md): the paths from $z_0$ give connectedness of $U$. The constant path gives $g(z_0)^2=\exp(2c_0)=f(z_0)$, fixing the quotient at $1$.

## Sources

- David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, [§9.5, proof of Theorem 9.14, pp. 101–103](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S9_0708.pdf#page=16) (not read; unverified).
