# The logarithmic increment along a path avoiding a point

Let $\gamma:[a,b]\to\mathbb C$ be continuous and let $p$ lie outside its image. Choose any argument $\theta_0$ of $\gamma(a)-p$. There is a unique continuous $\theta:[a,b]\to\mathbb R$ with $\theta(a)=\theta_0$ and

$$\gamma(t)-p=|\gamma(t)-p|\exp(i\theta(t))\qquad(a\leq t\leq b).$$

If $\gamma$ is also piecewise $C^1$ in the path convention below, then

$$\int_\gamma \frac{dz}{z-p}=\log|\gamma(b)-p|-\log|\gamma(a)-p|+i\bigl(\theta(b)-\theta(a)\bigr).$$

The real logarithms act on positive endpoint distances; the angular increment uses the continuous choice along the path, not a subtraction of principal arguments.

## Depends on

- [Path in a topological space](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): only continuity is needed for existence and uniqueness of the angle; the endpoint values of the path need not agree.
- [Argument of a complex number](argument-of-a-complex-number.md): the prescribed initial angle may be any argument, not just the principal one.
- [Real logarithm](../real-logarithm/log.md): the real part of a logarithm along the path is the logarithm of the distance from the omitted point.
- [Complex integral along a piecewise smooth path](../../../../complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/integral-on-a-piecewise-smooth-plane-path.md): the contour integral is the sum of the parameter integrals of $\gamma'(t)/(\gamma(t)-p)$ over the $C^1$ pieces. Lebl's convention also requires nonzero velocity on each piece, including the one-sided endpoint velocities, so his piecewise $C^1$ paths are a special case of that page's paths.

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../principal-logarithm-holomorphic.md): each point of the path lies in a disc on which a rotated determination of the logarithm about the omitted point is available. Subdivide the compact parameter interval so that each piece stays in one such disc.
- [Branch values and the principal logarithm](branch-values-and-the-principal-logarithm.md): adjust the imaginary constants by multiples of $2\pi$ to obtain the prescribed initial angle and to match the successive branches at the subdivision points. Their imaginary parts give a continuous argument. The difference of two candidate arguments, divided by $2\pi$, is continuous and integer-valued on the interval, hence is fixed by its initial value.
- [Derivative of a logarithm branch](derivative-of-a-logarithm-branch.md): each chosen logarithm of $z-p$ is a local primitive of $1/(z-p)$.
- [Fundamental theorem of contour integration](../../../../complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): refine the branch subdivision by the differentiability subdivision and apply the endpoint formula on each piece. The matching local logarithms cancel at internal endpoints, leaving the real and imaginary increments displayed above.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=110), v1.10 (November 5, 2026), §4.5, Lemma 4.5.3 and proof, printed p. 110. For the path and integral conventions see [Definitions 3.1.1 and 3.1.3, pp. 52–53](https://www.jirka.org/ca/ca.pdf#page=52).
- Pinned Mathlib: [Lebesgue-number subdivision input](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Lemmas.lean#L120-L124) and [equal exponential values differ by an integral multiple of the period](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Log.lean#L192-L195).
