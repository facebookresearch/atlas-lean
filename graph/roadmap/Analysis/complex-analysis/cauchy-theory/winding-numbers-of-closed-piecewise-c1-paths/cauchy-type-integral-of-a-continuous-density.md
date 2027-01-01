# Cauchy-type integral of a continuous density

Let $C$ be an oriented contour with piecewise smooth parametrization $\gamma:[a,b]\to\mathbb C$, regular on its smooth pieces, and write $K=\gamma([a,b])$. Here $a<b$, $\eta:[0,1]\to\mathbb C$ is a continuous path from $x$ to $y$, and $\gamma(t)=\eta((t-a)/(b-a))$, so $K=\eta([0,1])$. Fix a finite subdivision $a=p_0<\cdots<p_n=b$. On each closed piece $[p_k,p_{k+1}]$, $\gamma$ is continuously differentiable and its derivative within that piece is nonzero, including the one-sided derivatives at the endpoints.

Let $g:K\to\mathbb C$ be continuous, where $K$ has the subspace topology. The unnormalized Cauchy-type integral of $g$ is the function $G:\mathbb C\setminus K\to\mathbb C$ defined by

$$
G(z)=\sum_{k=0}^{n-1}\int_{p_k}^{p_{k+1}}
\frac{g(\gamma(t))\,\gamma'_k(t)}{\gamma(t)-z}\,dt,\qquad z\notin K,
$$

where $\gamma'_k(t)$ is the derivative of $\gamma$ within $[p_k,p_{k+1}]$.

The parameter integral is taken over the smooth pieces in order. Neither simplicity nor closedness of the contour is required.

## Expansion

Statement prerequisites:

- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Sources

- George Cain, [*Complex Analysis*](https://cain.math.gatech.edu/winter99/complex.html), online text (copyright 1999, 2001), [chapter 6](https://cain.math.gatech.edu/winter99/ch6.pdf#page=4), definition of $G$ at the beginning of §6.2, printed p. 6.4.
- The same author, [chapter 4](https://cain.math.gatech.edu/winter99/ch4.pdf#page=3), §§4.1–4.2, pp. 4.2–4.3, for the oriented contour and its parameter integral; pp. 4.5–4.6 for a path integrated in pieces.

## Related topics

- [Cauchy-type integrals vanish at infinity](tendsto-curve-integral-div-sub-cocompact.md): a separate conclusion about this integral as the evaluation point tends to infinity.
