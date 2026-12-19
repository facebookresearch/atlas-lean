# Cauchy-type integral of a continuous density

Let $C$ be an oriented contour with piecewise smooth parametrization $\gamma:[a,b]\to\mathbb C$, regular on its smooth pieces, and write $K=\gamma([a,b])$. Let $g:K\to\mathbb C$ be continuous. The unnormalized Cauchy-type integral of $g$ is the function off $K$ defined by

$$
G(z)=\int_C\frac{g(s)}{s-z}\,ds
    =\int_a^b\frac{g(\gamma(t))\,\gamma'(t)}{\gamma(t)-z}\,dt,\qquad z\notin K.
$$

The parameter integral is taken over the smooth pieces in order. Neither simplicity nor closedness of the contour is required.

## Depends on

- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the orientation is given by the direction of the parameter.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the real parameter on each smooth piece.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): continuity of the density on the trace.
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md): the trace carries the topology induced from the plane.
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): integrate the parametrized complex-valued function on each piece and add the results.

## Sources

- George Cain, [*Complex Analysis*](https://cain.math.gatech.edu/winter99/complex.html), online text (copyright 1999, 2001), [chapter 6](https://cain.math.gatech.edu/winter99/ch6.pdf#page=4), definition of $G$ at the beginning of §6.2, printed p. 6.4.
- The same author, [chapter 4](https://cain.math.gatech.edu/winter99/ch4.pdf#page=3), §§4.1–4.2, pp. 4.2–4.3, for the oriented contour and its parameter integral; pp. 4.5–4.6 for a path integrated in pieces.

## Related topics

- [Cauchy-type integrals vanish at infinity](tendsto-curve-integral-div-sub-cocompact.md): a separate conclusion about this integral as the evaluation point tends to infinity.
