# First derivative of a Cauchy-type integral

Let $C$ be an oriented contour with piecewise smooth parametrization $\gamma:[a,b]\to\mathbb C$, regular on its smooth pieces, and write $K=\gamma([a,b])$. Let $g:K\to\mathbb C$ be continuous. Let $G$ be its unnormalized Cauchy-type integral. At every $z\notin K$ the complex derivative exists and is given by

$$
G'(z)=\int_C\frac{g(s)}{(s-z)^2}\,ds.
$$

## Depends on

- [Cauchy-type integral of a continuous density](cauchy-type-integral-of-a-continuous-density.md)
- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the orientation is given by the direction of the parameter.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): continuity of the density on the trace.
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md): the trace carries the topology induced from the plane.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): take the scalar field to be $\mathbb C$ for differentiation in $z$.

## Proof depends on

- [The image of a compact subset under a map continuous on it](../../../../Topology/compactness/compact-subsets/image-of-compact-subset.md): the trace of the contour is compact.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): the distance from the evaluation point to the trace has a positive minimum.
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): the density and the distances to the evaluation point are bounded on the trace.
- [ML estimate for contour integrals](../contour-integrals-and-antiderivatives/norm-contour-integral-le.md): bounds on the integrand give bounds on the contour integral, piece by piece.

## Expansion

- Prove that for $C$, $K$, $g$, $G$, $z$ as in the statement and every $\Delta z\in\mathbb C$ with $\Delta z\ne 0$ and $z+\Delta z\notin K$, $\frac{G(z+\Delta z)-G(z)}{\Delta z}-\int_C\frac{g(s)}{(s-z)^2}\,ds=\Delta z\int_C\frac{g(s)}{(s-z-\Delta z)(s-z)^2}\,ds$ (Cain, 2001, §6.2, p. 6.4).
- Prove that for $K$, $z$ as in the statement and $d=\min_{s\in K}|s-z|$, $d>0$ and for every $s\in K$ and every $\Delta z\in\mathbb C$, $|s-z|\ge d$ and $|s-z-\Delta z|\ge d-|\Delta z|$ (stated without proof in Cain, 2001, §6.2, p. 6.5).
- Prove that for $C$, $K$, $g$, $z$ as in the statement and $M=\max_{s\in K}|g(s)|$, $d=\min_{s\in K}|s-z|$ and every $\Delta z\in\mathbb C$ with $0<|\Delta z|<d$, $|\Delta z\int_C\frac{g(s)}{(s-z-\Delta z)(s-z)^2}\,ds|\le |\Delta z|M\,\mathrm{length}(C)/((d-|\Delta z|)d^2)$ (Cain, 2001, §6.2, p. 6.5).

## Sources

- George Cain, [*Complex Analysis*](https://cain.math.gatech.edu/winter99/complex.html), online text (copyright 1999, 2001), [chapter 6](https://cain.math.gatech.edu/winter99/ch6.pdf#page=5), §6.2, first difference-quotient calculation and formula for $G'$, printed pp. 6.4–6.5.
