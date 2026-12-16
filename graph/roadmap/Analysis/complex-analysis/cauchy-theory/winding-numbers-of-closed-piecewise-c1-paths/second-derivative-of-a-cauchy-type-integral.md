# Second derivative of a Cauchy-type integral

Let $C$ be an oriented contour with piecewise smooth parametrization $\gamma:[a,b]\to\mathbb C$, regular on its smooth pieces, and write $K=\gamma([a,b])$. Let $g:K\to\mathbb C$ be continuous. Let $G$ be its unnormalized Cauchy-type integral. At every $z\notin K$ it has a second complex derivative, and

$$
G''(z)=2\int_C\frac{g(s)}{(s-z)^3}\,ds.
$$

## Depends on

- [Cauchy-type integral of a continuous density](cauchy-type-integral-of-a-continuous-density.md)
- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the orientation is given by the direction of the parameter.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): continuity of the density on the trace.
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md): the trace carries the topology induced from the plane.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): take the scalar field to be $\mathbb C$ for differentiation in $z$.

## Proof depends on

- [First derivative of a Cauchy-type integral](first-derivative-of-a-cauchy-type-integral.md)
- [The image of a compact subset under a map continuous on it](../../../../Topology/compactness/compact-subsets/image-of-compact-subset.md): the trace of the contour is compact.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): the distance from the evaluation point to the trace has a positive minimum.
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): the density and the distances to the evaluation point are bounded on the trace.
- [ML estimate for contour integrals](../contour-integrals-and-antiderivatives/norm-contour-integral-le.md): bounds on the integrand give bounds on the contour integral, piece by piece.

## Expansion

- Prove that for $z\notin K$, with $d=\min_{s\in K}|s-z|$, and every $\Delta z\in\mathbb C$ with $0<|\Delta z|<d$, $\frac{G'(z+\Delta z)-G'(z)}{\Delta z}-2\int_C\frac{g(s)}{(s-z)^3}\,ds=\int_C\frac{3\Delta z(s-z)-2(\Delta z)^2}{(s-z-\Delta z)^2(s-z)^3}\,g(s)\,ds$ (Cain, 2001, §6.2, p. 6.6).
- Prove that for $z\notin K$, with $d=\min_{s\in K}|s-z|$, $M=\max_{s\in K}|g(s)|$, $m=\max_{s\in K}|s-z|$, for all $s\in K$, all $\Delta z\in\mathbb C$ with $0<|\Delta z|<d$, $\left|\frac{3\Delta z(s-z)-2(\Delta z)^2}{(s-z-\Delta z)^2(s-z)^3}g(s)\right|\le\frac{|\Delta z|(3m+2|\Delta z|)M}{(d-|\Delta z|)^2d^3}$ (used without proof in Cain, 2001, §6.2, p. 6.6).
- Prove that with $d>0$, $M\ge 0$, $m\ge 0$, $L\ge 0$ fixed, for $\Delta z\in\mathbb C$ with $0<|\Delta z|<d$, $\lim_{\Delta z\to 0}\frac{|\Delta z|(3m+2|\Delta z|)ML}{(d-|\Delta z|)^2d^3}=0$ (used without proof in Cain, 2001, §6.2, p. 6.6).

## Sources

- George Cain, [*Complex Analysis*](https://cain.math.gatech.edu/winter99/complex.html), online text (copyright 1999, 2001), [chapter 6](https://cain.math.gatech.edu/winter99/ch6.pdf#page=7), §6.2, second difference-quotient calculation, printed pp. 6.5–6.6, and displayed conclusion at the top of p. 6.7.
