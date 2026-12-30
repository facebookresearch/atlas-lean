# Measuring bicontinuous coarsening

A domain size can be measured without identifying individual drops. For two interlocking networks, one option is to compare the sample volume with the area separating them.

**Definition.** Take a nonempty bounded open sample $\Omega\subset\mathbb R^3$ and two disjoint nonempty closed portions $F_0,F_1$ of its boundary. At each time $t$ let $U(t)$ and $W(t)$ be disjoint open phase regions in $\Omega$. Take their common interface to be

$$
\Gamma(t)=\Omega\cap\partial U(t)\cap\partial W(t),\qquad
\Omega=U(t)\cup W(t)\cup\Gamma(t).
$$

Call the configuration **bicontinuous** relative to these boundary portions if each phase admits a crossing. For a region $D$ this means a continuous path $c:[0,1]\to\overline\Omega$ with $c(0)\in F_0$, $c(1)\in F_1$ and $c(s)\in D$ for every $0<s<1$.

Write $\mathcal H^j$ for Euclidean Hausdorff measure normalised to agree with Lebesgue measure in dimension $j$. With sample volume $V=\mathcal H^3(\Omega)$ and interface area $A(t)=\mathcal H^2(\Gamma(t))$ satisfying $0<A(t)<\infty$, define the domain length by

$$
L(t)=\frac{V}{A(t)}.
$$

For a symmetric [Model H](model-h.md) liquid with constant density $\rho>0$, dynamic viscosity $\eta>0$ and tension $\gamma>0$, define the hydrodynamic units of length and time by

$$
L_0=\frac{\eta^2}{\rho\gamma},\qquad t_0=\frac{\eta^3}{\rho\gamma^2}.
$$

The reduced domain size and age are $L(t)/L_0$ and $t/t_0$.

## Remarks

The source's claims beyond the statement above. In the accepted manuscript Cates and Tjhung give time exponents $1/3$ for diffusion, $1$ for viscous flow and $2/3$ for inertial flow (§5.6, pp. 14–15, referring to (5.12) and giving (5.16)–(5.17)). With flow suppressed (Model B), diffusion through both networks redistributes material towards thicker regions, giving the [ripening estimate](ostwald-ripening.md) for $L(t)$ (§5.4, p. 13, (5.12); §5.6, p. 14). For flow in Model H they assume a single evolving length much greater than the interface thickness. They estimate a capillary force per volume of order $\gamma/L^2$ and a speed of order $\dot L$. Balancing capillarity against viscous resistance gives $L$ of order $\gamma t/\eta$; balancing it against inertia gives $L$ of order $(\gamma t^2/\rho)^{1/3}$. They place the viscous regime before the inertial one and report a broad crossover in simulations (§5.6, pp. 14–15, (5.15)–(5.18)).

## Depends on

- [Model H and its no-flow variant](model-h.md)
- [Continuous paths with specified endpoints](../../../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Hausdorff measure from diameter covers](../../../../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md)
- [Euclidean normalisation of Hausdorff measure](../../../../../../../Geometry/euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/normalising-hausdorff-measure.md)

## Proof depends on

None.

## Sources

- Cates, M. E.; Tjhung, E. [*Theories of binary fluid mixtures: from phase-separation kinetics to active emulsions*](https://api.repository.cam.ac.uk/server/api/core/bitstreams/2bf20467-f370-4056-9002-f60e83b75935/content), J. Fluid Mech. 836 (2018), P1. Read as the accepted manuscript, University of Cambridge repository, doi:10.17863/CAM.17827. See §5.1, p. 10, last paragraph, for connectivity; §5.6, pp. 14–15, opening paragraph and definitions preceding (5.15), for the area convention and units. The boundary portions, phase sets and normalised measures specify this page's geometric conventions. Here $\gamma$ denotes the equilibrium tension.
