# Fixed-domain pressure model for fluid–structure coupling

Fix an open fluid region $\Omega_F\subseteq\mathbb R^3$ with interface $\Sigma\subseteq\partial\Omega_F$ and remaining boundary $\Gamma_F=\partial\Omega_F\setminus\Sigma$. Take the outward unit normal $n$ as given on the boundary. Take a constant fluid density $\rho_F>0$, an interface displacement $d$ with prescribed acceleration $\partial_t^2 d$ and a traction $g$ on $\Gamma_F$.

Use the following classical solution convention at each time $t$. The real pressure $p$ is continuous on $\overline{\Omega_F}$ and $C^2$ in $\Omega_F$, with actual first and second spatial derivatives at every interior point. At each $x\in\Sigma$ require a unique spatial derivative $L_x$ of $p$ within $\overline{\Omega_F}$: a linear functional with

$$
p(y)-p(x)-L_x(y-x)=o(\|y-x\|)\quad\text{as }y\to x,\quad y\in\overline{\Omega_F}.
$$

Set $\partial_n p(x)=L_x(n(x))$. The **reduced pressure problem** is to find such a $p$ satisfying

$$
-\Delta p=0\quad\text{in }\Omega_F,\qquad
\partial_n p=-\rho_F\,\partial_t^2d\cdot n\quad\text{on }\Sigma,\qquad
p=-g\cdot n\quad\text{on }\Gamma_F.
$$

Here $\Delta$ is the sum of the spatial second partial derivatives. On $\Gamma_F$ the value is that of the continuous pressure on the closure. The scalar boundary value uses only the normal component of $g$. It does not prescribe a tangential traction. This is the pressure problem itself, not a claim of equivalence to a velocity system or a claim of solvability.

## Depends on

- [Positive-definite real or complex inner product](../../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md), for the Euclidean dot product.
- [A derivative vector at a point](../../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md), for the time derivatives of displacement at a fixed interface point.
- [Fréchet derivative at a point](../../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md), for the derivative and its remainder condition, with the approach restricted to the closure at the interface.
- [An orthonormal-basis trace formula](../../../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/laplacian-as-a-sum-of-second-derivatives/an-orthonormal-basis-trace-formula.md), for the spatial Laplacian in Euclidean coordinates.
- [Continuous differentiability on a set](../../../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md), of order two on the open fluid region.
- [Boundary of a subset](../../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md), for the split into the interface and its complement in the boundary.
- [Closure of a subset](../../../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md), for the domain of the boundary values.
- [Subspace topology](../../../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md), on the fluid closure.
- [Continuous map between topological spaces](../../../../../../Topology/topological-spaces/continuous-map.md), for continuity of the pressure on that closure.
- [Is Outward Unit Normal](../../../../../population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md), for the orientation of the given unit normal.
- [Normal Derivative](../../../../../population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md), for the spatial derivative within the closure evaluated on that normal, here required to exist.

## Proof depends on

None; this is a definition.

## Sources

- Jean-Frédéric Gerbeau and Marina Vidrascu, [*A quasi-Newton algorithm based on a reduced model for fluid-structure interaction problems in blood flows*](https://www.numdam.org/item/10.1051/m2an:2003049.pdf), *ESAIM: Mathematical Modelling and Numerical Analysis* **37** (4), 2003, 631–647, §2.1, pp. 632–633, for the normal and traction conventions, and §3.1, p. 635, the pressure problem (15). The classical regularity and trace requirements above specify the solution convention here, not an existence result from the paper.
