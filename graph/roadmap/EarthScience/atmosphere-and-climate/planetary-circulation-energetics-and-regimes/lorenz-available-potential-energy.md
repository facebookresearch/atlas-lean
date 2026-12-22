# Lorenz available potential energy

The available potential energy of a hydrostatic dry atmosphere is the excess of its total potential energy over the minimum reachable by adiabatic rearrangement of mass. The minimizer has horizontal isentropes, the excess is nonnegative, and it evolves through the Lorenz conversion and generation terms.

Consider a dry, hydrostatic, ideal-gas atmosphere over a flat planetary surface $\mathcal{A}$ of area $|\mathcal{A}|$. Let $\kappa=R/c_p$ and reference pressure $p_0$, with potential temperature $\theta=T(p_0/p)^\kappa$ increasing with height. Describe the mass field by the pressure $p(\mathbf{x},\theta)$ on each isentrope. Below ground, follow Lorenz's convention $p(\mathbf{x},\theta)=p_s(\mathbf{x})$ for $\theta$ below the surface potential temperature. Then $\theta\mapsto p(\mathbf{x},\theta)$ is nonincreasing, and $\theta p^{1+\kappa}\to0$ as $\theta\to\infty$.

1. (Total potential energy.) The sum of internal and gravitational energy is

    $$
    \Pi[p]=\frac{c_p}{g}\int_{\mathcal{A}}\int_0^{p_s}T\,dp\,dA=\frac{c_p}{g(1+\kappa)p_0^\kappa}\int_{\mathcal{A}}\int_0^\infty p(\mathbf{x},\theta)^{1+\kappa}\,d\theta\,dA.
    $$

2. (Variational characterization.) Adiabatic rearrangements conserve the mass between any two isentropes. They therefore preserve the isentropic mean pressure

    $$
    \bar p(\theta)=\frac{1}{|\mathcal{A}|}\int_{\mathcal{A}}p(\mathbf{x},\theta)\,dA\quad\text{for every }\theta.
    $$

    Among all admissible fields $\tilde p(\mathbf{x},\theta)$, nonincreasing in $\theta$ with the same $\bar p$, the functional $\Pi$ is minimized exactly by the horizontally uniform reference state $p_r(\theta)=\bar p(\theta)$. The available potential energy

    $$
    \mathcal{E}_A=\Pi[p]-\Pi[p_r]=\frac{c_p}{g(1+\kappa)p_0^\kappa}\int_0^\infty\int_{\mathcal{A}}\Big(p^{1+\kappa}-\bar p^{1+\kappa}\Big)\,dA\,d\theta
    $$

    satisfies $\mathcal{E}_A\ge0$, with equality if and only if $p$ is independent of $\mathbf{x}$ on almost every isentrope.

3. (Energy cycle.) Let $K=\int\tfrac12|\mathbf{v}|^2\,dm$ be the kinetic energy of the horizontal wind, $\omega=Dp/Dt$, $\alpha$ the specific volume, $Q$ the diabatic heating rate per unit mass, and $\mathcal{D}\ge0$ the frictional dissipation. For the hydrostatic primitive equations with $\omega=0$ at $p=0$,

    $$
    \frac{dK}{dt}=\mathcal{C}-\mathcal{D},\qquad \frac{d\mathcal{E}_A}{dt}=\mathcal{G}-\mathcal{C},
    $$

    $$
    \mathcal{C}=-\int\omega\,\alpha\,dm,\qquad \mathcal{G}=\int\Big(1-\Big(\frac{p_r(\theta)}{p}\Big)^{\kappa}\Big)Q\,dm,
    $$

    where $p_r(\theta)$ is evaluated at each parcel's potential temperature. Adiabatic motion leaves $\Pi[p_r]$ unchanged. Heating generates available potential energy where parcels are heated at pressures above their reference pressure, or cooled at pressures below it.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. N. Lorenz, Available potential energy and the maintenance of the general circulation, *Tellus* 7 (1955), no. 2, pp. 157-167, [DOI:10.1111/j.2153-3490.1955.tb01148.x](https://doi.org/10.1111/j.2153-3490.1955.tb01148.x), at the abstract and the sections that define available potential energy, express it in isentropic coordinates, and derive its generation and conversion, for items 1-3 (not read; unverified).
