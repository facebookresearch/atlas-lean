# Eisenberg-Liu geometric singular perturbation of PNP channel models

For steady Poisson-Nernst-Planck models of ion channels with piecewise-constant permanent charge, a singular orbit built from electroneutral outer segments, endpoint layers and field-matched internal layers persists for small Debye length when its matching system is nondegenerate.

Let ions of valences $z_1>0>z_2$ and diffusivities $D_k>0$ move through $x\in[0,1]$ with piecewise-constant permanent charge $Q$ jumping at $0<x_1<\dots<x_m<1$, satisfying $\varepsilon^2\phi''=-(z_1c_1+z_2c_2+Q)$ and $J_k=-D_k(c_k'+z_kc_k\phi')$ constant, with positive Dirichlet data $(c_k,\phi)$ at $x=0,1$, not necessarily electroneutral. In a fast layer the fluxes and $\mu_k=\ln c_k+z_k\phi$ are constant, and with $E=\varepsilon\phi'$ the quantity $\tfrac12E^2-\sum_kc_k+Q\phi$ is constant where $Q$ is constant. A singular solution consists of:
outer segments between consecutive layer points with $z_1c_1+z_2c_2+Q=0$ and fluxes $J_k$;
endpoint layers at $x=0,1$ joining the prescribed boundary state to an electroneutral landing point on the slow manifold, with $E\to0$ there;
internal layers at each $x_j$ joining electroneutral states on the two sides, with $\phi$ and $E$ continuous at $x_j$ and $E\to0$ at both ends.
These conditions form a finite system $\mathcal M(J_1,J_2,\Lambda)=0$ in the fluxes and layer values $\Lambda$; the singular solution is nondegenerate if the Jacobian of the full system $\mathcal M$ is invertible there and its concentrations are positive.

**Theorem (Eisenberg and Liu, 2007).** Under the hypotheses above, for every nondegenerate singular solution with fluxes $J_k^0$ there is $\varepsilon_0>0$ such that for $0<\varepsilon<\varepsilon_0$ the problem has a solution whose orbit converges to the singular orbit in phase space, whose concentrations and potential converge uniformly on compact subsets of $[0,1]\setminus\{0,x_1,\dots,x_m,1\}$, and whose fluxes satisfy

$$
J_k(\varepsilon)\to J_k^0\qquad(k=1,2).
$$

## Depends on

- [Constant-field membrane ion-transport model](../../../biochemistry/molecular-foundations/membrane-equilibria-and-permeation/constant-field-membrane-transport-model.md)

## Proof depends on

- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Steady PNP problem with piecewise-constant permanent charge as a singularly perturbed system, its electroneutral slow manifolds and fast layer fibres with conserved electrochemical potentials and the fast first integral
2. Singular orbits: endpoint layers joining the prescribed, possibly non-electroneutral boundary states to electroneutral landing points, internal layers at the charge jumps with field matching, and outer electroneutral segments with constant fluxes
3. Persistence of singular orbits whose full matching system has invertible Jacobian, via normally hyperbolic slow manifolds and the implicit function theorem

## Sources

- [B. Eisenberg and W. Liu, *Poisson-Nernst-Planck systems for ion channels with permanent charges*, SIAM J. Math. Anal. 38 (2007), 1932-1966](https://doi.org/10.1137/060657480)
