# Rice–Ramsperger–Kassel–Marcus Microcanonical Rate Formula

For a molecule whose energy $E$ is statistically distributed over its microcanonical shell, the flux through a separable dividing surface gives the dissociation rate $k(E)=N^\ddagger(E-E_0)/(h\rho(E))$, and Boltzmann averaging $k(E)$ recovers canonical transition-state theory exactly.

Let a classical Hamiltonian system with $s\ge 1$ degrees of freedom have phase space $\Gamma=\mathbb{R}^{2s}$ and Hamiltonian $H$. Fix a dividing surface $q_1=q^\ddagger$ separating a reactant region $R=\{q_1<q^\ddagger\}$ from products, and assume that on a neighbourhood of the surface the Hamiltonian separates as

$$
H(q,p)=\frac{p_1^2}{2m}+E_0+H^\ddagger(q',p'),
$$

where $m>0$, $E_0\in\mathbb{R}$ is the threshold energy, $(q',p')\in\mathbb{R}^{2(s-1)}$ are the remaining coordinates and $H^\ddagger\ge 0$. Define the transition-state sum of states $N^\ddagger(\varepsilon)=h^{-(s-1)}\,\mathrm{vol}\{(q',p'):H^\ddagger(q',p')\le\varepsilon\}$ for $\varepsilon\ge 0$ and $N^\ddagger(\varepsilon)=0$ for $\varepsilon<0$, and the reactant density of states $\rho(E)=h^{-s}\int_R\delta(H-E)\,dq\,dp$, assumed finite and strictly positive at the energy $E$ considered, where $h>0$ is Planck's constant.

**Statement.** (i) Assume the reactant region is populated according to the microcanonical ensemble at energy $E$ (rapid intramolecular energy redistribution) and that no trajectory recrosses the dividing surface. Then the one-way microcanonical flux through $q_1=q^\ddagger$ divided by the reactant population is

$$
k(E)=\frac{N^\ddagger(E-E_0)}{h\,\rho(E)}.
$$

(ii) Let $\beta=1/(k_BT)>0$, let the reactant partition function $Q=\int_0^\infty\rho(E)e^{-\beta E}\,dE$ be finite with the energy zero at the reactant minimum, and let $Q^\ddagger=\int_0^\infty e^{-\beta\varepsilon}\,dN^\ddagger(\varepsilon)$ be finite. Then the Boltzmann average of $k(E)$ over the reactant distribution $\rho(E)e^{-\beta E}/Q$ equals the canonical transition-state rate

$$
k_\infty(T)=\frac{1}{Q}\int_0^\infty \rho(E)\,k(E)\,e^{-\beta E}\,dE=\frac{k_BT}{h}\,\frac{Q^\ddagger}{Q}\,e^{-\beta E_0}.
$$

The same identity (ii) holds when $N^\ddagger$ is a quantum step function counting transition-state levels $\varepsilon_i\ge 0$, with $Q^\ddagger=\sum_i e^{-\beta\varepsilon_i}$.

## Context

RRKM theory is the standard statistical theory of unimolecular dissociation and isomerization: the rate at fixed energy depends only on a count of transition-state states and a density of reactant states. Its thermal average is the high-pressure limit of the falloff curve.

## Depends on

None.

## Proof depends on

None.

## Expansion

For (i), write the flux as $h^{-s}\int\delta(H-E)\delta(q_1-q^\ddagger)(p_1/m)\theta(p_1)\,dq\,dp$, integrate out $q_1$, and substitute $\varepsilon=p_1^2/(2m)$ so that $(p_1/m)\,dp_1=d\varepsilon$; the delta function then leaves $h^{-s}\,\mathrm{vol}\{H^\ddagger\le E-E_0\}=h^{-1}N^\ddagger(E-E_0)$, and dividing by the population $\rho(E)$ gives the formula. For (ii), the factor $\rho(E)$ cancels and the Laplace-transform identity $\int_0^\infty N^\ddagger(\varepsilon)e^{-\beta\varepsilon}\,d\varepsilon=Q^\ddagger/\beta$, obtained by integration by parts (or termwise for a step function), finishes the computation. Prerequisites include the coarea formula for $\delta(H-E)$ on phase space, a precise statement of the separability hypothesis on a neighbourhood of the dividing surface, and Laplace–Stieltjes integration by parts for monotone step functions.

## Sources

- [R. A. Marcus, Unimolecular dissociations and free radical recombination reactions, J. Chem. Phys. 20 (1952) 359–364](https://doi.org/10.1063/1.1700424)
- [R. A. Marcus and O. K. Rice, The kinetics of the recombination of methyl radicals and iodine atoms, J. Phys. Colloid Chem. 55 (1951) 894–908](https://doi.org/10.1021/j150489a013)
