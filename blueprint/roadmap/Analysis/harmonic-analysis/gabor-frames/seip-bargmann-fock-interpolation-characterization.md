# Seip–Wallstén characterization of Bargmann–Fock interpolation sets

A discrete subset $\Gamma \subset \mathbb{C}$ is a set of interpolation for the Segal–Bargmann–Fock space $\mathcal{F}^2(\mathbb{C})$ if and only if $\Gamma$ is uniformly separated and its upper Beurling density is strictly less than one.

Let $\Gamma \subset \mathbb{C}$ be a discrete set. Then $\Gamma$ is a set of interpolation for $\mathcal{F}^2(\mathbb{C})$ if and only if $\Gamma$ is uniformly separated ($\delta(\Gamma) > 0$) and satisfies

$$
D^+(\Gamma) < 1.
$$

Together with the sampling characterization, this establishes a strict density gap at $1$: no discrete set $\Gamma \subset \mathbb{C}$ can simultaneously be a set of sampling and a set of interpolation for $\mathcal{F}^2(\mathbb{C})$, recovering from complex analysis the impossibility of any Gaussian Gabor Riesz basis for $L^2(\mathbb{R})$ (even for irregular node sets).

## Expansion

Breaking this characterization down into checkable steps requires: (i) proving uniform separation from the coherent-state overlap bound $|\langle c_z, c_w \rangle| = e^{-\frac{\pi}{2}|z - w|^2}$ and boundedness of the interpolation operator; (ii) necessity of $D^+(\Gamma) < 1$ via Jensen's formula on zero sets of interpolating functions and stability of interpolation under small dilations; and (iii) sufficiency via weighted $\bar{\partial}$ / Hörmander $L^2$ estimates (or explicit Weierstrass-sigma / Lagrange-type interpolating series constructed on perturbed lattices of density $< 1$).

## Depends on

- [Beurling density in phase space](beurling-density-in-phase-space.md)
- [Bargmann–Fock sampling and interpolation sets](bargmann-fock-sampling-and-interpolation-sets.md)
- [Segal–Bargmann–Fock space](../time-frequency-representations/segal-bargmann-fock-space.md)

## Proof depends on

- [Beurling density in phase space](beurling-density-in-phase-space.md)
- [Bargmann–Fock sampling and interpolation sets](bargmann-fock-sampling-and-interpolation-sets.md)
- [Gaussian overlap of coherent states](../../complex-analysis/analytic-function-spaces/fock-space/norm-inner-fock-coherent-fock-coherent.md)
- [Segal–Bargmann–Fock space](../time-frequency-representations/segal-bargmann-fock-space.md)

## Sources

- K. Seip, *Density theorems for sampling and interpolation in the Bargmann–Fock space I*, J. Reine Angew. Math. 429 (1992), 91–106, Theorem 1.2, [doi:10.1515/crll.1992.429.91](https://doi.org/10.1515/crll.1992.429.91).
- K. Seip and R. Wallstén, *Density theorems for sampling and interpolation in the Bargmann–Fock space II*, J. Reine Angew. Math. 429 (1992), 107–113, Theorem 1.2, [doi:10.1515/crll.1992.429.107](https://doi.org/10.1515/crll.1992.429.107).
