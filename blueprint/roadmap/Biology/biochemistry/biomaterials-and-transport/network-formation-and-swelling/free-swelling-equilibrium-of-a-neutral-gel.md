# Free-swelling equilibrium of a neutral gel (Flory–Rehner)

In the Flory–Rehner model, an unloaded dry-formed affine Gaussian neutral gel in equilibrium with pure solvent swells isotropically until its solvent chemical potential vanishes, determining the equilibrium stretch $\lambda > 1$ (equivalently polymer volume fraction $\phi = \lambda^{-3}$) through a single equation in $N v$ and $\chi$.

**Setting.** Consider a neutral dry-formed affine Gaussian polymer gel whose free energy per unit dry polymer volume is the additive sum $W = W_s + W_m$ of the [Gaussian network stretching free energy](gaussian-network-stretching-free-energy.md) and the [Flory–Huggins mixing free energy](flory-huggins-mixing-free-energy-of-a-swollen-network.md), with parameters $N > 0$, $v > 0$, $T > 0$, $k > 0$, and $\chi \in \mathbb{R}$, obeying molecular incompressibility $J = 1 + v C$. Under unloaded isotropic free swelling with stretch $\lambda > 1$, $J = \lambda^3 = 1 + v C$, polymer volume fraction $\phi = J^{-1} = \lambda^{-3} \in (0, 1)$, and equilibrium with pure external solvent at zero chemical potential means $\mu = v\,\frac{dW}{dJ} = 0$.

**Theorem.** For an unloaded dry-formed affine Gaussian gel in equilibrium with pure solvent ($\mu = v\,\frac{dW}{dJ} = 0$), the equilibrium isotropic stretch $\lambda > 1$ satisfies

$$
\ln\left(1 - \lambda^{-3}\right) + \lambda^{-3} + \chi \lambda^{-6} + N v\left(\lambda^{-1} - \lambda^{-3}\right) = 0,
$$

equivalently, in terms of the equilibrium polymer volume fraction $\phi = \lambda^{-3} \in (0, 1)$,

$$
\ln(1 - \phi) + \phi + \chi \phi^2 + N v\left(\phi^{1/3} - \phi\right) = 0.
$$

## Depends on

- [Gaussian network stretching free energy](gaussian-network-stretching-free-energy.md)
- [Flory–Huggins mixing free energy of a swollen network](flory-huggins-mixing-free-energy-of-a-swollen-network.md)

## Proof depends on

- [Gaussian network stretching free energy](gaussian-network-stretching-free-energy.md)
- [Flory–Huggins mixing free energy of a swollen network](flory-huggins-mixing-free-energy-of-a-swollen-network.md)

## Sources

- S. Kolle, O. Ahanotu, A. Meeks et al., "On the mechanism of marine fouling-prevention performance of oil-containing silicone elastomers", *Scientific Reports* 12 (2022), 11799, <https://doi.org/10.1038/s41598-022-15553-4> (PMC9276722): Results, subsection "Applying Flory–Rehner theory to PDMS gel swelling" ($W(J) = W_{\mathrm{stretch}} + W_{\mathrm{mix}}$ and $dW/dJ = \mu / v = 0$ yielding the isotropic free-swelling equation).
- W. Hong, X. Zhao, J. Zhou and Z. Suo, "A theory of coupled diffusion and large deformation in polymeric gels", *Journal of the Mechanics and Physics of Solids* 56(5) (2008), 1779–1793, <https://doi.org/10.1016/j.jmps.2007.11.010>: Section 3, Eqs. (16)–(24), and Section 6, Eq. (32) (unconstrained free-swelling equilibrium equation).
