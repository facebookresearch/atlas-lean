# Marcus-Levich-Jortner Quantum Electron-Transfer Rate

For nonadiabatic electron transfer with a classical solvent mode and one quantized intramolecular mode, the golden-rule rate is a Poisson-weighted sum of Marcus Gaussians; it reduces to Marcus theory when the Huang-Rhys factor vanishes and decays far more slowly in the inverted region.

Let $V\in\mathbb C$ be the electronic coupling, $\Delta G\in\mathbb R$ the reaction free energy, $\lambda_s>0$ the classical (solvent) reorganization energy, $T>0$ the temperature, $\omega>0$ the frequency of one intramolecular mode with equal frequency in both electronic states, and $S\ge 0$ its Huang-Rhys factor. Assume the golden-rule rate with the Condon approximation, that the solvent coordinate is a classical harmonic coordinate in thermal equilibrium (high-temperature limit), and that the quantum mode is initially in its vibrational ground state. Define

$$
k(\Delta G)=\frac{2\pi}{\hbar}|V|^2\frac{1}{\sqrt{4\pi\lambda_sk_BT}}\sum_{n=0}^{\infty}e^{-S}\frac{S^n}{n!}\exp\Big[-\frac{(\Delta G+\lambda_s+n\hbar\omega)^2}{4\lambda_sk_BT}\Big].
$$

**Theorem.** (i) Under these hypotheses the golden-rule rate equals $k(\Delta G)$, the series converging absolutely. (ii) For $S=0$, $k$ equals the Marcus rate $k_M(\Delta G)=\frac{2\pi}{\hbar}|V|^2(4\pi\lambda_sk_BT)^{-1/2}\exp[-(\Delta G+\lambda_s)^2/(4\lambda_sk_BT)]$, and $k(\Delta G)\ge e^{-S}k_M(\Delta G)$ for all $S\ge 0$. (iii) In the inverted region, for $S>0$ and $-\Delta G\ge\lambda_s$, with $n_{*}=\lfloor(-\Delta G-\lambda_s)/(\hbar\omega)\rfloor$,

$$
k(\Delta G)\ge\frac{2\pi}{\hbar}\frac{|V|^2}{\sqrt{4\pi\lambda_sk_BT}}\,e^{-S}\frac{S^{n_{*}}}{n_{*}!}\exp\Big[-\frac{(\hbar\omega)^2}{4\lambda_sk_BT}\Big],
$$

and consequently $k(\Delta G)/k_M(\Delta G)\to\infty$ as $\Delta G\to-\infty$.

## Context

This formula is the standard quantum correction to Marcus theory for intramolecular and biological electron transfer, explaining the weakened, asymmetric inverted region and the temperature dependence of activation energies observed in donor-acceptor molecules.

## Depends on

None.

## Proof depends on

None.

## Expansion

The golden-rule rate equals $\frac{2\pi}{\hbar}|V|^2$ times the Franck-Condon weighted density of states, which for independent modes is a convolution of the solvent and intramolecular contributions. For displaced harmonic oscillators of equal frequency the ground-state overlaps are $|\langle 0|n'\rangle|^2=e^{-S}S^n/n!$, proved via coherent states, and the classical solvent mode contributes the normalized Gaussian of variance $2\lambda_sk_BT$ centred at $-\lambda_s$ in the energy gap, the high-temperature limit of the Mukamel-Kubo generating function. Convolving gives (i), and (ii) is immediate from keeping the $n=0$ term. For (iii) keep only the term $n=n_{*}$, for which $|\Delta G+\lambda_s+n_{*}\hbar\omega|\le\hbar\omega$, and compare the factorial decay $S^{n}/n!$ with the Gaussian decay of $k_M$ in $\Delta G$. Prerequisites are coherent-state overlap formulas, the Franck-Condon factor for displaced oscillators, the classical limit of the harmonic bath lineshape, and Stirling-type growth bounds for $n!$.

## Sources

- [J. Jortner, Temperature dependent activation energy for electron transfer between biological molecules, J. Chem. Phys. 64, 4860-4867 (1976)](https://doi.org/10.1063/1.432142)
- [J. Ulstrup, J. Jortner, The effect of intramolecular quantum modes on free energy relationships for electron transfer reactions, J. Chem. Phys. 63, 4358-4368 (1975)](https://doi.org/10.1063/1.431152)
