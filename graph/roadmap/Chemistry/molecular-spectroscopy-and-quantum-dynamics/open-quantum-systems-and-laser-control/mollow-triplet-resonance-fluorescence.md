# Mollow Resonance-Fluorescence Triplet Theorem

For a two-level emitter driven on resonance far above saturation, the inelastic resonance-fluorescence spectrum is a triplet at the laser frequency and at plus or minus the Rabi frequency, with peak heights 1:3:1, half-widths $\Gamma/2$ and $3\Gamma/4$, and integrated intensities 1:2:1.

Let $\hbar>0$, $\Gamma>0$ the spontaneous decay rate and $\Omega>\Gamma/4$ the Rabi frequency of a coherent field resonant with the transition frequency $\omega_L$. In the frame rotating at $\omega_L$ and the rotating-wave approximation, the density matrix obeys the optical Bloch master equation

$$
\dot\rho=\mathcal L\rho=-\frac{i}{2}\Omega[\sigma_x,\rho]+\Gamma\Big(\sigma_-\rho\sigma_+-\frac12\{\sigma_+\sigma_-,\rho\}\Big),
$$

with unique stationary state $\rho_{ss}$. Two-time correlations are defined by the quantum regression formula $\langle\sigma_+(t)\sigma_-(0)\rangle=\operatorname{tr}\big(\sigma_+e^{t\mathcal L}(\sigma_-\rho_{ss})\big)$ for $t\ge0$. With $\delta\sigma_\pm=\sigma_\pm-\operatorname{tr}(\sigma_\pm\rho_{ss})$, the incoherent spectrum at frequency offset $\nu=\omega-\omega_L$ is $S_{\mathrm{inc}}(\nu)=\frac{1}{\pi}\operatorname{Re}\int_0^\infty e^{i\nu t}\langle\delta\sigma_+(t)\delta\sigma_-(0)\rangle\,dt$, and $s(\nu)=S_{\mathrm{inc}}(\nu)/\int S_{\mathrm{inc}}$. Let $L_w(\nu)=\frac{w}{\pi(\nu^2+w^2)}$.

**Theorem.** (i) The nonzero eigenvalues of $\mathcal L$ restricted to traceless operators are $-\frac{\Gamma}{2}$ and $-\frac{3\Gamma}{4}\pm i\Omega'$ with $\Omega'=\sqrt{\Omega^2-\Gamma^2/16}$, so $S_{\mathrm{inc}}$ is a combination of absorptive and dispersive Lorentzian terms centred at $0$ and $\pm\Omega'$. (ii) The fraction of the total scattered intensity that is coherent (elastic) equals $\Gamma^2/(\Gamma^2+2\Omega^2)$. (iii) As $\Gamma/\Omega\to0$,

$$
\Gamma\cdot\sup_{\nu\in\mathbb R}\Big|s(\nu)-\frac12L_{\Gamma/2}(\nu)-\frac14L_{3\Gamma/4}(\nu-\Omega')-\frac14L_{3\Gamma/4}(\nu+\Omega')\Big|\to0 .
$$

Consequently the limiting triplet has peaks at $0$ and $\pm\Omega$ to leading order, half-widths at half maximum $\Gamma/2$ (centre) and $3\Gamma/4$ (sidebands), peak heights in ratio $1:3:1$ and integrated intensities in ratio $1:2:1$.

## Context

The Mollow triplet is the hallmark of strongly driven quantum emitters, including molecules and quantum dots, and is the standard test of the master-equation and quantum-regression description of resonance fluorescence and dressed states.

## Depends on

- [Gorini-Kossakowski-Sudarshan-Lindblad Generator Theorem](gksl-lindblad-generator-theorem.md)

## Proof depends on

- [Gorini-Kossakowski-Sudarshan-Lindblad Generator Theorem](gksl-lindblad-generator-theorem.md)

## Expansion

Write the optical Bloch equations for the Bloch vector; on resonance the $4\times4$ generator decouples into a block with eigenvalue $-\Gamma/2$ and a block with characteristic polynomial $(\lambda+\Gamma)(\lambda+\Gamma/2)+\Omega^2$, whose roots are $-\frac{3\Gamma}{4}\pm i\Omega'$. Solving for $\rho_{ss}$ gives excited population $\frac{s_0}{2(1+s_0)}$ and coherence modulus squared $\frac{s_0}{2(1+s_0)^2}$ with $s_0=2\Omega^2/\Gamma^2$, which yields (ii). The quantum regression formula expresses $\langle\delta\sigma_+(t)\delta\sigma_-(0)\rangle$ as a sum of the three decaying exponentials with explicit residues; as $\Gamma/\Omega\to0$ the normalized weights of the three exponentials tend to $\frac12,\frac14,\frac14$, while the dispersive coefficients and the $\Omega'-\Omega$ shift are $O(\Gamma/\Omega)$, which gives (iii) after Laplace transformation. Prerequisites are the GKSL form of the optical Bloch equations, the quantum regression formula as the definition of two-time correlations for a Markovian master equation, the Laplace transform of matrix exponentials, and uniform estimates for Lorentzian approximations.

## Sources

- [B. R. Mollow, Power Spectrum of Light Scattered by Two-Level Systems, Phys. Rev. 188, 1969-1975 (1969)](https://doi.org/10.1103/PhysRev.188.1969)
