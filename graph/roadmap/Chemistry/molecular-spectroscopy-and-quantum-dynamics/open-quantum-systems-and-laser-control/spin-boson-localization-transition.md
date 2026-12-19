# Spin-Boson Ohmic Localization Theorem

For the unbiased spin-boson model with Ohmic dissipation of strength $\alpha$, strong coupling $\alpha>1$ with small bare tunneling localizes the two-state system at zero temperature, while weak-coupling dynamics is coherent for $\alpha<1/2$ and incoherent for $1/2\le\alpha<1$.

Let $\hbar=1$ for the dynamics below. The spin-boson Hamiltonian on $\mathbb C^2\otimes\mathcal F$ is

$$
H=-\frac{\Delta}{2}\sigma_x+\sum_i\Big(\frac{p_i^2}{2m_i}+\frac12m_i\omega_i^2x_i^2\Big)+\sigma_z\sum_ic_ix_i ,
$$

with bare tunneling frequency $\Delta>0$, oscillator masses $m_i>0$, frequencies $\omega_i>0$ and couplings $c_i\in\mathbb R$. The spectral density $J(\omega)=\frac{\pi}{2}\sum_i\frac{c_i^2}{m_i\omega_i}\delta(\omega-\omega_i)$ is assumed Ohmic in the continuum limit, $J(\omega)=\eta\,\omega\,e^{-\omega/\omega_c}$ with $\eta>0$ and cutoff $\omega_c>\Delta$, and the dimensionless coupling is $\alpha=2\eta/\pi$ (the separation of the two localized states is $2$ in the coordinate $\sigma_z$). Let $P(t)=\langle\sigma_z(t)\rangle$ for the system prepared in $\sigma_z=+1$ with the bath equilibrated to that state.

**Theorem.** (i) (Ising representation.) The zero-temperature, imaginary-time path integral of the reduced system equals the partition function of a one-dimensional continuum Ising chain $\sigma(s)\in\{\pm1\}$ with kink fugacity $\Delta/2$ and a ferromagnetic pair interaction whose kernel decays like $\alpha/(s-s')^2$ for $\omega_c|s-s'|\gg 1$. (ii) (Localization.) If $\alpha>1$, there is $\delta_\alpha>0$ such that for $0<\Delta<\delta_\alpha\omega_c$ this chain has spontaneous magnetization at zero temperature; adding a bias $-\frac{\varepsilon}{2}\sigma_z$ with $\varepsilon>0$, the ground-state expectation of $\sigma_z$ stays bounded away from $0$ as $\varepsilon\downarrow0$, so the two-state system is localized. (iii) (Renormalized tunneling.) The adiabatically renormalized frequency $\Delta_r=\Delta(\Delta/\omega_c)^{\alpha/(1-\alpha)}$, defined for $0\le\alpha<1$, tends to $0$ as $\alpha\uparrow1$. (iv) (Coherent-incoherent crossover.) In the noninteracting-blip approximation at zero temperature in the scaling limit $\Delta/\omega_c\to 0$ with $\Delta_r$ fixed, for $0<\alpha<1$,

$$
P(t)=E_{2-2\alpha}\big(-(\Delta_{\mathrm{eff}}t)^{2-2\alpha}\big),\qquad E_\beta(z)=\sum_{k\ge0}\frac{z^k}{\Gamma(\beta k+1)},
$$

with $\Delta_{\mathrm{eff}}=c_\alpha\Delta_r$ for a constant $c_\alpha>0$ depending only on $\alpha$. For $1/2\le\alpha<1$ the function $P$ is completely monotone (positive, decreasing, non-oscillatory), with $P(t)=e^{-\Delta_{\mathrm{eff}}t}$ at $\alpha=1/2$; for $0<\alpha<1/2$ its Laplace transform has the complex-conjugate poles $\Delta_{\mathrm{eff}}e^{\pm i\pi/(2-2\alpha)}$ with negative real part, giving damped oscillations, and $P$ changes sign.

## Context

The dissipative two-state system is the canonical model for tunneling and electron transfer in a condensed-phase environment; it explains how friction from the solvent destroys coherent tunneling and ultimately freezes a reaction coordinate in one well.

## Depends on

None.

## Proof depends on

None.

## Expansion

For (i), expand the reduced partition function in powers of $\Delta$; each term is a path with finitely many spin flips, and integrating out the Gaussian bath (Feynman-Vernon) produces a pairwise interaction between flips given by the second integral of the bath correlation function, which for Ohmic $J$ grows logarithmically and corresponds to a $1/(s-s')^2$ Ising coupling. For (ii), the long-range Ising chain with small fugacity and coupling above the critical value has long-range order by the Frohlich-Spencer and Aizenman-Chayes-Chayes-Newman theory of $1/r^2$ chains, transferred to the spin-boson ground state by the Spohn-Dumcke correspondence. Part (iii) is elementary since $0<\Delta/\omega_c<1$ and $\alpha/(1-\alpha)\to\infty$. For (iv), the NIBA kernel in the scaling limit has Laplace transform $\Delta_{\mathrm{eff}}^{2-2\alpha}\lambda^{1-2\alpha}$, so $\hat P(\lambda)=\lambda^{\beta-1}/(\lambda^\beta+\Delta_{\mathrm{eff}}^\beta)$ with $\beta=2-2\alpha$, which is the Laplace transform of the Mittag-Leffler function; Pollard's theorem gives complete monotonicity for $0<\beta\le1$, and for $1<\beta<2$ the poles lie on the principal sheet while the algebraic tail $t^{-\beta}/\Gamma(1-\beta)$ is negative. Prerequisites are the Feynman-Vernon functional for harmonic baths, the continuum Ising correspondence, long-range-order results for $1/r^2$ Ising chains, the NIBA derivation, and Mittag-Leffler function theory.

## Sources

- [A. J. Leggett, S. Chakravarty, A. T. Dorsey, M. P. A. Fisher, A. Garg, W. Zwerger, Dynamics of the dissipative two-state system, Rev. Mod. Phys. 59, 1-85 (1987)](https://doi.org/10.1103/RevModPhys.59.1)
- [H. Spohn, R. Dumcke, Quantum tunneling with dissipation and the Ising model over R, J. Stat. Phys. 41, 389-423 (1985)](https://doi.org/10.1007/BF01009015)
