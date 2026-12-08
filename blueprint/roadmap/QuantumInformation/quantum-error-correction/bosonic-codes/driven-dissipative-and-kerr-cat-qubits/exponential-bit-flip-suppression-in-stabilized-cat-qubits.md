# Exponential bit-flip suppression and noise bias in stabilized cat qubits

In a driven-dissipative or Kerr-stabilized cat qubit of amplitude $|\alpha| > 0$, coherent-state overlap $|\langle \alpha | -\alpha \rangle| = e^{-2|\alpha|^2}$ exponentially suppresses bit-flip transitions between $|0_L\rangle \approx |\alpha\rangle$ and $|1_L\rangle \approx |-\alpha\rangle$ as $\gamma_X = O(e^{-2|\alpha|^2})$, yielding exponential Pauli-twirled and Bloch-relaxation noise bias.

Let $\alpha > 0$ be real, let $\mathcal{C}_\alpha = \operatorname{span}\{|\mathcal{C}_\alpha^+\rangle, |\mathcal{C}_\alpha^-\rangle\}$ be stabilized by $\mathcal{L}_2 = \kappa_2 \mathcal{D}[a^2 - \alpha^2]$ ($\kappa_2 > 0$) or by the Kerr-cat Hamiltonian $H_K = -K(a^{\dagger 2} - \alpha^2)(a^2 - \alpha^2)$ ($K > 0$), and define the logical computational basis $|0_L\rangle = (|\mathcal{C}_\alpha^+\rangle + |\mathcal{C}_\alpha^-\rangle)/\sqrt{2}$, $|1_L\rangle = (|\mathcal{C}_\alpha^+\rangle - |\mathcal{C}_\alpha^-\rangle)/\sqrt{2}$.

**(Theorem, Mirrahimi et al. 2014; Lescanne et al. 2020; Chamberland et al. 2022).**

**(1) Exponential alignment with coherent states.** The overlap between $|0_L\rangle$ and $|\alpha\rangle$ satisfies

$$
\langle \alpha | 0_L \rangle = \frac{\sqrt{1 + e^{-2\alpha^2}} + \sqrt{1 - e^{-2\alpha^2}}}{2} = 1 - \frac{1}{8} e^{-4\alpha^2} + O(e^{-8\alpha^2}),
$$

while $|\langle \alpha | -\alpha \rangle| = e^{-2\alpha^2}$ decays exponentially with the mean photon number $|\alpha|^2$.

**(2) Exponential bit-flip suppression under single-photon loss and local perturbations.**

- Under pure zero-temperature single-photon loss $\kappa_1 \mathcal{D}[a]$ projected onto $\mathcal{C}_\alpha$ ($\kappa_1 \ll \kappa_2$), the Pauli-twirled noise bias is $\eta_{\mathrm{twirl}}(\alpha) := p_Z / (p_X + p_Y) = (c_Z(\alpha)/c_Y(\alpha))^2 = e^{4\alpha^2}$, and the logical $\langle \bar{Z} \rangle$ Bloch relaxation rate is

$$
\gamma_{X, \text{proj}}(\alpha) = \frac{\kappa_1}{2}\bigl(c_-(\alpha) - c_+(\alpha)\bigr)^2 = \frac{2 \kappa_1 \alpha^2 e^{-4\alpha^2}}{1 - e^{-4\alpha^2}} = 2\kappa_1 \alpha^2 e^{-4\alpha^2}\bigl(1 + O(e^{-4\alpha^2})\bigr),
$$

giving the exact Bloch-relaxation bias identity $\eta_{\mathrm{Bloch}}(\alpha) := \gamma_Z(\alpha) / \gamma_{X, \text{proj}}(\alpha) = 1 + e^{4\alpha^2} = 1 + \eta_{\mathrm{twirl}}(\alpha)$.
- Under generic weak local phase-space perturbations—such as polynomial operators $f(a^\dagger, a)$ of fixed degree arising from single-photon dephasing, thermal excitation, or weak Hamiltonian errors in the low-noise regime—matrix elements between $|\alpha\rangle$ and $|-\alpha\rangle$ carry the coherent-state overlap factor $e^{-2|\alpha|^2}$, giving exponential bit-flip suppression $\gamma_X = O(\operatorname{poly}(|\alpha|)\, e^{-2|\alpha|^2})$.

**(3) Exponential noise bias.** Combining linear phase-flip scaling $\gamma_Z \sim 2|\alpha|^2 \kappa_1$ with exponential bit-flip suppression yields a noise bias ($\eta_{\mathrm{twirl}}$ and $\eta_{\mathrm{Bloch}}$) that grows exponentially with the mean photon number $|\alpha|^2$.

## Proof sketch

Using $\langle\alpha|\mathcal{C}_\alpha^\pm\rangle = (1 \pm e^{-2\alpha^2}) / \sqrt{2(1 \pm e^{-2\alpha^2})} = \sqrt{(1 \pm e^{-2\alpha^2})/2}$ gives $\langle\alpha|0_L\rangle = \frac{1}{2}(\sqrt{1 + e^{-2\alpha^2}} + \sqrt{1 - e^{-2\alpha^2}})$. From the exact Pauli decomposition $P_{\mathcal{C}_\alpha} a P_{\mathcal{C}_\alpha} = c_Z \bar{Z} - i c_Y \bar{Y}$ with $c_Y / c_Z = e^{-2\alpha^2}$, the Bloch equation for $\langle \bar{Z}\rangle = \operatorname{Tr}(\bar{Z}\rho)$ under $\kappa_1 \mathcal{D}[P_{\mathcal{C}_\alpha} a P_{\mathcal{C}_\alpha}]$ evaluates directly to $\frac{d}{dt}\langle \bar{Z}\rangle = -\frac{\kappa_1}{2}(c_- - c_+)^2 \langle \bar{Z}\rangle = -2\kappa_1\alpha^2 e^{-4\alpha^2}(1 - e^{-4\alpha^2})^{-1} \langle \bar{Z}\rangle$. Dividing $\gamma_Z(\alpha) = 2\kappa_1\alpha^2(1 + e^{-4\alpha^2})/(1 - e^{-4\alpha^2})$ by $\gamma_{X,\text{proj}}(\alpha)$ gives $\eta_{\mathrm{Bloch}}(\alpha) = (1 + e^{-4\alpha^2})/e^{-4\alpha^2} = 1 + e^{4\alpha^2} = 1 + \eta_{\mathrm{twirl}}(\alpha)$. For any normally ordered polynomial $f(a^\dagger, a)$ of fixed degree, $\langle -\alpha | f(a^\dagger, a) | \alpha \rangle = f(-\alpha^*, \alpha)\, e^{-2|\alpha|^2}$, yielding $O(\operatorname{poly}(|\alpha|)\, e^{-2|\alpha|^2})$ matrix elements.

## Depends on

- [Single-photon loss action and linear phase-flip rate on cat qubits](single-photon-loss-action-and-linear-phase-flip-rate.md)
- [Steady-state Bloch-sphere manifold and conserved invariants of two-photon dissipation](steady-state-bloch-sphere-manifold-and-conserved-invariants.md)
- [Kerr-cat displaced-frame Hamiltonian and asymptotic energy gap](kerr-cat-displaced-frame-energy-gap.md)

## Proof depends on

- [Single-photon loss action and linear phase-flip rate on cat qubits](single-photon-loss-action-and-linear-phase-flip-rate.md)
- [Steady-state Bloch-sphere manifold and conserved invariants of two-photon dissipation](steady-state-bloch-sphere-manifold-and-conserved-invariants.md)
- [Gaussian overlap of coherent states](../../../../Analysis/complex-analysis/analytic-function-spaces/fock-space/norm-inner-fock-coherent-fock-coherent.md)

## Sources

- M. Mirrahimi et al., *Dynamically protected cat-qubits: a new paradigm for universal quantum computation*, New J. Phys. 16 (2014), 045014, Section 2. [https://doi.org/10.1088/1367-2630/16/4/045014](https://doi.org/10.1088/1367-2630/16/4/045014)
- R. Lescanne et al., *Exponential suppression of bit-flips in a qubit encoded in an oscillator*, Nat. Phys. 16 (2020), 509–513. [https://doi.org/10.1038/s41567-020-0824-x](https://doi.org/10.1038/s41567-020-0824-x)
- C. Chamberland et al., *Building a Fault-Tolerant Quantum Computer Using Concatenated Cat Codes*, PRX Quantum 3 (2022), 010329, Section II. [https://doi.org/10.1103/PRXQuantum.3.010329](https://doi.org/10.1103/PRXQuantum.3.010329)
