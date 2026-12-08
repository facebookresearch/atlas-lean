# Thermal excitation and cavity dephasing in stabilized cat qubits

Under thermal photon loss/gain $\kappa_1(1 + n_{\mathrm{th}})\mathcal{D}[a] + \kappa_1 n_{\mathrm{th}}\mathcal{D}[a^\dagger]$, first-order parity relaxation obeys $\gamma_Z^{\mathrm{th}} = 2\kappa_1(\alpha^2(1 + 2n_{\mathrm{th}})\coth(2\alpha^2) + n_{\mathrm{th}})$, while dephasing and gain induce $O(\operatorname{poly}(|\alpha|) e^{-2|\alpha|^2})$ bit flips.

Let $\alpha > 0$ be real, let $\mathcal{C}_\alpha = \operatorname{span}\{|\mathcal{C}_\alpha^+\rangle, |\mathcal{C}_\alpha^-\rangle\}$ with orthogonal projector $P_{\mathcal{C}_\alpha}$ and logical Pauli operators $\bar{X}, \bar{Y}, \bar{Z}$ (where $|+_L\rangle = |\mathcal{C}_\alpha^+\rangle$, $|-_L\rangle = |\mathcal{C}_\alpha^-\rangle$), and consider the weak physical noise generator $\mathcal{L}_{\mathrm{noise}} = \kappa_1(1 + n_{\mathrm{th}})\mathcal{D}[a] + \kappa_1 n_{\mathrm{th}}\mathcal{D}[a^\dagger] + \kappa_\phi \mathcal{D}[\hat{n}]$ ($\kappa_1, n_{\mathrm{th}}, \kappa_\phi \ge 0$) perturbing two-photon stabilization $\mathcal{L}_2 = \kappa_2 \mathcal{D}[a^2 - \alpha^2]$ ($\kappa_1(1 + 2 n_{\mathrm{th}}),\, \kappa_\phi \ll \kappa_2$).

**(Theorem, Puri et al. 2020; Chamberland et al. 2022).**

**(1) Exact first-order thermal parity-flip rate.** Because $a$ and $a^\dagger$ both anticommute with photon-number parity $\Pi = \Pi_+ - \Pi_-$ and satisfy $\|a^\dagger|\mathcal{C}_\alpha^\pm\rangle\|^2 = \|a|\mathcal{C}_\alpha^\pm\rangle\|^2 + 1$, the first-order adiabatic-elimination generator $\mathcal{P}_0 \mathcal{L}_{\mathrm{noise}} \mathcal{P}_0$ (projected via the exact conserved parity projectors $\Pi_\pm$ of $\mathcal{L}_2$) evolves the even/odd parity populations $p_\pm = \operatorname{Tr}(\Pi_\pm \rho)$ with exact relaxation rate

$$
\gamma_Z^{\mathrm{th}}(\alpha) = \kappa_1(1 + n_{\mathrm{th}})\bigl(\|a|\mathcal{C}_\alpha^+\rangle\|^2 + \|a|\mathcal{C}_\alpha^-\rangle\|^2\bigr) + \kappa_1 n_{\mathrm{th}}\bigl(\|a^\dagger|\mathcal{C}_\alpha^+\rangle\|^2 + \|a^\dagger|\mathcal{C}_\alpha^-\rangle\|^2\bigr) = 2\kappa_1\Bigl(\alpha^2(1 + 2 n_{\mathrm{th}})\coth(2\alpha^2) + n_{\mathrm{th}}\Bigr).
$$

In particular, for large $\alpha$, $\gamma_Z^{\mathrm{th}}(\alpha) = 2\kappa_1(\alpha^2(1 + 2 n_{\mathrm{th}}) + n_{\mathrm{th}}) + O(\alpha^2 \kappa_1(1 + 2n_{\mathrm{th}})e^{-4\alpha^2})$ (the naive compressed generator $\mathcal{D}[P_{\mathcal{C}_\alpha} a^\dagger P_{\mathcal{C}_\alpha}]$ misses the additive $2\kappa_1 n_{\mathrm{th}}$ term from excitations leaving $\mathcal{C}_\alpha$).

**(2) Exact code-space compression of $\hat{n}$ versus physical first-order dephasing/gain bit flips.** Because $\hat{n} = a^\dagger a$ preserves photon-number parity, its exact compression onto $\mathcal{C}_\alpha$ is diagonal in $\{|\mathcal{C}_\alpha^+\rangle, |\mathcal{C}_\alpha^-\rangle\}$:

$$
P_{\mathcal{C}_\alpha} \hat{n} P_{\mathcal{C}_\alpha} = \alpha^2 \coth(2\alpha^2)\, I - \frac{\alpha^2}{\sinh(2\alpha^2)}\, \bar{X},
$$

so the compressed dissipator $\kappa_\phi \mathcal{D}[P_{\mathcal{C}_\alpha} \hat{n} P_{\mathcal{C}_\alpha}]$ generates zero logical phase-flip error and bit-flip rate $2\kappa_\phi \alpha^4 / \sinh^2(2\alpha^2) = 8\kappa_\phi \alpha^4 e^{-4\alpha^2}(1 + O(e^{-4\alpha^2}))$. However, because $a^\dagger$ and $\hat{n}$ map $\mathcal{C}_\alpha$ outside $\mathcal{C}_\alpha$ (unlike $a$, which leaves $\mathcal{C}_\alpha$ invariant), the physical first-order adiabatic-elimination generator $\mathcal{P}_0 \mathcal{L}_{\mathrm{noise}} \mathcal{P}_0$ (evaluated via the conserved coherence invariant $J_{+-}$) produces first-order dephasing- and thermal-gain-induced bit flips scaling as $O(\operatorname{poly}(|\alpha|)\, e^{-2|\alpha|^2})$, which dominate the $O(e^{-4|\alpha|^2})$ compressed-model rate while still preserving exponential bit-flip suppression in $|\alpha|^2$.

## Proof sketch

For (1), using $[a, a^\dagger] = I$ gives $\|a^\dagger|\mathcal{C}_\alpha^\pm\rangle\|^2 = \langle \mathcal{C}_\alpha^\pm | a a^\dagger | \mathcal{C}_\alpha^\pm \rangle = \|a|\mathcal{C}_\alpha^\pm\rangle\|^2 + 1$. Since $\Pi_+ a^\dagger |\mathcal{C}_\alpha^+\rangle = 0$ and $\Pi_- a^\dagger |\mathcal{C}_\alpha^-\rangle = 0$, every $a^\dagger$ jump flips parity immediately and is subsequently projected back into the opposite-parity cat state by $\mathcal{P}_0 = \lim_{s \to \infty} e^{s\mathcal{L}_2}$ (because $\Pi_\pm$ is conserved by $\mathcal{L}_2$). Thus the parity population rates out of $|\mathcal{C}_\alpha^+\rangle$ and $|\mathcal{C}_\alpha^-\rangle$ sum to $\kappa_1(1 + n_{\mathrm{th}})(\alpha^2\tanh\alpha^2 + \alpha^2\coth\alpha^2) + \kappa_1 n_{\mathrm{th}}(\alpha^2\tanh\alpha^2 + 1 + \alpha^2\coth\alpha^2 + 1) = 2\kappa_1(\alpha^2(1 + 2 n_{\mathrm{th}})\coth(2\alpha^2) + n_{\mathrm{th}})$.

For (2), $\langle \mathcal{C}_\alpha^+ | \hat{n} | \mathcal{C}_\alpha^+ \rangle = \alpha^2\tanh(\alpha^2)$, $\langle \mathcal{C}_\alpha^- | \hat{n} | \mathcal{C}_\alpha^- \rangle = \alpha^2\coth(\alpha^2)$, and $\langle \mathcal{C}_\alpha^+ | \hat{n} | \mathcal{C}_\alpha^- \rangle = 0$ by parity; using $\frac{1}{2}(\coth\alpha^2 + \tanh\alpha^2) = \coth(2\alpha^2)$ and $\frac{1}{2}(\coth\alpha^2 - \tanh\alpha^2) = 1/\sinh(2\alpha^2)$ yields $P_{\mathcal{C}_\alpha}\hat{n}P_{\mathcal{C}_\alpha}$ and its compressed bit-flip rate $2\kappa_\phi\alpha^4\operatorname{csch}^2(2\alpha^2)$. Evaluating $\operatorname{Tr}(J_{+-}^\dagger \mathcal{D}[\hat{n}](\rho))$ and $\operatorname{Tr}(J_{+-}^\dagger \mathcal{D}[a^\dagger](\rho))$ via the exact conserved invariant $J_{+-}$ yields the leading physical $O(\operatorname{poly}(|\alpha|)e^{-2|\alpha|^2})$ bit-flip contribution (Chamberland et al. 2022, Section II.B and Appendix A).

## Depends on

- [Exponential bit-flip suppression and noise bias in stabilized cat qubits](exponential-bit-flip-suppression-in-stabilized-cat-qubits.md)
- [Bosonic single-photon loss and two-photon dissipation Lindbladian](../../../quantum-operations/open-quantum-systems-and-lindblad-dynamics/bosonic-photon-loss-and-two-photon-dissipation-lindbladian.md)

## Proof depends on

- [Exponential bit-flip suppression and noise bias in stabilized cat qubits](exponential-bit-flip-suppression-in-stabilized-cat-qubits.md)
- [Second-order adiabatic elimination for open quantum systems](../../../quantum-operations/open-quantum-systems-and-lindblad-dynamics/adiabatic-elimination-for-open-quantum-systems.md)

## Sources

- C. Chamberland et al., *Building a Fault-Tolerant Quantum Computer Using Concatenated Cat Codes*, PRX Quantum 3 (2022), 010329, Section II.B. [https://doi.org/10.1103/PRXQuantum.3.010329](https://doi.org/10.1103/PRXQuantum.3.010329)
- S. Puri et al., *Bias-preserving gates with stabilized cat qubits*, Sci. Adv. 6 (2020), eaay5901, Section 2. [https://doi.org/10.1126/sciadv.aay5901](https://doi.org/10.1126/sciadv.aay5901)
- R. Lescanne et al., *Exponential suppression of bit-flips in a qubit encoded in an oscillator*, Nat. Phys. 16 (2020), 509–513. [https://doi.org/10.1038/s41567-020-0824-x](https://doi.org/10.1038/s41567-020-0824-x)
