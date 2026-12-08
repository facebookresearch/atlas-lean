# Worked capstone: orthonormal cat basis, dark code space, and overlap suppression

For real $\alpha > 0$ with $\langle \alpha | -\alpha \rangle = e^{-2\alpha^2}$, the orthonormal cat states $|\mathcal{C}_\alpha^\pm\rangle = (|\alpha\rangle \pm |-\alpha\rangle)/\sqrt{2(1 \pm e^{-2\alpha^2})}$ are both annihilated by $L = a^2 - \alpha^2$, are swapped by $a$ as a pure $Z$-error up to $e^{-2\alpha^2}$, and achieve overlap $e^{-16} \approx 1.13 \times 10^{-7}$ at $|\alpha|^2 = 8$.

Let $\alpha > 0$ be real and let $|\pm\alpha\rangle = e^{-\alpha^2 / 2} \sum_{n=0}^{\infty} \frac{(\pm\alpha)^n}{\sqrt{n!}}|n\rangle \in \ell^2(\mathbb{N})$ be the opposite-phase coherent states, which are unit vectors with overlap $\langle \alpha | -\alpha \rangle = e^{-2\alpha^2} \in (0, 1)$.

**(Worked Capstone Theorem).** Define the even and odd cat states

$$
|\mathcal{C}_\alpha^+\rangle = \frac{|\alpha\rangle + |-\alpha\rangle}{\sqrt{2(1 + e^{-2\alpha^2})}}, \qquad |\mathcal{C}_\alpha^-\rangle = \frac{|\alpha\rangle - |-\alpha\rangle}{\sqrt{2(1 - e^{-2\alpha^2})}}.
$$

Then all four of the following exact identities hold for every real $\alpha > 0$:

**(i) Orthonormality.** Because $1 - e^{-2\alpha^2} > 0$, both denominators are strictly positive, and

$$
\langle \mathcal{C}_\alpha^+ | \mathcal{C}_\alpha^+ \rangle = \frac{1 + 1 + 2 e^{-2\alpha^2}}{2(1 + e^{-2\alpha^2})} = 1, \qquad \langle \mathcal{C}_\alpha^- | \mathcal{C}_\alpha^- \rangle = \frac{1 + 1 - 2 e^{-2\alpha^2}}{2(1 - e^{-2\alpha^2})} = 1, \qquad \langle \mathcal{C}_\alpha^+ | \mathcal{C}_\alpha^- \rangle = \frac{1 - 1 + e^{-2\alpha^2} - e^{-2\alpha^2}}{\sqrt{4(1 - e^{-4\alpha^2})}} = 0.
$$

**(ii) Exact two-dimensional dark code space.** The two-photon jump operator $L = a^2 - \alpha^2$ annihilates both basis vectors identically:

$$
L|\mathcal{C}_\alpha^+\rangle = \frac{(a^2 - \alpha^2)|\alpha\rangle + (a^2 - \alpha^2)|-\alpha\rangle}{\sqrt{2(1 + e^{-2\alpha^2})}} = 0, \qquad L|\mathcal{C}_\alpha^-\rangle = \frac{(a^2 - \alpha^2)|\alpha\rangle - (a^2 - \alpha^2)|-\alpha\rangle}{\sqrt{2(1 - e^{-2\alpha^2})}} = 0,
$$

because $a|\pm\alpha\rangle = \pm\alpha|\pm\alpha\rangle$ implies $a^2|\pm\alpha\rangle = \alpha^2|\pm\alpha\rangle$. Consequently $\mathcal{D}[\sqrt{\kappa_2} L](\rho) = 0$ for every density operator $\rho$ supported on $\mathcal{C}_\alpha = \operatorname{span}\{|\mathcal{C}_\alpha^+\rangle, |\mathcal{C}_\alpha^-\rangle\}$.

**(iii) Single-photon loss as a pure logical $Z$-error in the cat parity basis.** Setting $|+_L\rangle = |\mathcal{C}_\alpha^+\rangle$ and $|-_L\rangle = |\mathcal{C}_\alpha^-\rangle$ (so $\bar{Z}|\mathcal{C}_\alpha^\pm\rangle = |\mathcal{C}_\alpha^\mp\rangle$), single-photon loss maps

$$
a|\mathcal{C}_\alpha^+\rangle = \alpha\sqrt{\tanh(\alpha^2)}\,|\mathcal{C}_\alpha^-\rangle, \qquad a|\mathcal{C}_\alpha^-\rangle = \alpha\sqrt{\coth(\alpha^2)}\,|\mathcal{C}_\alpha^+\rangle,
$$

so $P_{\mathcal{C}_\alpha} a P_{\mathcal{C}_\alpha} = \frac{\alpha}{\sqrt{1 - e^{-4\alpha^2}}}(\bar{Z} - i e^{-2\alpha^2}\bar{Y})$. Thus the logical phase-flip coherence relaxation rate under $\kappa_1 \mathcal{D}[a]$ is $\gamma_Z = \kappa_1 \alpha^2(\tanh(\alpha^2) + \coth(\alpha^2)) = 2\alpha^2\kappa_1\coth(2\alpha^2) \sim 2\alpha^2\kappa_1$, while the off-axis bit-flip amplitude ratio $|c_Y / c_Z| = e^{-2\alpha^2}$ and coherent-state overlap $\langle \alpha | -\alpha \rangle = e^{-2\alpha^2}$ decay exponentially with $\alpha^2$.

**(iv) Explicit benchmark at $|\alpha|^2 = 8$.** Evaluating at $\alpha = 2\sqrt{2}$ ($|\alpha|^2 = 8$):

$$
\langle \alpha | -\alpha \rangle = e^{-2 \cdot 8} = e^{-16} \approx 1.12535 \times 10^{-7} \approx 1.13 \times 10^{-7},
$$

while $\alpha\sqrt{\tanh(8)} \approx 2.8284268$, $\alpha\sqrt{\coth(8)} \approx 2.8284274$ (both matching $\sqrt{8} \approx 2.8284271$ to seven significant figures), the phase-flip coherence relaxation rate satisfies $\gamma_Z / \kappa_1 = 16\coth(16) \approx 16.0000000000004$, and the Pauli-twirled projected bias reaches $\eta_{\mathrm{twirl}} = (c_Z / c_Y)^2 = e^{32} \approx 7.90 \times 10^{13}$.

## Proof sketch

Every step is an exact algebraic computation from the coherent-state eigenvalue equation $a|\pm\alpha\rangle = \pm\alpha|\pm\alpha\rangle$ and inner product $\langle \alpha | -\alpha \rangle = e^{-2\alpha^2}$. Specifically, $N_- / N_+ = \sqrt{(1 - e^{-2\alpha^2})/(1 + e^{-2\alpha^2})} = \sqrt{\tanh(\alpha^2)}$ and $N_+ / N_- = \sqrt{\coth(\alpha^2)}$, while $\frac{1}{2}(\sqrt{\coth(\alpha^2)} \pm \sqrt{\tanh(\alpha^2)})$ simplifies via $\sqrt{\coth(\alpha^2)}\sqrt{\tanh(\alpha^2)} = 1$ to $(1 - e^{-4\alpha^2})^{-1/2}$ for the $+$ sign and $e^{-2\alpha^2}(1 - e^{-4\alpha^2})^{-1/2}$ for the $-$ sign.

## Depends on

- [Exact two-dimensional dark code space of two-photon dissipation](two-photon-dissipation-dark-code-space.md)
- [Single-photon loss action and linear phase-flip rate on cat qubits](single-photon-loss-action-and-linear-phase-flip-rate.md)
- [Exponential bit-flip suppression and noise bias in stabilized cat qubits](exponential-bit-flip-suppression-in-stabilized-cat-qubits.md)

## Proof depends on

- [Exact two-dimensional dark code space of two-photon dissipation](two-photon-dissipation-dark-code-space.md)
- [Single-photon loss action and linear phase-flip rate on cat qubits](single-photon-loss-action-and-linear-phase-flip-rate.md)
- [Gaussian overlap of coherent states](../../../../Analysis/complex-analysis/analytic-function-spaces/fock-space/norm-inner-fock-coherent-fock-coherent.md)

## Sources

- M. Mirrahimi et al., *Dynamically protected cat-qubits: a new paradigm for universal quantum computation*, New J. Phys. 16 (2014), 045014, Section 2. [https://doi.org/10.1088/1367-2630/16/4/045014](https://doi.org/10.1088/1367-2630/16/4/045014)
- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053, Section II. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053)
- R. Lescanne et al., *Exponential suppression of bit-flips in a qubit encoded in an oscillator*, Nat. Phys. 16 (2020), 509–513. [https://doi.org/10.1038/s41567-020-0824-x](https://doi.org/10.1038/s41567-020-0824-x)
