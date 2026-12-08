# Single-photon loss action and linear phase-flip rate on cat qubits

For real $\alpha > 0$, single-photon annihilation swaps the orthonormal cat states as $a|\mathcal{C}_\alpha^+\rangle = \alpha\sqrt{\tanh(\alpha^2)}\,|\mathcal{C}_\alpha^-\rangle$ and $a|\mathcal{C}_\alpha^-\rangle = \alpha\sqrt{\coth(\alpha^2)}\,|\mathcal{C}_\alpha^+\rangle$, inducing a logical phase-flip coherence relaxation rate $\gamma_Z = 2|\alpha|^2 \kappa_1 \coth(2|\alpha|^2) \sim 2|\alpha|^2 \kappa_1$.

Let $\alpha > 0$ be real, let $|\mathcal{C}_\alpha^\pm\rangle = (|\alpha\rangle \pm |-\alpha\rangle)/\sqrt{2(1 \pm e^{-2\alpha^2})}$ be the orthonormal even and odd cat states spanning $\mathcal{C}_\alpha$, and fix the logical Pauli basis in which $|+_L\rangle = |\mathcal{C}_\alpha^+\rangle$, $|-_L\rangle = |\mathcal{C}_\alpha^-\rangle$, $|0_L\rangle = (|\mathcal{C}_\alpha^+\rangle + |\mathcal{C}_\alpha^-\rangle)/\sqrt{2}$, $|1_L\rangle = (|\mathcal{C}_\alpha^+\rangle - |\mathcal{C}_\alpha^-\rangle)/\sqrt{2}$, so that

$$
\bar{X} = |\mathcal{C}_\alpha^+\rangle\langle\mathcal{C}_\alpha^+| - |\mathcal{C}_\alpha^-\rangle\langle\mathcal{C}_\alpha^-|, \qquad \bar{Z} = |\mathcal{C}_\alpha^+\rangle\langle\mathcal{C}_\alpha^-| + |\mathcal{C}_\alpha^-\rangle\langle\mathcal{C}_\alpha^+|, \qquad \bar{Y} = i\bigl(|\mathcal{C}_\alpha^+\rangle\langle\mathcal{C}_\alpha^-| - |\mathcal{C}_\alpha^-\rangle\langle\mathcal{C}_\alpha^+|\bigr).
$$

**(Theorem, Mirrahimi et al. 2014; Guillaud–Mirrahimi 2019).**

**(1) Exact action of $a$ on the cat basis.** The annihilation operator $a$ leaves $\mathcal{C}_\alpha$ invariant and maps $|\mathcal{C}_\alpha^+\rangle \leftrightarrow |\mathcal{C}_\alpha^-\rangle$ exactly as

$$
a|\mathcal{C}_\alpha^+\rangle = \alpha\sqrt{\tanh(\alpha^2)}\,|\mathcal{C}_\alpha^-\rangle, \qquad a|\mathcal{C}_\alpha^-\rangle = \alpha\sqrt{\coth(\alpha^2)}\,|\mathcal{C}_\alpha^+\rangle.
$$

In the logical Pauli basis on $\mathcal{C}_\alpha$ (with $P_{\mathcal{C}_\alpha}$ the orthogonal projector onto $\mathcal{C}_\alpha$),

$$
P_{\mathcal{C}_\alpha} a P_{\mathcal{C}_\alpha} = c_Z(\alpha)\,\bar{Z} - i\, c_Y(\alpha)\,\bar{Y}, \qquad c_Z(\alpha) = \frac{\alpha}{\sqrt{1 - e^{-4\alpha^2}}}, \qquad c_Y(\alpha) = \frac{\alpha\, e^{-2\alpha^2}}{\sqrt{1 - e^{-4\alpha^2}}}.
$$

**(2) Exact effective Bloch-vector relaxation and linear phase-flip rate.** Under single-photon loss $\mathcal{L}_1 = \kappa_1 \mathcal{D}[a]$ ($\kappa_1 > 0$) within $\mathcal{C}_\alpha$ (first-order adiabatic elimination for $\kappa_1 \ll \kappa_2$), the expectation value $\langle \bar{X} \rangle = \operatorname{Tr}(\bar{X}\rho)$ relaxes exponentially toward its steady value $1/\cosh(2\alpha^2) = (c_-^2 - c_+^2)/(c_+^2 + c_-^2)$ at rate

$$
\gamma_Z(\alpha) := \kappa_1 \alpha^2\bigl(\tanh(\alpha^2) + \coth(\alpha^2)\bigr) = 2\alpha^2 \kappa_1 \coth(2\alpha^2) = 2|\alpha|^2 \kappa_1\bigl(1 + O(e^{-4|\alpha|^2})\bigr),
$$

while the effective Lindblad equation approaches $\dot{\rho} = \kappa_1 |\alpha|^2 \mathcal{D}[\bar{Z}](\rho) + O(\kappa_1 |\alpha|^2 e^{-2|\alpha|^2})$ (phase-flip jump rate $\kappa_1 |\alpha|^2$ and logical $\bar{X}/\bar{Y}$-coherence decay rate $\gamma_Z = 2|\alpha|^2 \kappa_1$).

## Proof sketch

Because $a|\pm\alpha\rangle = \pm\alpha|\pm\alpha\rangle$, linearity gives $a(|\alpha\rangle \pm |-\alpha\rangle) = \alpha(|\alpha\rangle \mp |-\alpha\rangle)$. Dividing by $N_\pm = \sqrt{2(1 \pm e^{-2\alpha^2})}$ yields $a|\mathcal{C}_\alpha^\pm\rangle = \alpha (N_\mp / N_\pm) |\mathcal{C}_\alpha^\mp\rangle$. Since $(1 - e^{-2\alpha^2})/(1 + e^{-2\alpha^2}) = \tanh(\alpha^2)$, this gives $c_+ = \alpha\sqrt{\tanh(\alpha^2)}$ and $c_- = \alpha\sqrt{\coth(\alpha^2)}$. Expressing the $2 \times 2$ matrix $c_+ |\mathcal{C}_\alpha^-\rangle\langle\mathcal{C}_\alpha^+| + c_- |\mathcal{C}_\alpha^+\rangle\langle\mathcal{C}_\alpha^-|$ in terms of $\bar{Z}$ and $\bar{Y}$ gives $c_Z = (c_- + c_+)/2 = \alpha/\sqrt{1 - e^{-4\alpha^2}}$ and $c_Y = (c_- - c_+)/2 = \alpha e^{-2\alpha^2}/\sqrt{1 - e^{-4\alpha^2}}$. Computing $\operatorname{Tr}(\bar{X}\,\kappa_1 \mathcal{D}[P_{\mathcal{C}_\alpha} a P_{\mathcal{C}_\alpha}](\rho))$ yields $\frac{d}{dt}\langle \bar{X}\rangle = -\kappa_1(c_+^2 + c_-^2)\langle \bar{X}\rangle + \kappa_1(c_-^2 - c_+^2)$, where $c_+^2 + c_-^2 = 2\alpha^2 \coth(2\alpha^2) \sim 2\alpha^2$ and $(c_-^2 - c_+^2)/(c_+^2 + c_-^2) = 1/\cosh(2\alpha^2)$.

## Depends on

- [Exact two-dimensional dark code space of two-photon dissipation](two-photon-dissipation-dark-code-space.md)
- [Second-order adiabatic elimination for open quantum systems](../../../quantum-operations/open-quantum-systems-and-lindblad-dynamics/adiabatic-elimination-for-open-quantum-systems.md)

## Proof depends on

- [Exact two-dimensional dark code space of two-photon dissipation](two-photon-dissipation-dark-code-space.md)
- [Second-order adiabatic elimination for open quantum systems](../../../quantum-operations/open-quantum-systems-and-lindblad-dynamics/adiabatic-elimination-for-open-quantum-systems.md)
- [Inner product of two coherent states](../../../../Analysis/complex-analysis/analytic-function-spaces/fock-space/inner-fock-coherent-fock-coherent.md)

## Sources

- M. Mirrahimi et al., *Dynamically protected cat-qubits: a new paradigm for universal quantum computation*, New J. Phys. 16 (2014), 045014, Section 2. [https://doi.org/10.1088/1367-2630/16/4/045014](https://doi.org/10.1088/1367-2630/16/4/045014)
- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053, Section II. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053)
