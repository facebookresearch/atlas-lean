# Hypothesis-removal check: collapse of cat-qubit noise bias as $|\alpha| \to 0$

Removing the macroscopic-amplitude hypothesis $|\alpha| > 0$ by letting $\alpha \to 0^+$ collapses $|\pm\alpha\rangle \to |0\rangle$ ($\langle \alpha | -\alpha \rangle \to 1$), degenerates $|\mathcal{C}_\alpha^+\rangle, |\mathcal{C}_\alpha^-\rangle$ to the Fock encoding $|0\rangle, |1\rangle$, and drives the Pauli-twirled bias $\eta_{\mathrm{twirl}} = e^{4\alpha^2} \to 1$.

Consider the family of orthonormal cat states $|\mathcal{C}_\alpha^+\rangle, |\mathcal{C}_\alpha^-\rangle$ and two-photon jump operator $L_\alpha = a^2 - \alpha^2$ for real $\alpha > 0$, together with single-photon loss $\kappa_1 \mathcal{D}[a]$ ($\kappa_1 > 0$).

**(Hypothesis-Removal Theorem).** In the limit $\alpha \to 0^+$:

**(1) Collapse of coherent-state separation and Fock-encoding limit.** Both coherent states converge to the vacuum, $\lim_{\alpha \to 0^+} |\pm\alpha\rangle = |0\rangle$, with overlap $\lim_{\alpha \to 0^+} \langle \alpha | -\alpha \rangle = \lim_{\alpha \to 0^+} e^{-2\alpha^2} = 1$. Meanwhile, the normalized cat parity basis converges in $\ell^2(\mathbb{N})$ to the lowest two Fock states:

$$
\lim_{\alpha \to 0^+} |\mathcal{C}_\alpha^+\rangle = |0\rangle, \qquad \lim_{\alpha \to 0^+} |\mathcal{C}_\alpha^-\rangle = |1\rangle,
$$

and the limiting jump operator $L_0 = a^2$ has kernel $\operatorname{span}\{|0\rangle, |1\rangle\}$ (the standard vacuum/single-photon Fock qubit rather than two separated phase-space lobes).

**(2) Collapse of the single-photon loss operator and both bias measures.** The transition amplitudes satisfy

$$
\lim_{\alpha \to 0^+} \alpha\sqrt{\tanh(\alpha^2)} = 0, \qquad \lim_{\alpha \to 0^+} \alpha\sqrt{\coth(\alpha^2)} = 1,
$$

so the projected single-photon loss operator converges to the two-level lowering operator

$$
\lim_{\alpha \to 0^+} P_{\mathcal{C}_\alpha} a P_{\mathcal{C}_\alpha} = |0\rangle\langle 1| = \frac{1}{2}(\bar{Z} - i\bar{Y}).
$$

Consequently, $c_Z(\alpha) \to \frac{1}{2}$ and $c_Y(\alpha) \to \frac{1}{2}$ become equal in magnitude, the Pauli-twirled noise bias collapses to unity,

$$
\lim_{\alpha \to 0^+} \eta_{\mathrm{twirl}}(\alpha) = \lim_{\alpha \to 0^+} \frac{c_Z(\alpha)^2}{c_Y(\alpha)^2} = \lim_{\alpha \to 0^+} e^{4\alpha^2} = 1,
$$

and the Bloch-relaxation bias collapses to the ordinary two-level amplitude-damping ratio $\lim_{\alpha \to 0^+} \eta_{\mathrm{Bloch}}(\alpha) = \lim_{\alpha \to 0^+} (1 + e^{4\alpha^2}) = 2$ ($\gamma_Z(\alpha) \to \kappa_1$, $\gamma_{X,\text{proj}}(\alpha) \to \kappa_1 / 2$, $T_2 / T_1 = 2$), completely destroying the exponential bit-flip protection.

## Proof sketch

Expanding the Fock representations $|\mathcal{C}_\alpha^+\rangle = (\cosh(\alpha^2))^{-1/2}(|0\rangle + \frac{\alpha^2}{\sqrt{2}}|2\rangle + \cdots)$ and $|\mathcal{C}_\alpha^-\rangle = (\sinh(\alpha^2))^{-1/2}(\alpha|1\rangle + \frac{\alpha^3}{\sqrt{6}}|3\rangle + \cdots)$ and noting $\sinh(\alpha^2)/\alpha^2 \to 1$ and $\cosh(\alpha^2) \to 1$ as $\alpha \to 0^+$ gives $|\mathcal{C}_\alpha^+\rangle \to |0\rangle$ and $|\mathcal{C}_\alpha^-\rangle \to |1\rangle$. Likewise $\tanh(\alpha^2) = \alpha^2 + O(\alpha^6)$ gives $\alpha\sqrt{\tanh(\alpha^2)} = \alpha^2 + O(\alpha^6) \to 0$ and $\alpha\sqrt{\coth(\alpha^2)} = 1 + O(\alpha^4) \to 1$. Hence $c_Z(\alpha) = \frac{1}{2}(\alpha\sqrt{\coth(\alpha^2)} + \alpha\sqrt{\tanh(\alpha^2)}) \to \frac{1}{2}$, $c_Y(\alpha) = \frac{1}{2}(\alpha\sqrt{\coth(\alpha^2)} - \alpha\sqrt{\tanh(\alpha^2)}) \to \frac{1}{2}$, $\eta_{\mathrm{twirl}}(\alpha) = e^{4\alpha^2} \to 1$, and $\eta_{\mathrm{Bloch}}(\alpha) = 1 + e^{4\alpha^2} \to 2$.

## Depends on

- [Worked capstone: orthonormal cat basis, dark code space, and overlap suppression](worked-cat-qubit-dark-space-and-overlap-suppression.md)

## Proof depends on

- [Worked capstone: orthonormal cat basis, dark code space, and overlap suppression](worked-cat-qubit-dark-space-and-overlap-suppression.md)
- [Single-photon loss action and linear phase-flip rate on cat qubits](single-photon-loss-action-and-linear-phase-flip-rate.md)

## Sources

- M. Mirrahimi et al., *Dynamically protected cat-qubits: a new paradigm for universal quantum computation*, New J. Phys. 16 (2014), 045014, Section 2. [https://doi.org/10.1088/1367-2630/16/4/045014](https://doi.org/10.1088/1367-2630/16/4/045014)
- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053, Section II. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053)
