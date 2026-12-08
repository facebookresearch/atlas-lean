# Zeno and adiabatic $Z(\theta)$ rotation on stabilized cat qubits

Driving a stabilized cat qubit with a weak resonant linear drive $H_Z = \varepsilon_Z(a + a^\dagger)$ ($|\varepsilon_Z| \ll 4\kappa_2|\alpha|^2$ or $4 K |\alpha|^2$) projects under quantum Zeno dynamics to $P_{\mathcal{C}_\alpha} H_Z P_{\mathcal{C}_\alpha} = 2\alpha\varepsilon_Z \bar{Z} + O(\alpha\varepsilon_Z e^{-4\alpha^2})$, implementing a bias-preserving continuous $Z(\theta)$ rotation.

Let $\alpha > 0$ be real, let $\mathcal{C}_\alpha = \operatorname{span}\{|\mathcal{C}_\alpha^+\rangle, |\mathcal{C}_\alpha^-\rangle\}$ be stabilized by $\mathcal{L}_2 = \kappa_2 \mathcal{D}[a^2 - \alpha^2]$ ($\kappa_2 > 0$) or by $H_K = -K(a^{\dagger 2} - \alpha^2)(a^2 - \alpha^2)$ ($K > 0$), and apply the resonant single-photon drive Hamiltonian

$$
H_Z = \varepsilon_Z (a + a^\dagger), \qquad \varepsilon_Z \in \mathbb{R}.
$$

**(Theorem, Mirrahimi et al. 2014; Guillaud–Mirrahimi 2019; Grimm et al. 2020).**

**(1) Exact Zeno projection onto $\mathcal{C}_\alpha$.** The orthogonal projection of $H_Z$ onto the cat code space $\mathcal{C}_\alpha$ is strictly proportional to the logical Pauli operator $\bar{Z} = |\mathcal{C}_\alpha^+\rangle\langle\mathcal{C}_\alpha^-| + |\mathcal{C}_\alpha^-\rangle\langle\mathcal{C}_\alpha^+|$ with zero $\bar{X}$ or $\bar{Y}$ components:

$$
P_{\mathcal{C}_\alpha} H_Z P_{\mathcal{C}_\alpha} = \frac{2 \alpha \varepsilon_Z}{\sqrt{1 - e^{-4\alpha^2}}}\, \bar{Z} = 2\alpha\varepsilon_Z\bigl(1 + O(e^{-4\alpha^2})\bigr)\,\bar{Z}.
$$

**(2) Bias-preserving continuous $Z(\theta)$ gate.** For any target rotation angle $\theta \in \mathbb{R}$, evolving under $\mathcal{L}_2 - i[H_Z, \cdot]$ (or $H_K + H_Z$) for duration $T > 0$ satisfying $2\alpha\varepsilon_Z T (1 - e^{-4\alpha^2})^{-1/2} = \theta / 2$ in the Zeno/adiabatic regime $|\varepsilon_Z| \ll 4 \kappa_2 \alpha^2$ (for dissipative cats, where the displaced excited-state decay rate is $4\kappa_2\alpha^2$) or $|\varepsilon_Z| \ll 4 K \alpha^2$ (for Kerr cats, where the spectral gap is $\Delta_{\mathrm{gap}} \approx 4 K \alpha^2$) implements the logical rotation

$$
Z(\theta) = \exp\!\left(-i \frac{\theta}{2} \bar{Z}\right)
$$

while commuting with single-photon loss $P_{\mathcal{C}_\alpha} a P_{\mathcal{C}_\alpha} \propto \bar{Z} + O(e^{-2\alpha^2})$ at every intermediate time $t \in [0, T]$, thereby preserving the exponential bit-flip suppression of the idling cat qubit.

## Proof sketch

From the exact single-photon action $P_{\mathcal{C}_\alpha} a P_{\mathcal{C}_\alpha} = c_Z(\alpha)\bar{Z} - i c_Y(\alpha)\bar{Y}$ with real $c_Z(\alpha) = \alpha / \sqrt{1 - e^{-4\alpha^2}}$ and $c_Y(\alpha) = \alpha e^{-2\alpha^2}/\sqrt{1 - e^{-4\alpha^2}}$, taking the Hermitian adjoint gives $P_{\mathcal{C}_\alpha} a^\dagger P_{\mathcal{C}_\alpha} = c_Z(\alpha)\bar{Z} + i c_Y(\alpha)\bar{Y}$. Adding the two cancels the $\bar{Y}$ term identically, leaving $P_{\mathcal{C}_\alpha}(a + a^\dagger)P_{\mathcal{C}_\alpha} = 2 c_Z(\alpha)\bar{Z}$. By dissipative quantum Zeno dynamics (respectively, first-order degenerate perturbation theory inside $\ker(H_K)$), the leading effective generator inside $\mathcal{C}_\alpha$ is $-i[2\alpha\varepsilon_Z (1 - e^{-4\alpha^2})^{-1/2}\bar{Z}, \cdot]$, which commutes with $\bar{Z}$ at all times.

## Depends on

- [Bias-preserving quantum gate and continuous evolution](bias-preserving-quantum-gate-and-channel.md)
- [Quantum Zeno dynamics and projected unitary evolution](../../../quantum-operations/open-quantum-systems-and-lindblad-dynamics/quantum-zeno-dynamics-and-projected-evolution.md)
- [Exact two-dimensional dark code space of two-photon dissipation](../driven-dissipative-and-kerr-cat-qubits/two-photon-dissipation-dark-code-space.md)
- [Kerr-cat Hamiltonian and exact two-fold degenerate cat manifold](../driven-dissipative-and-kerr-cat-qubits/kerr-cat-hamiltonian-and-degenerate-ground-manifold.md)

## Proof depends on

- [Quantum Zeno dynamics and projected unitary evolution](../../../quantum-operations/open-quantum-systems-and-lindblad-dynamics/quantum-zeno-dynamics-and-projected-evolution.md)
- [Single-photon loss action and linear phase-flip rate on cat qubits](../driven-dissipative-and-kerr-cat-qubits/single-photon-loss-action-and-linear-phase-flip-rate.md)

## Sources

- M. Mirrahimi et al., *Dynamically protected cat-qubits: a new paradigm for universal quantum computation*, New J. Phys. 16 (2014), 045014, Section 3.1. [https://doi.org/10.1088/1367-2630/16/4/045014](https://doi.org/10.1088/1367-2630/16/4/045014)
- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053, Section III.A. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053)
- A. Grimm et al., *Stabilization and operation of a Kerr-cat qubit*, Nature 584 (2020), 205–209. [https://doi.org/10.1038/s41586-020-2587-z](https://doi.org/10.1038/s41586-020-2587-z)
