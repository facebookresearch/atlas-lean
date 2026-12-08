# Bias-preserving cat state preparation, measurement, and $X$ gate

Alongside $Z(\theta)$, $\mathrm{CNOT}$, and $\mathrm{CCX}$, stabilized cat qubits support bias-preserving $|+_L\rangle$ and $|0_L\rangle$ preparation, $X$-basis parity and $Z$-basis homodyne readout, and a topological $\pi$-rotation $X = e^{i\pi a^\dagger a}$, supplying all bias-preserving primitives for repetition-cat fault tolerance.

Let $\mathcal{C}_\alpha = \operatorname{span}\{|\mathcal{C}_\alpha^+\rangle, |\mathcal{C}_\alpha^-\rangle\}$ ($\alpha > 0$) be a two-photon-stabilized cat qubit with computational basis $|0_L\rangle \approx |\alpha\rangle$, $|1_L\rangle \approx |-\alpha\rangle$ and Hadamard basis $|+_L\rangle = |\mathcal{C}_\alpha^+\rangle$, $|-_L\rangle = |\mathcal{C}_\alpha^-\rangle$.

**(Theorem, Guillaud–Mirrahimi 2019, Sections III.A and IV.C; Chamberland et al. 2022, Section III).** Each of the following single-mode operations is physically bias-preserving (preserving exponential $O(e^{-2\alpha^2})$ bit-flip suppression):

**(1) Topological $X$ gate.** Adiabatically rotating the stabilization phase $\alpha(t) = e^{i\theta(t)}\alpha$ ($\theta : 0 \to \pi$) under $\mathcal{L}_2(t) = \kappa_2 \mathcal{D}[a^2 - \alpha(t)^2]$ with feedforward Hamiltonian $H_X(t) = -\dot{\theta}(t) a^\dagger a$ transports $|\pm\alpha\rangle \mapsto |\pm e^{i\theta(t)}\alpha\rangle$ and implements $\bar{X} = e^{i\pi a^\dagger a}$ (since $e^{i\pi a^\dagger a}|\pm\alpha\rangle = |\mp\alpha\rangle$ and $e^{i\pi a^\dagger a}|\mathcal{C}_\alpha^\pm\rangle = \pm|\mathcal{C}_\alpha^\pm\rangle$), preserving separation $2\alpha$ at all $t \in [0, T]$.

**(2) Bias-preserving preparations and measurements.**

- *Preparation of $|+_L\rangle$:* Initializing the oscillator in the Fock vacuum $|0\rangle$ (even parity, $\Pi|0\rangle = +|0\rangle$) and turning on $\mathcal{L}_2 = \kappa_2 \mathcal{D}[a^2 - \alpha^2]$ converges deterministically to $|\mathcal{C}_\alpha^+\rangle = |+_L\rangle$ by photon-number parity conservation.
- *Preparation of $|0_L\rangle$:* Displacing $|0\rangle$ to $|\alpha\rangle = D(\alpha)|0\rangle$ yields $|0_L\rangle$ up to $O(e^{-4\alpha^2})$ infidelity.
- *$X$-basis measurement:* Measuring photon-number parity $\Pi = e^{i\pi a^\dagger a}$ distinguishes $|\mathcal{C}_\alpha^+\rangle$ ($+1$) from $|\mathcal{C}_\alpha^-\rangle$ ($-1$).
- *$Z$-basis measurement:* Homodyne detection of the $\hat{q} = (a + a^\dagger)/\sqrt{2}$ quadrature distinguishes $|\alpha\rangle$ (mean $+\sqrt{2}\alpha$) from $|-\alpha\rangle$ (mean $-\sqrt{2}\alpha$) with Gaussian misclassification probability $\frac{1}{2}\operatorname{erfc}(\sqrt{2}\alpha) = O(e^{-2\alpha^2})$.

**(3) Universal fault-tolerant gate set without a physical cat Hadamard.** Together with $Z(\theta)$, $\mathrm{CNOT}$, $\mathrm{CCX}$, and magic-state injection of $|+i_L\rangle$ (or $|+_L\rangle$-assisted teleportation implementing logical $H$ at the encoded repetition-cat level; Guillaud–Mirrahimi 2019, Section IV.C), the bias-preserving native primitives $\{|+_L\rangle, |0_L\rangle, M_X, M_Z, X, Z(\theta), \mathrm{CNOT}, \mathrm{CCX}\}$ suffice for universal fault-tolerant quantum computation without ever executing a direct non-bias-preserving single-mode Hadamard gate.

## Proof sketch

Parity conservation $[a^2 - \alpha^2, \Pi] = 0$ forces $\mathcal{E}_t(|0\rangle\langle 0|)$ to remain in the $+1$ eigenspace of $\Pi$, so the unique steady state in $\mathcal{S}(\mathcal{C}_\alpha)$ with $\operatorname{Tr}(\Pi_+ \rho) = 1$ is $|\mathcal{C}_\alpha^+\rangle\langle\mathcal{C}_\alpha^+|$. Under $e^{i\pi \hat{n}}$, $e^{i\pi \hat{n}}|\alpha\rangle = |-\alpha\rangle$ and $e^{i\pi\hat{n}} a e^{-i\pi\hat{n}} = -a$, so single-photon loss commutes up to a sign with the rotation throughout $[0, T]$. The homodyne quadrature distributions of $|\pm\alpha\rangle$ are Gaussians $\mathcal{N}(\pm\sqrt{2}\alpha, 1/2)$, whose overlap tail above/below $0$ is $\frac{1}{2}\operatorname{erfc}(\sqrt{2}\alpha) \le \frac{1}{2} e^{-2\alpha^2}$.

## Depends on

- [Zeno and adiabatic $Z(\theta)$ rotation on stabilized cat qubits](zeno-and-adiabatic-z-rotation-on-cat-qubits.md)
- [Topological bias-preserving CNOT gate on cat qubits and continuous-variable bypass](topological-bias-preserving-cnot-on-cat-qubits.md)
- [Bias-preserving topological Toffoli gate on cat qubits](bias-preserving-toffoli-gate-on-cat-qubits.md)

## Proof depends on

- [Exact two-dimensional dark code space of two-photon dissipation](../driven-dissipative-and-kerr-cat-qubits/two-photon-dissipation-dark-code-space.md)
- [Zeno and adiabatic $Z(\theta)$ rotation on stabilized cat qubits](zeno-and-adiabatic-z-rotation-on-cat-qubits.md)
- [Topological bias-preserving CNOT gate on cat qubits and continuous-variable bypass](topological-bias-preserving-cnot-on-cat-qubits.md)

## Sources

- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053, Sections III.A and IV.C. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053)
- C. Chamberland et al., *Building a Fault-Tolerant Quantum Computer Using Concatenated Cat Codes*, PRX Quantum 3 (2022), 010329, Section III. [https://doi.org/10.1103/PRXQuantum.3.010329](https://doi.org/10.1103/PRXQuantum.3.010329)
