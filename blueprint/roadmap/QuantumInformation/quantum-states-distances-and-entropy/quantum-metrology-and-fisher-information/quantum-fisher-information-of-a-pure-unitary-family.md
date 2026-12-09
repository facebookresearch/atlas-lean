# Quantum Fisher information of a pure unitary family

For a pure unitary family $|\psi_\theta\rangle = e^{-i\theta H}|\psi_0\rangle$, the quantum Fisher information is four times the variance of the generator: $F_Q = 4\operatorname{Var}_{|\psi_0\rangle}(H)$.

Let $\mathcal{H}$ be a finite-dimensional complex Hilbert space, let $H$ be a Hermitian operator on $\mathcal{H}$, let $|\psi_0\rangle \in \mathcal{H}$ be a unit vector, and let $\rho_\theta = |\psi_\theta\rangle\langle\psi_\theta|$ with $|\psi_\theta\rangle = e^{-i\theta H}|\psi_0\rangle$ ($\theta \in \mathbb{R}$).

**Theorem.** $L_\theta = 2i[\rho_\theta, H]$ is a symmetric logarithmic derivative of $\rho_\theta$, and

$$
F_Q(\rho_\theta) = 4 \operatorname{Var}_{|\psi_0\rangle}(H) = 4\bigl(\langle \psi_0 | H^2 | \psi_0 \rangle - \langle \psi_0 | H | \psi_0 \rangle^2\bigr)
$$

for every $\theta \in \mathbb{R}$.

## Proof sketch

Since $\rho_\theta^2 = \rho_\theta$, differentiating gives $\partial_\theta \rho_\theta = \rho_\theta (\partial_\theta \rho_\theta) + (\partial_\theta \rho_\theta) \rho_\theta$, so $L_\theta = 2\partial_\theta \rho_\theta = 2i[\rho_\theta, H]$ solves the Lyapunov equation. Then $\operatorname{Tr}(\rho_\theta L_\theta^2) = 4\langle \psi_\theta | H^2 | \psi_\theta \rangle - 4\langle \psi_\theta | H | \psi_\theta \rangle^2$, and conjugation by $e^{-i\theta H}$ leaves both terms unchanged.

## Depends on

- [Symmetric logarithmic derivative and quantum Fisher information](symmetric-logarithmic-derivative-and-quantum-fisher-information.md)
- [Time evolution by a Hermitian Hamiltonian is unitary](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)

## Proof depends on

- [Symmetric logarithmic derivative and quantum Fisher information](symmetric-logarithmic-derivative-and-quantum-fisher-information.md)

## Sources

- S. L. Braunstein and C. M. Caves, *Statistical distance and the geometry of quantum states*, Phys. Rev. Lett. 72 (1994), 3439–3443, equations (5)–(12). <https://doi.org/10.1103/PhysRevLett.72.3439>
- G. Tóth and I. Apellaniz, *Quantum metrology from a quantum information science perspective*, J. Phys. A: Math. Theor. 47 (2014), 424006, Section 2. <https://doi.org/10.1088/1751-8113/47/42/424006>
