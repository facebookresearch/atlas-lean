# Symmetric logarithmic derivative and quantum Fisher information

For a smooth one-parameter family of finite-dimensional density operators $\rho_\theta$ ($\theta \in I \subseteq \mathbb{R}$), the symmetric logarithmic derivative (SLD) $L_\theta$ is a Hermitian operator solving $\partial_\theta \rho_\theta = \frac{1}{2}(\rho_\theta L_\theta + L_\theta \rho_\theta)$, and the quantum Fisher information is $F_Q(\rho_\theta) = \operatorname{Tr}(\rho_\theta L_\theta^2) \ge 0$.

Let $\mathcal{H}$ be a finite-dimensional complex Hilbert space of positive dimension $d \ge 1$, let $I \subseteq \mathbb{R}$ be an open interval, and let $\theta \mapsto \rho_\theta$ be a $C^1$ family of density operators on $\mathcal{H}$. Because $\rho_\theta \ge 0$ for all $\theta \in I$, every vector $|v\rangle \in \ker(\rho_\theta)$ achieves the minimum $0$ of $t \mapsto \langle v | \rho_t | v \rangle$ at $t = \theta$, so $\langle v | \partial_\theta \rho_\theta | w \rangle = 0$ for all $|v\rangle, |w\rangle \in \ker(\rho_\theta)$, guaranteeing that an SLD exists at every $\theta \in I$.

**(1) Symmetric logarithmic derivative.** A Hermitian operator $L_\theta \in \mathcal{L}(\mathcal{H})$ is a *symmetric logarithmic derivative (SLD)* of $\rho_\theta$ at $\theta$ if it satisfies the Lyapunov equation

$$
\frac{\partial \rho_\theta}{\partial \theta} = \frac{1}{2}\bigl(\rho_\theta L_\theta + L_\theta \rho_\theta\bigr).
$$

Writing the spectral decomposition $\rho_\theta = \sum_{j=1}^{d} \lambda_j |\psi_j\rangle\langle\psi_j|$, every solution satisfies $\langle \psi_j | L_\theta | \psi_k \rangle = \frac{2}{\lambda_j + \lambda_k} \langle \psi_j | \partial_\theta \rho_\theta | \psi_k \rangle$ whenever $\lambda_j + \lambda_k > 0$, while its block on $\ker(\rho_\theta) \times \ker(\rho_\theta)$ is arbitrary.

**(2) Quantum Fisher information.** The *quantum Fisher information (QFI)* of $\rho_\theta$ at $\theta$ is

$$
F_Q(\rho_\theta) = \operatorname{Tr}\bigl(\rho_\theta L_\theta^2\bigr) = \operatorname{Tr}\bigl((\partial_\theta \rho_\theta) L_\theta\bigr) = 2 \sum_{\substack{j, k \\ \lambda_j + \lambda_k > 0}} \frac{\bigl|\langle \psi_j | \partial_\theta \rho_\theta | \psi_k \rangle\bigr|^2}{\lambda_j + \lambda_k} \ge 0,
$$

which is independent of the choice of $L_\theta$ on $\ker(\rho_\theta)$. For a pure unitary family $|\psi_\theta\rangle = e^{-i\theta H}|\psi_0\rangle$ with Hermitian generator $H$, $L_\theta = 2i[\rho_\theta, H]$ and $F_Q(|\psi_\theta\rangle\langle\psi_\theta|) = 4 \operatorname{Var}_{|\psi_0\rangle}(H) = 4\bigl(\langle \psi_0 | H^2 | \psi_0 \rangle - \langle \psi_0 | H | \psi_0 \rangle^2\bigr)$.

## Depends on

- [Density matrices, pure states and reduced states](../density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Time evolution by a Hermitian Hamiltonian is unitary](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)

## Proof depends on

- [Density matrices, pure states and reduced states](../density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Sources

- C. W. Helstrom, *Quantum Detection and Estimation Theory*, Academic Press, 1976, Chapter VIII, Section 4.
- S. L. Braunstein and C. M. Caves, *Statistical distance and the geometry of quantum states*, Phys. Rev. Lett. 72 (1994), 3439–3443, equations (5)–(12). <https://doi.org/10.1103/PhysRevLett.72.3439>
- G. Tóth and I. Apellaniz, *Quantum metrology from a quantum information science perspective*, J. Phys. A: Math. Theor. 47 (2014), 424006, Section 2. <https://doi.org/10.1088/1751-8113/47/42/424006>
