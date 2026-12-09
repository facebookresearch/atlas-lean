# Bloch sphere representation and unitary torque equation of a two-level atom

Every two-level density matrix $\rho$ corresponds bijectively to a real Bloch vector $\mathbf{u}$ in the closed unit ball $|\mathbf{u}| \le 1$, and unitary evolution under a Pauli Hamiltonian is equivalent to rigid precession $\dot{\mathbf{u}} = \boldsymbol{\Omega}_{\mathrm{eff}}\times\mathbf{u}$.

**Theorem.** Let $\sigma_x, \sigma_y, \sigma_z$ be the Pauli matrices and let $\mathcal{D}_2$ be the set of $2\times 2$ complex density matrices ($\rho^\dagger = \rho$, $\rho \ge 0$, $\operatorname{tr}\rho = 1$).

**1. Bloch ball bijection.** The map $\rho \mapsto \mathbf{u}$ with components $u_j = \operatorname{tr}(\rho\sigma_j)$ ($j \in \{x, y, z\}$) is a real-affine bijection from $\mathcal{D}_2$ onto the closed unit ball $\{\mathbf{u} \in \mathbb{R}^3 : |\mathbf{u}| \le 1\}$, with inverse

$$
\rho = \frac{1}{2}\big(I_2 + \mathbf{u}\cdot\boldsymbol{\sigma}\big), \qquad \operatorname{tr}(\rho^2) = \frac{1 + |\mathbf{u}|^2}{2}.
$$

In particular, $\rho$ is a pure state ($\rho^2 = \rho$) if and only if $\mathbf{u}$ lies on the unit **Bloch sphere** $|\mathbf{u}| = 1$.

**2. Unitary Bloch precession.** Let $\hbar > 0$ and let $H_R(t)$ be a continuous Hermitian two-level Hamiltonian of the form

$$
H_R(t) = \frac{\hbar}{2}\big(\Omega_0(t) I_2 + \boldsymbol{\Omega}_{\mathrm{eff}}(t)\cdot\boldsymbol{\sigma}\big)
$$

with real effective rotation vector $\boldsymbol{\Omega}_{\mathrm{eff}}(t) \in \mathbb{R}^3$ (for a rotating-wave driven two-level atom with real Rabi frequency $\Omega$ and detuning $\Delta = \omega - \omega_0$, $\boldsymbol{\Omega}_{\mathrm{eff}} = (\Omega, 0, -\Delta)$). Then a $C^1$ curve $\rho(t) \in \mathcal{D}_2$ solves the von Neumann equation $i\hbar\dot\rho = [H_R(t), \rho]$ if and only if its Bloch vector obeys

$$
\frac{d\mathbf{u}}{dt} = \boldsymbol{\Omega}_{\mathrm{eff}}(t) \times \mathbf{u}(t).
$$

Consequently $|\mathbf{u}(t)|$ is conserved under unitary evolution, and for constant $\boldsymbol{\Omega}_{\mathrm{eff}} = (\Omega, 0, -\Delta)$ starting at the south pole $\mathbf{u}(0) = (0, 0, -1)$ (ground state), rigid rotation about $\boldsymbol{\Omega}_{\mathrm{eff}}$ at rate $\Omega_R = \sqrt{\Omega^2 + \Delta^2}$ yields the Rabi excited-state population $\rho_{ee}(t) = (\Omega/\Omega_R)^2\sin^2(\Omega_R t / 2)$.

## Context

Geometric framework unifying optical two-level Rabi oscillations, Ramsey interferometry, and spin-1/2 Larmor precession on the Bloch sphere.

## Depends on

- [Rabi formula for a rotating two-level drive](../../quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/two-state-systems/rabi-formula-for-a-rotating-two-level-drive.md)
- [Precession of a spin one-half in a uniform magnetic field](../../quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/spin-half-rotations/spin-precession-in-a-uniform-magnetic-field.md)

## Proof depends on

- [Rabi formula for a rotating two-level drive](../../quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/two-state-systems/rabi-formula-for-a-rotating-two-level-drive.md)
- [Precession of a spin one-half in a uniform magnetic field](../../quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/spin-half-rotations/spin-precession-in-a-uniform-magnetic-field.md)

## Expansion

Since $\{I_2, \sigma_x, \sigma_y, \sigma_z\}$ is an orthogonal basis of Hermitian $2\times 2$ matrices with $\operatorname{tr}(\sigma_j\sigma_k) = 2\delta_{jk}$, every unit-trace Hermitian matrix has the unique form $\frac{1}{2}(I_2 + \mathbf{u}\cdot\boldsymbol{\sigma})$ with eigenvalues $\frac{1}{2}(1 \pm |\mathbf{u}|)$, which are nonnegative iff $|\mathbf{u}| \le 1$. Substituting into $i\hbar\dot\rho = [H_R, \rho]$ and using $[\sigma_a, \sigma_b] = 2i\varepsilon_{abc}\sigma_c$ gives $\dot{\mathbf{u}} = \boldsymbol{\Omega}_{\mathrm{eff}}\times\mathbf{u}$.

## Sources

- R. P. Feynman, F. L. Vernon Jr. and R. W. Hellwarth, "Geometrical Representation of the Schrödinger Equation for Solving Maser Problems", *Journal of Applied Physics* 28, 49–52 (1957), [doi.org](https://doi.org/10.1063/1.1722572).
- C. J. Foot, *Atomic Physics* (Oxford University Press, 2005), Section 7.3, pp. 131–137.
- L. Allen and J. H. Eberly, *Optical Resonance and Two-Level Atoms* (Wiley, 1975; Dover, 1987), Chapter 2.
