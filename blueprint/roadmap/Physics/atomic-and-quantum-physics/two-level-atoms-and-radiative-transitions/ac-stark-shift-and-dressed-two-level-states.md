# Dressed two-level eigenstates and dispersive AC Stark light shift

Diagonalizing the rotating-wave two-level Hamiltonian with detuning $\Delta$ and Rabi coupling $\Omega$ yields dressed eigenenergies $\pm\frac{\hbar}{2}\sqrt{\Delta^2 + |\Omega|^2}$, reducing at large detuning $|\Delta| \gg |\Omega|$ to the dispersive AC Stark light shift $\pm\hbar|\Omega|^2/(4\Delta)$.

**Theorem.** Let $\hbar > 0$, detuning $\Delta = \omega - \omega_0 \in \mathbb{R}$, and complex Rabi coupling $\Omega \in \mathbb{C}$, and consider the rotating-wave Hermitian two-level Hamiltonian

$$
H_R = \frac{\hbar}{2}\begin{pmatrix} -\Delta & \Omega \\ \overline{\Omega} & \Delta \end{pmatrix}.
$$

**1. Dressed-state eigenenergies and avoided crossing.** The eigenvalues of $H_R$ are

$$
E_\pm = \pm\frac{\hbar}{2}\Omega_R, \qquad \Omega_R = \sqrt{\Delta^2 + |\Omega|^2}.
$$

Whenever $\Omega \ne 0$, the two levels exhibit an avoided crossing of minimum splitting $\hbar|\Omega|$ at resonance $\Delta = 0$.

**2. Dispersive AC Stark (light) shift.** Assume $\Delta \ne 0$, with excited bare state $|e\rangle = (1, 0)^\mathsf{T}$ (bare rotating-frame energy $-\frac{\hbar}{2}\Delta$) and ground bare state $|g\rangle = (0, 1)^\mathsf{T}$ (bare rotating-frame energy $+\frac{\hbar}{2}\Delta$). The dressed eigenvalue connecting continuously to $+\frac{\hbar}{2}\Delta$ as $\Omega \to 0$ is $\frac{\hbar}{2}\operatorname{sgn}(\Delta)\Omega_R$, so the ground-state shift $\Delta E_g$ (and opposite excited-state shift $\Delta E_e = -\Delta E_g$) satisfies

$$
\Delta E_g = \frac{\hbar}{2}\Big(\operatorname{sgn}(\Delta)\sqrt{\Delta^2 + |\Omega|^2} - \Delta\Big) = \frac{\hbar|\Omega|^2}{4\Delta} + O\!\left(\frac{\hbar|\Omega|^4}{|\Delta|^3}\right) \qquad (|\Omega| \ll |\Delta|),
$$

and $\Delta E_e = -\Delta E_g$. Thus red detuning ($\Delta = \omega - \omega_0 < 0$) lowers the ground-state energy ($\Delta E_g < 0$, attracting atoms to intensity maxima in an optical dipole trap), while blue detuning ($\Delta > 0$) raises it ($\Delta E_g > 0$).

## Context

Physical mechanism behind optical dipole traps and optical lattices in ultracold AMO physics, linking the rotating-frame Rabi Hamiltonian to conservative light-shift potentials.

## Depends on

- [Rabi formula for a rotating two-level drive](../../quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/two-state-systems/rabi-formula-for-a-rotating-two-level-drive.md)
- [Bloch sphere representation and unitary torque equation of a two-level atom](bloch-sphere-and-unitary-two-level-precession.md)

## Proof depends on

- [Rabi formula for a rotating two-level drive](../../quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/two-state-systems/rabi-formula-for-a-rotating-two-level-drive.md)

## Expansion

Since $\operatorname{tr} H_R = 0$ and $\det H_R = -\frac{\hbar^2}{4}(\Delta^2 + |\Omega|^2)$, the eigenvalues are $\pm\frac{\hbar}{2}\Omega_R$. Rationalizing the difference gives

$$
\operatorname{sgn}(\Delta)\sqrt{\Delta^2 + |\Omega|^2} - \Delta = \frac{|\Omega|^2}{\operatorname{sgn}(\Delta)\sqrt{\Delta^2 + |\Omega|^2} + \Delta} = \frac{|\Omega|^2}{2\Delta}\left(1 + O\!\left(\frac{|\Omega|^2}{\Delta^2}\right)\right)
$$

as $|\Omega|/\Delta \to 0$.

## Sources

- C. Cohen-Tannoudji, J. Dupont-Roc and G. Grynberg, *Atom–Photon Interactions: Basic Processes and Applications* (Wiley, 1992), Chapter VI, [doi.org](https://doi.org/10.1002/9783527617197).
- C. J. Foot, *Atomic Physics* (Oxford University Press, 2005), Section 7.7, pp. 146–148.
