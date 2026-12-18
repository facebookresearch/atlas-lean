# STIRAP Dark-State Adiabatic Transfer Theorem

In a three-level Lambda system at two-photon resonance, the rotating-wave Hamiltonian has an exact zero-energy dark state with no intermediate-state component; with Stokes before pump and slow enough pulses, population moves completely from the initial to the target state while the intermediate state stays empty.

Let $\hbar>0$. In the basis $|1\rangle,|2\rangle,|3\rangle$ and the rotating frame, with pump Rabi frequency $\Omega_P(t)\ge0$ on $1\leftrightarrow2$, Stokes Rabi frequency $\Omega_S(t)\ge0$ on $2\leftrightarrow3$, two-photon resonance, one-photon detuning $\Delta\in\mathbb R$ and intermediate-state decay rate $\Gamma\ge0$, the (effective, non-Hermitian when $\Gamma>0$) Hamiltonian is

$$
H(t)=\frac{\hbar}{2}\begin{pmatrix}0&\Omega_P(t)&0\\ \Omega_P(t)&2\Delta-i\Gamma&\Omega_S(t)\\ 0&\Omega_S(t)&0\end{pmatrix}.
$$

Define the mixing angle $\theta(t)\in[0,\pi/2]$ by $\tan\theta=\Omega_P/\Omega_S$ whenever $\Omega_0=\sqrt{\Omega_P^2+\Omega_S^2}>0$.

**Theorem.** (i) Whenever $\Omega_0(t)>0$, the vector $|D(t)\rangle=\cos\theta(t)|1\rangle-\sin\theta(t)|3\rangle$ satisfies $H(t)|D(t)\rangle=0$ and $\langle2|D(t)\rangle=0$; for $\Gamma=0$ the other eigenvalues are $\frac{\hbar}{2}\big(\Delta\pm\sqrt{\Delta^2+\Omega_0^2}\big)\ne0$, and for $\Gamma>0$ they have strictly negative imaginary part. (ii) Let $\Omega_P,\Omega_S:[0,1]\to[0,\infty)$ be twice continuously differentiable with $\Omega_0(s)>0$ for all $s\in[0,1]$, $\Omega_P(0)=0$ and $\Omega_S(1)=0$ (Stokes precedes pump, so $\theta$ runs from $0$ to $\pi/2$). For $\tau>0$ let $\psi_\tau$ solve $i\hbar\dot\psi_\tau(t)=H(t/\tau)\psi_\tau(t)$ on $[0,\tau]$ with $\psi_\tau(0)=|1\rangle$. Then for each fixed $\Delta\in\mathbb R$ and $\Gamma\ge0$ there is $C$ independent of $\tau$ with

$$
\big|\langle3|\psi_\tau(\tau)\rangle\big|^2\ge1-\frac{C}{\tau},\qquad \sup_{0\le t\le\tau}\big|\langle2|\psi_\tau(t)\rangle\big|\le\frac{C}{\tau}.
$$

The limit transfer is complete and independent of the pulse shapes, and the intermediate state is unpopulated in the adiabatic limit.

## Context

Stimulated Raman adiabatic passage is the standard method for complete, robust coherent population transfer between molecular vibrational and rotational levels, including the preparation of ultracold ground-state molecules, without losses through a short-lived intermediate state.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (i) is a direct computation: the middle row of $H|D\rangle$ is $\frac{\hbar}{2}(\Omega_P\cos\theta-\Omega_S\sin\theta)=0$, and the characteristic polynomial factors as $\lambda$ times a quadratic whose roots are the bright-state energies. For (ii) apply the adiabatic theorem to the isolated eigenvalue $0$: the spectral gap is bounded below on the compact interval $[0,1]$ because $\Omega_0$ is continuous and positive, and for $\Gamma>0$ the generator is dissipative with the tracked eigenvalue the least damped one, so the Nenciu-Rasche version of the adiabatic theorem for non-self-adjoint generators applies. Because $|D(s)\rangle$ is real and normalized, $\langle D|\partial_sD\rangle=0$ and no geometric phase arises, so $\psi_\tau(\tau s)=e^{i\varphi}|D(s)\rangle+O(1/\tau)$ uniformly in $s$, with $|D(0)\rangle=|1\rangle$ and $|D(1)\rangle=-|3\rangle$. Prerequisites are the Kato adiabatic theorem with $O(1/\tau)$ error and its dissipative extension, continuity of isolated eigenprojections, and the rotating-wave reduction of the three-level dipole Hamiltonian.

## Sources

- [K. Bergmann, H. Theuer, B. W. Shore, Coherent population transfer among quantum states of atoms and molecules, Rev. Mod. Phys. 70, 1003-1025 (1998)](https://doi.org/10.1103/RevModPhys.70.1003)
- [U. Gaubatz, P. Rudecki, S. Schiemann, K. Bergmann, Population transfer between molecular vibrational levels by stimulated Raman scattering with partially overlapping laser fields. A new concept and experimental results, J. Chem. Phys. 92, 5363-5376 (1990)](https://doi.org/10.1063/1.458514)
