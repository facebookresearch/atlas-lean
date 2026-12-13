# Kramers' degeneracy theorem for odd-electron molecular systems

If a self-adjoint Hamiltonian commutes with an antiunitary time-reversal operator $\Theta$ satisfying $\Theta^2=-I$, then $\psi$ and $\Theta\psi$ are orthogonal eigenvectors for the same eigenvalue, and every eigenvalue has even or infinite multiplicity. This applies to every molecule with an odd number of electrons in zero magnetic field.

Let $\mathcal H$ be a complex Hilbert space with inner product $\braket{\cdot,\cdot}$ and let $\Theta:\mathcal H\to\mathcal H$ be antiunitary: bijective, $\Theta(a\psi+b\varphi)=\bar a\,\Theta\psi+\bar b\,\Theta\varphi$ and $\braket{\Theta\psi,\Theta\varphi}=\braket{\varphi,\psi}$ for all $\psi,\varphi\in\mathcal H$ and $a,b\in\mathbb C$. Assume $\Theta^2=-I$. Let $H$ be a self-adjoint operator with $\Theta\,\mathcal D(H)=\mathcal D(H)$ and $H\Theta\psi=\Theta H\psi$ for $\psi\in\mathcal D(H)$. Then:

1. for every $\psi\in\mathcal H$, $\braket{\psi,\Theta\psi}=0$ and $\|\Theta\psi\|=\|\psi\|$;
2. if $H\psi=E\psi$ with $\psi\ne0$, then $\Theta\psi$ is an eigenvector for the same $E$, linearly independent of $\psi$;
3. every eigenspace $\ker(H-E)$ is $\Theta$-invariant and its complex dimension is even or infinite.

Molecular case: for $N$ electrons with clamped nuclei on $\mathcal H_N=\bigwedge^N L^2(\mathbb R^3;\mathbb C^2)$, take $(\Theta\psi)(x_1,\dots,x_N)=(i\sigma_y)^{\otimes N}\,\overline{\psi(x_1,\dots,x_N)}$, where $i\sigma_y$, the real $2\times2$ matrix with rows $(0,1)$ and $(-1,0)$, acts on each spin factor. It preserves antisymmetry, is antiunitary, and $\Theta^2=(-1)^N I$. It commutes with the clamped-nuclei Coulomb Hamiltonian and with time-reversal-invariant spin terms such as spin–orbit coupling, but not with Zeeman terms of an external magnetic field. Hence, for $N$ odd and no magnetic field, at every nuclear configuration every discrete eigenvalue of such an electronic Hamiltonian has even multiplicity, and every eigenvalue has even or infinite multiplicity.

## Context

Undergraduate/graduate quantum chemistry. Kramers degeneracy explains why odd-electron molecules and ions keep doubly degenerate levels under any electrostatic perturbation, why such doublets are exempt from Jahn–Teller distortion, and why their splitting requires a magnetic field (electron paramagnetic resonance). For an even number of electrons $\Theta^2=I$ and no such degeneracy is forced.

## Depends on

- [Clamped-nuclei electronic Hamiltonian](../molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)

## Proof depends on

- [Clamped-nuclei electronic Hamiltonian](../molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)

## Expansion

Apply $\braket{\Theta\psi,\Theta\varphi}=\braket{\varphi,\psi}$ with $\varphi=\Theta\psi$: $\braket{\Theta\psi,-\psi}=\braket{\Theta\psi,\psi}$, so $\braket{\Theta\psi,\psi}=0$. Since $E$ is real, $H\Theta\psi=\Theta(E\psi)=E\,\Theta\psi$. For evenness, pick a unit vector $\psi_1$ in a finite-dimensional eigenspace $W$; $W_1=\operatorname{span}\{\psi_1,\Theta\psi_1\}$ is two-dimensional and $\Theta$-invariant because $\Theta(a\psi_1+b\Theta\psi_1)=\bar a\Theta\psi_1-\bar b\psi_1$. Its orthogonal complement in $W$ is $\Theta$-invariant: for $\varphi\perp W_1$ and $w\in W_1$, $\braket{\Theta\varphi,w}=\braket{\Theta\varphi,\Theta(-\Theta w)}=-\braket{\Theta w,\varphi}=0$. Induction on $\dim W$ finishes. For the molecular case, check $\overline{(i\sigma_y)}=i\sigma_y$ and $(i\sigma_y)^2=-1$, that $\Theta$ commutes with permutations of the electrons, and that complex conjugation reverses momentum while $(i\sigma_y)\bar\sigma(i\sigma_y)^{-1}=-\sigma$ reverses spin. A good expansion adds pages for antiunitary operators on a complex Hilbert space, for the commutation of an antiunitary operator with an unbounded self-adjoint operator (domain invariance and $H\Theta=\Theta H$ on the domain), for the time-reversal operator on the spin-dependent $N$-electron space, and for its commutation with the clamped-nuclei Hamiltonian.

## Sources

- Martin J. Klein, *On a Degeneracy Theorem of Kramers*, American Journal of Physics 20 (2) (1952) 65–71, <https://doi.org/10.1119/1.1933118>.
