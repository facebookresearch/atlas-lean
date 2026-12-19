# Time-Reversibility and Shadow Energy of Extended-Lagrangian BOMD

Extended-Lagrangian Born-Oppenheimer dynamics, with nuclear forces taken as exact gradients of a shadow potential, conserves an extended shadow energy exactly and is time-reversible, and its symmetric Verlet discretization of the auxiliary electronic variable is time-reversible.

Let $R\in\mathbb{R}^{n}$ be nuclear coordinates with symmetric positive definite mass matrix $M$ and let $\nu\in\mathbb{R}^m$ be an auxiliary electronic variable (for example atomic charges or density-matrix coefficients). Let $U:\mathbb{R}^n\times\mathbb{R}^m\to\mathbb{R}$ be a smooth shadow potential, $Q:\mathbb{R}^n\times\mathbb{R}^m\to\mathbb{R}^m$ a smooth map (the relaxed electronic response to $\nu$), $T$ a symmetric positive definite $m\times m$ matrix, and $\mu,\omega>0$. The extended Lagrangian is

$$
\mathcal L=\tfrac12\dot R^{\mathsf T}M\dot R-U(R,\nu)+\tfrac12\mu\|\dot\nu\|^2-\tfrac12\mu\omega^2\bigl(Q(R,\nu)-\nu\bigr)^{\mathsf T}T\bigl(Q(R,\nu)-\nu\bigr).
$$

Theorem. (i) Along every $C^2$ solution of the Euler-Lagrange equations of $\mathcal L$ the extended shadow energy

$$
E_{\rm sh}=\tfrac12\dot R^{\mathsf T}M\dot R+U(R,\nu)+\tfrac12\mu\|\dot\nu\|^2+\tfrac12\mu\omega^2\bigl(Q-\nu\bigr)^{\mathsf T}T\bigl(Q-\nu\bigr)
$$

is constant, and if $t\mapsto(R(t),\nu(t))$ is a solution then so is $t\mapsto(R(-t),\nu(-t))$. (ii) Let $K$ be any fixed $m\times m$ matrix and $h>0$, and consider the two-step scheme

$$
R_{k+1}-2R_k+R_{k-1}=-h^2M^{-1}\nabla_RU(R_k,\nu_k),\qquad \nu_{k+1}-2\nu_k+\nu_{k-1}=h^2\omega^2K\bigl(Q(R_k,\nu_k)-\nu_k\bigr).
$$

If $(R_k,\nu_k)_{0\le k\le N}$ satisfies it for $1\le k\le N-1$, so does the reversed sequence $(R_{N-k},\nu_{N-k})_{0\le k\le N}$. A scheme that instead sets $\nu_{k+1}$ to a converged ground state started from an extrapolation $\sum_{j\ge0}c_j\nu_{k-j}$ of past values has no such symmetry in general.

## Context

Extended-Lagrangian Born-Oppenheimer molecular dynamics removes the systematic energy drift caused by incomplete self-consistent-field convergence in first-principles molecular dynamics. The shadow formulation makes the forces exact gradients of an approximate potential, so a well-defined energy is conserved without iterating to self-consistency.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (i) is Noether's theorem for time translations: $\mathcal L$ is autonomous and has the form kinetic minus potential with kinetic part quadratic in velocities, so its energy function $\dot R\cdot\partial_{\dot R}\mathcal L+\dot\nu\cdot\partial_{\dot\nu}\mathcal L-\mathcal L$ equals $E_{\rm sh}$ and is conserved; reversibility follows because $\mathcal L$ is even in the velocities. Part (ii) is immediate since each recursion is invariant under exchanging $k+1$ and $k-1$. The physically relevant adiabatic limit $\mu\to0$, in which Niklasson's formulation chooses $K$ as the inverse Jacobian kernel of $Q-\nu$ and the conserved quantity reduces to a shadow energy of the nuclei, requires further sub-lemmas: an averaging argument for the fast auxiliary oscillation and error bounds relating the shadow potential to the exact Born-Oppenheimer energy, quadratic in the residual $Q-\nu$.

## Sources

- A. M. N. Niklasson, Extended Born-Oppenheimer molecular dynamics, Phys. Rev. Lett. 100 (2008) 123004. [doi:10.1103/PhysRevLett.100.123004](https://doi.org/10.1103/PhysRevLett.100.123004)
- A. M. N. Niklasson, Next generation extended Lagrangian first principles molecular dynamics, J. Chem. Phys. 147 (2017) 054103. [doi:10.1063/1.4985893](https://doi.org/10.1063/1.4985893)
