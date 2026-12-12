# Matsubara Dynamics and the Derivation of CMD and RPMD

Restricting the Wigner path-integral form of the Kubo-transformed correlation function to the $M$ smoothest imaginary-time (Matsubara) modes gives a classical dynamics that conserves a complex quantum Boltzmann weight. Mean-field averaging of the non-centroid modes yields centroid molecular dynamics, and a momentum contour shift that removes the phase leads to RPMD.

Fix one degree of freedom with mass $m>0$, inverse temperature $\beta>0$, and a potential $V\in C^2(\mathbb{R})$ bounded below. For an odd integer $M=2\bar M+1$ let $\omega_n=2\pi n/(\beta\hbar)$ for $n=-\bar M,\dots,\bar M$, and represent smooth imaginary-time paths on $[0,\beta\hbar]$ as

$$
q(\tau)=Q_0+\sqrt2\sum_{n=1}^{\bar M}\bigl(Q_n\sin(\omega_n\tau)+Q_{-n}\cos(\omega_n\tau)\bigr),
$$

with real coordinates $\mathbf{Q}=(Q_n)$ and conjugate momenta $\mathbf{P}=(P_n)$; $Q_0$ is the centroid. Define the Matsubara potential, Hamiltonian and phase

$$
U_M(\mathbf{Q})=\frac{1}{\beta\hbar}\int_0^{\beta\hbar}V(q(\tau))\,d\tau,\qquad H_M=\sum_n\frac{P_n^2}{2m}+U_M(\mathbf{Q}),\qquad\theta_M=\sum_n\omega_nP_nQ_{-n}.
$$

Matsubara dynamics is the Hamiltonian flow $\Phi^M_t$ of $H_M$. For position-dependent observables $A,B$, with $A(\mathbf{Q})=\frac1{\beta\hbar}\int_0^{\beta\hbar}A(q(\tau))\,d\tau$ and likewise for $B$, the Matsubara correlation function is

$$
C^{[M]}_{AB}(t)=\frac{\int A(\mathbf{Q})\,e^{-\beta(H_M-\mathrm{i}\theta_M)}\,B(\mathbf{Q}_t)\,d\mathbf{P}\,d\mathbf{Q}}{\int e^{-\beta(H_M-\mathrm{i}\theta_M)}\,d\mathbf{P}\,d\mathbf{Q}},\qquad(\mathbf{P}_t,\mathbf{Q}_t)=\Phi^M_t(\mathbf{P},\mathbf{Q}).
$$

**Theorem.** (a) Both $H_M$ and $\theta_M$ are conserved by $\Phi^M_t$, so the complex density $e^{-\beta(H_M-\mathrm{i}\theta_M)}$ is invariant under Matsubara dynamics.

(b) For bounded continuous $A,B$, $C^{[M]}_{AB}(0)\to K_{AB}(0)$ as $M\to\infty$, where $K_{AB}$ is the exact Kubo-transformed correlation function.

(c) If $V(q)=\frac12m\omega^2q^2$ and $A,B$ are linear in $q$, then $C^{[M]}_{AB}(t)=K_{AB}(t)$ for all $t$ and all odd $M\ge1$.

(d) *CMD.* Replacing the force on the centroid by its conditional average over the non-centroid modes under the complex density at fixed $(P_0,Q_0)$ gives the force $-\partial_{Q_0}F_M(Q_0)$, where $e^{-\beta F_M(Q_0)}\propto\int e^{-\beta(H_M-\mathrm{i}\theta_M)}\,d\mathbf{P}'\,d\mathbf{Q}'$ over the non-centroid variables. The resulting centroid dynamics is centroid molecular dynamics on the Matsubara centroid potential of mean force.

(e) *RPMD.* Under the momentum shift $P_n\mapsto P_n+\mathrm{i}m\omega_nQ_{-n}$,

$$
H_M-\mathrm{i}\theta_M\ \longmapsto\ R_M=\sum_n\frac{P_n^2}{2m}+\sum_n\frac m2\omega_n^2Q_n^2+U_M(\mathbf{Q}),
$$

the ring-polymer Hamiltonian restricted to Matsubara modes. Discarding the imaginary part of the transformed Liouvillian leaves the real Hamiltonian flow of $R_M$, which is RPMD in these modes. In the harmonic case the discarded terms do not affect correlations of linear observables, so CMD and RPMD inherit the exactness of (c).

## Context

Matsubara dynamics puts classical Boltzmann-conserving approximations to quantum dynamics on a common footing. It explains why centroid molecular dynamics and ring-polymer molecular dynamics share their $t=0$ and harmonic exactness, and why they differ in anharmonic systems.

## Depends on

None.

## Proof depends on

None.

## Expansion

For (a), $\theta_M$ is the generator of imaginary-time translations $\tau\mapsto\tau+s$, under which $U_M$ is invariant; by Noether's theorem $\{\theta_M,H_M\}=0$, and the Hamiltonian flow preserves phase-space volume. For (b), integrate out the momenta (Gaussian in $P_n$ with a linear imaginary term), recover the Fourier-truncated imaginary-time path integral, and pass to the limit with Feynman-Kac and Fourier convergence of Brownian-bridge paths. For (c), quadratic potentials make the Wigner-Moyal Liouvillian exactly classical. Part (e) is completing the square in each $P_n$ using $\omega_{-n}=-\omega_n$. Prerequisites: the Wigner phase-space representation of Kubo correlation functions, Fourier truncation of Brownian-bridge path integrals, contour shifts for Gaussian integrals with polynomially bounded integrands, and conditional expectations under complex weights.

## Sources

- T. J. H. Hele, M. J. Willatt, A. Muolo, S. C. Althorpe, Boltzmann-conserving classical dynamics in quantum time-correlation functions: Matsubara dynamics, J. Chem. Phys. 142 (2015) 134103. [doi:10.1063/1.4916311](https://doi.org/10.1063/1.4916311)
- T. J. H. Hele, M. J. Willatt, A. Muolo, S. C. Althorpe, Communication: Relation of centroid molecular dynamics and ring-polymer molecular dynamics to exact quantum dynamics, J. Chem. Phys. 142 (2015) 191101. [doi:10.1063/1.4921234](https://doi.org/10.1063/1.4921234)
