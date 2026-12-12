# Reptation Quantum Monte Carlo Gives Unbiased Ground-State Averages

Reptation quantum Monte Carlo samples fixed-length imaginary-time paths by a single detailed-balance Markov chain. As the path length grows, the path midpoint is distributed as $|\Psi_0|^2$, giving pure ground-state expectations and imaginary-time correlations without mixed estimators or population control.

Let $\Omega\subseteq\mathbb{R}^{dn}$ be open and connected, and let $\hat H=-\frac{\hbar^2}{2m}\Delta+U$ be self-adjoint on $L^2(\Omega)$ (with Dirichlet conditions on $\partial\Omega$), bounded below, with a nondegenerate isolated ground state $\Psi_0>0$ of energy $E_0$ and spectral gap $g>0$. In the fermionic fixed-node setting, $\Omega$ is a nodal pocket of a trial function and $\Psi_0$, $E_0$ are the fixed-node ground state and energy. Let $\Psi_T\in L^2(\Omega)$ be positive on $\Omega$, so that $\langle\Psi_T,\Psi_0\rangle>0$. Fix $\tau>0$, an even integer $L\ge2$, a reference energy $E_T\in\mathbb{R}$, and the kernel $G_\tau(R,R')$ of $e^{-\tau(\hat H-E_T)}$, assumed symmetric, positive and continuous on $\Omega\times\Omega$. On paths $X=(R_0,\dots,R_L)\in\Omega^{L+1}$ define the probability density

$$
\Pi_L(X)=\frac{1}{\mathcal{Z}_L}\Psi_T(R_0)\Bigl(\prod_{k=1}^LG_\tau(R_k,R_{k-1})\Bigr)\Psi_T(R_L),
$$

where $\mathcal{Z}_L$ is the normalizing constant. Reptation moves delete $R_0$ (or $R_L$), append a new endpoint at the other end drawn from a proposal density $q$, and accept with the Metropolis-Hastings probability for $\Pi_L$.

**Theorem.** (a) The reptation chain, with the direction of growth chosen with probability $\frac12$ each, satisfies detailed balance with respect to $\Pi_L$. If the proposal is positive on $\Omega$, the chain is $\Pi_L$-irreducible, so $\Pi_L$ is its unique stationary distribution and ergodic averages converge to $\Pi_L$-expectations.

(b) The marginal density of the midpoint $R_{L/2}$ under $\Pi_L$ is

$$
\pi^{\mathrm{mid}}_L(R)=\frac{\bigl(e^{-L\tau(\hat H-E_T)/2}\Psi_T\bigr)(R)^2}{\bigl\|e^{-L\tau(\hat H-E_T)/2}\Psi_T\bigr\|^2},
$$

and $\pi^{\mathrm{mid}}_L\to\Psi_0^2/\|\Psi_0\|^2$ in $L^1(\Omega)$ as $L\to\infty$, with error $O(e^{-gL\tau/2})$. Hence for bounded measurable $A$, $\mathbb{E}_{\Pi_L}[A(R_{L/2})]\to\langle\Psi_0,A\Psi_0\rangle/\langle\Psi_0,\Psi_0\rangle$.

(c) For bounded measurable $A,B$ and a fixed integer $j\ge0$, with $L$ even and $L/2\ge j$,

$$
\mathbb{E}_{\Pi_L}\bigl[A(R_{L/2})B(R_{L/2+j})\bigr]\to\frac{\langle\Psi_0,Ae^{-j\tau(\hat H-E_0)}B\Psi_0\rangle}{\langle\Psi_0,\Psi_0\rangle}\qquad(L\to\infty),
$$

and the endpoint average of the local energy $\hat H\Psi_T/\Psi_T$ at $R_0$ converges to $E_0$ whenever that local energy is $\Pi_L$-integrable.

## Context

Diffusion Monte Carlo naturally yields only mixed estimators and needs population control, which introduces bias. Reptation quantum Monte Carlo removes both limitations, giving pure expectation values of operators that do not commute with the Hamiltonian, and imaginary-time correlation functions, from a single Markov chain.

## Depends on

None.

## Proof depends on

None.

## Expansion

Detailed balance in (a) is the standard Metropolis-Hastings construction once the forward and reverse reptation moves are paired, with the slithering direction chosen symmetrically. Irreducibility follows from positivity of the kernel and the proposal. For (b), integrating out $R_0,\dots,R_{L/2-1}$ and $R_{L/2+1},\dots,R_L$ with the semigroup property of $G_\tau$ produces two copies of $e^{-L\tau(\hat H-E_T)/2}\Psi_T$, by symmetry of the kernel. The spectral theorem with gap $g$ gives $e^{-t\hat H}\Psi_T/\|e^{-t\hat H}\Psi_T\|\to\Psi_0/\|\Psi_0\|$ in $L^2$ at rate $e^{-gt}$, and squares of $L^2$-convergent sequences converge in $L^1$. Part (c) is the same computation with an inserted operator, and the endpoint statement uses the symmetry of $\hat H$ and $\langle\Psi_T,\hat He^{-t\hat H}\Psi_T\rangle/\langle\Psi_T,e^{-t\hat H}\Psi_T\rangle\to E_0$. Prerequisites: semigroup kernels for Schrödinger operators with Dirichlet conditions, Metropolis-Hastings detailed balance and the ergodic theorem for Harris chains, and spectral-gap convergence of the imaginary-time semigroup.

## Sources

- S. Baroni, S. Moroni, Reptation quantum Monte Carlo: A method for unbiased ground-state averages and imaginary-time correlations, Phys. Rev. Lett. 82 (1999) 4745-4748. [doi:10.1103/PhysRevLett.82.4745](https://doi.org/10.1103/PhysRevLett.82.4745)
