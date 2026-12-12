# Bornemann-Schutte Adiabatic Error Bound for Car-Parrinello Dynamics

Under a uniform spectral gap along the Born-Oppenheimer trajectory and well-prepared electronic initial data, Car-Parrinello nuclei with fictitious electron mass $\mu$ stay within $O(\mu^{1/2})$ of the Born-Oppenheimer trajectory on fixed finite time intervals.

Let $x\in\mathbb{R}^n$ denote nuclear coordinates with symmetric positive definite mass matrix $M$, and let $x\mapsto \mathsf H(x)$ be a smooth map into Hermitian $N\times N$ matrices (a Galerkin electronic Hamiltonian). Fix $1\le k<N$, let $\lambda_1(x)\le\dots\le\lambda_N(x)$ be the eigenvalues, $P(x)$ the spectral projector onto the $k$ lowest, and $E_{\rm BO}(x)=\operatorname{tr}(P(x)\mathsf H(x))$. The Born-Oppenheimer dynamics is $M\ddot x=-\nabla E_{\rm BO}(x)$. The Car-Parrinello dynamics for orbitals $\psi=(\psi_1,\dots,\psi_k)$ in $\mathbb{C}^N$ is

$$
M\ddot x=-\nabla_x\sum_{j=1}^{k}\langle\psi_j,\mathsf H(x)\psi_j\rangle,\qquad \mu\ddot\psi_j=-\mathsf H(x)\psi_j+\sum_{l=1}^{k}\Lambda_{jl}\psi_l,\qquad \langle\psi_j,\psi_l\rangle=\delta_{jl},
$$

with Hermitian Lagrange multipliers $\Lambda$ enforcing orthonormality.

Theorem. Let $x_{\rm BO}$ be a Born-Oppenheimer solution on $[0,T]$ and assume a uniform gap: there are $\delta>0$ and a neighbourhood $\mathcal U$ of $\{x_{\rm BO}(t):0\le t\le T\}$ with $\lambda_{k+1}(x)-\lambda_k(x)\ge\delta$ for $x\in\mathcal U$. Take initial data $x(0)=x_{\rm BO}(0)$, $\dot x(0)=\dot x_{\rm BO}(0)$, $\psi(0)$ an orthonormal basis of the range of $P(x(0))$, and $\dot\psi(0)$ tangent to the orthonormality constraint with $\|\dot\psi(0)\|\le c$ independent of $\mu$. Then there are $\mu_0>0$ and $C$, depending on $T$, $\delta$, $c$, $M$ and bounds on $\mathsf H$ and its first two derivatives on $\mathcal U$, such that for $0<\mu\le\mu_0$ the Car-Parrinello solution exists on $[0,T]$ and

$$
\max_{0\le t\le T}\|x_\mu(t)-x_{\rm BO}(t)\|\le C\mu^{1/2}.
$$

## Context

Car-Parrinello dynamics avoids solving the electronic ground-state problem at every step by giving orbitals a fictitious mass. This theorem identifies the spectral gap as the condition under which it faithfully reproduces Born-Oppenheimer dynamics, explaining its known failures for metals and near conical intersections.

## Depends on

None.

## Proof depends on

None.

## Expansion

The proof treats the electronic equation as a singularly perturbed second-order system with fast frequencies of order $(\delta/\mu)^{1/2}$ transverse to the occupied subspace. An energy argument shows that the fictitious kinetic energy and the deviation of the orbital span from the range of $P(x_\mu(t))$ remain $O(\mu^{1/2})$ under the gap condition, using that the constrained electronic Hessian is bounded below by $\delta$ in transverse directions. The forces on the nuclei then differ from $-\nabla E_{\rm BO}$ by a rapidly oscillating term of size $O(1)$ plus $O(\mu^{1/2})$, and averaging of the oscillatory term over the fast time scale gives an $O(\mu^{1/2})$ contribution, after which Gronwall's lemma closes the estimate. Needed sub-lemmas are smoothness of $P(x)$ under the gap (Riesz projector), the energy identity of Car-Parrinello dynamics, and an integration-by-parts averaging lemma for oscillatory forcing.

## Sources

- F. A. Bornemann, C. Schutte, A mathematical investigation of the Car-Parrinello method, Numer. Math. 78 (1998) 359-376. [doi:10.1007/s002110050316](https://doi.org/10.1007/s002110050316)
- G. Pastore, E. Smargiassi, F. Buda, Theory of ab initio molecular-dynamics calculations, Phys. Rev. A 44 (1991) 6334-6347. [doi:10.1103/PhysRevA.44.6334](https://doi.org/10.1103/PhysRevA.44.6334)
