# Lieb–Simon existence theorem for Hartree–Fock ground states

For atoms, molecules and positive ions with $N < Z+1$ electrons, where $Z$ is the total nuclear charge, the Hartree–Fock energy is attained by a Slater determinant whose orbitals solve the Hartree–Fock equations with negative orbital energies.

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$ (kinetic energy $-\frac12\Delta$), $q\ge1$ spin states, nuclei with charges $Z_k > 0$ at distinct $R_k$, $Z=\sum_kZ_k$, $V(x)=\sum_kZ_k/|x-R_k|$ and $U=\sum_{k < l}Z_kZ_l/|R_k-R_l|$. For $L^2$-orthonormal $\varphi_1,\dots,\varphi_N\in H^1(\mathbb R^3;\mathbb C^q)$ let $\gamma(x,y)=\sum_i\varphi_i(x)\varphi_i(y)^*$ (a $q\times q$ matrix), $\rho(x)=\operatorname{tr}_{\mathbb C^q}\gamma(x,x)$ and

$$\mathcal E^{\mathrm{HF}}(\varphi)=\sum_{i=1}^N\Big\langle\varphi_i,\big(-\tfrac12\Delta-V\big)\varphi_i\Big\rangle+\frac12\iint\frac{\rho(x)\rho(y)-\operatorname{tr}|\gamma(x,y)|^2}{|x-y|}\,dx\,dy+U,$$

with $\operatorname{tr}|\gamma(x,y)|^2=\operatorname{tr}(\gamma(x,y)\gamma(x,y)^*)$. This is the energy of the Slater determinant of the $\varphi_i$ under the clamped-nuclei Hamiltonian. Let $E^{\mathrm{HF}}(N)$ be the infimum over all such $N$-tuples.

Theorem. If $N < Z+1$, there is an orthonormal $N$-tuple $\varphi_1,\dots,\varphi_N$ with $\mathcal E^{\mathrm{HF}}(\varphi)=E^{\mathrm{HF}}(N)$. Any minimizer can be chosen (by a unitary change within its span) so that $F_\gamma\varphi_i=\varepsilon_i\varphi_i$, where

$$F_\gamma=-\tfrac12\Delta-V+\rho*|\cdot|^{-1}-K_\gamma,\qquad(K_\gamma f)(x)=\int\frac{\gamma(x,y)f(y)}{|x-y|}\,dy,$$

is the Fock operator, and $\varepsilon_1,\dots,\varepsilon_N < 0$.

## Context

Graduate/research. The theorem justifies the Hartree–Fock approximation mathematically for neutral and positively charged systems; the abstract of Lieb and Simon states existence for neutral atoms and molecules and positive ions and radicals, and exponential falloff of the solutions. That the occupied orbitals are exactly the $N$ lowest eigenfunctions of $F_\gamma$ is the separate [no-unfilled-shells theorem](no-unfilled-shells-in-hartree-fock.md). For atoms with two spin states, Solovej restates the existence theorem as his Theorem 3.4 and the self-consistency of minimizers as his Theorem 3.11. How many electrons beyond $Z+1$ a Hartree–Fock atom can bind is settled up to a constant by [Solovej's theorem](solovej-asymptotic-neutrality-of-hartree-fock-atoms.md).

## Depends on

- [Energy of a Slater determinant](hartree-fock-energy-of-a-determinant.md)
- [Hartree–Fock equations](hartree-fock-equations.md)

## Proof depends on

- [Lieb's variational principle for Hartree–Fock theory](lieb-variational-principle-for-hartree-fock.md)
- [Fock operator](fock-operator.md)

## Expansion

By Lieb's variational principle, $E^{\mathrm{HF}}(N)$ equals the infimum of the extended functional over $0\le\gamma\le1$ with $\operatorname{tr}\gamma=N$, which is weakly lower semicontinuous on this convex set. Take a minimizing sequence; it is bounded in the kinetic norm, so a subsequence converges weakly to some $\gamma$ with $\operatorname{tr}\gamma\le N$. Show $\operatorname{tr}\gamma=N$ by contradiction: a weak limit with mass loss has $\operatorname{tr}\gamma < N$, so an added electron sees the nuclei screened by less than $N$ electrons, and after removing self-interaction by the exchange term the effective potential has net attractive charge at least $Z-N+1 > 0$ at infinity; its long-range tail $-(Z-N+1)/|x|$ creates infinitely many negative eigenvalues of the Fock operator of the limit; adding a small occupation in such an eigenfunction lowers the energy, contradicting minimality. Since the minimum of the extended functional is attained at a projection, $\gamma$ is a Slater determinant. Stationarity under orthonormality-preserving variations gives the Hartree–Fock equations, and $\varepsilon_i < 0$ follows from the same long-range argument. Missing prerequisites: weak lower semicontinuity of the Hartree–Fock functional on density matrices, and the binding inequality $E^{\mathrm{HF}}(N) < E^{\mathrm{HF}}(N-1)$ for $N < Z+1$.

## Sources

- Elliott H. Lieb and Barry Simon, *The Hartree-Fock theory for Coulomb systems*, Communications in Mathematical Physics 53 (1977), no. 3, 185–194. <https://doi.org/10.1007/bf01609845>
- Jan Philip Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics 158 (2003), no. 2, 509–576, §3, Theorem 3.4 (existence of Hartree–Fock minimizers for $N < Z+1$) and Theorem 3.11 (properties of minimizers); numbers from arXiv:math-ph/0012026v3. <https://doi.org/10.4007/annals.2003.158.509>
