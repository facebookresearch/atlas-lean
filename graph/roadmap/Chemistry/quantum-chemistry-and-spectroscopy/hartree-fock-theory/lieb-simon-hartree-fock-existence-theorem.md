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

By Lieb's variational principle, $E^{\mathrm{HF}}(N)$ equals the infimum of the extended functional over $0\le\gamma\le1$ with $\operatorname{tr}\gamma=N$. Electrons can be added far away at arbitrarily small cost, so this is also the infimum over the larger convex set $\operatorname{tr}\gamma\le N$, on which the functional is weakly lower semicontinuous. A minimizing sequence is bounded in the kinetic norm, so a subsequence converges weakly to some $\gamma$ with $\operatorname{tr}\gamma\le N$, which minimizes the functional on this set. The weak limit can have lost mass and can have fractional occupations, so first pass to a projection. If $\gamma$ had two fractional occupations, moving occupation from one of these orbitals to the other would change the energy by a quadratic function with negative leading coefficient, and one of the two directions would lower it; hence at most one occupation is fractional, and the energy is affine in it (its direct and exchange self-interactions cancel), so it can be rounded to $0$ or $1$ without raising the energy. The trace stays at most $N$, because $N$ is an integer. Let $m\le N$ be the rank of the resulting minimizing projection. If $m < N$, the nuclei screened by the $m$ electrons have net charge $Z-m\ge Z-N+1 > 0$. For a normalized orbital orthogonal to the occupied ones and concentrated far away, the attraction by this net charge exceeds the kinetic energy and the exchange term is not positive, so adding it lowers the energy, contradicting minimality. Hence $m=N$ and the minimizer is a Slater determinant. Stationarity under orthonormality-preserving variations gives the Hartree–Fock equations. Removing the orbital $i$ changes the energy by $-\varepsilon_i$, so $\varepsilon_i\le E^{\mathrm{HF}}(N)-E^{\mathrm{HF}}(N-1) < 0$ by the binding inequality. Missing prerequisites: weak lower semicontinuity of the Hartree–Fock functional on density matrices, and the binding inequality $E^{\mathrm{HF}}(N) < E^{\mathrm{HF}}(N-1)$ for $N < Z+1$.

## Sources

- Elliott H. Lieb and Barry Simon, *The Hartree-Fock theory for Coulomb systems*, Communications in Mathematical Physics 53 (1977), no. 3, 185–194. <https://doi.org/10.1007/bf01609845>
- Jan Philip Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics 158 (2003), no. 2, 509–576, §3, Theorem 3.4 (existence of Hartree–Fock minimizers for $N < Z+1$) and Theorem 3.11 (properties of minimizers); numbers from arXiv:math-ph/0012026v3. <https://doi.org/10.4007/annals.2003.158.509>
