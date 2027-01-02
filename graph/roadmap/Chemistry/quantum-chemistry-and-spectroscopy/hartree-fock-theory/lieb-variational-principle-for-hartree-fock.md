# Lieb's variational principle for Hartree–Fock theory

For repulsive Coulomb interactions, the Hartree–Fock energy functional extended to all one-particle density matrices $0\le\gamma\le1$ of trace $N$ has the same infimum as over Slater determinants, so mixed density matrices never undercut Hartree–Fock and both bound the true ground state energy from above.

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$ (kinetic energy $-\frac12\Delta$), $q\ge1$ spin states, $\mathfrak h=L^2(\mathbb R^3;\mathbb C^q)$, nuclei with charges $Z_k > 0$ at distinct $R_k$, $V(x)=\sum_kZ_k/|x-R_k|$, nuclear repulsion $U$, and $N\ge1$. For a trace-class operator $\gamma$ on $\mathfrak h$ with $0\le\gamma\le1$, $\operatorname{tr}\gamma=N$ and $\operatorname{tr}(-\Delta\gamma) < \infty$, with integral kernel $\gamma(x,y)$ and density $\rho_\gamma(x)=\operatorname{tr}_{\mathbb C^q}\gamma(x,x)$, define

$$\mathcal E^{\mathrm{HF}}(\gamma)=\operatorname{tr}\big((-\tfrac12\Delta-V)\gamma\big)+\frac12\iint\frac{\rho_\gamma(x)\rho_\gamma(y)-\operatorname{tr}|\gamma(x,y)|^2}{|x-y|}\,dx\,dy+U.$$

When $\gamma$ is the orthogonal projection onto the span of $N$ orthonormal orbitals, $\mathcal E^{\mathrm{HF}}(\gamma)$ is the expectation of the clamped-nuclei Hamiltonian $H_N$ in their Slater determinant.

Theorem. For every admissible $\gamma$ there is a rank-$N$ orthogonal projection $P$ (equivalently, a Slater determinant $\Phi$) with $\mathcal E^{\mathrm{HF}}(P)\le\mathcal E^{\mathrm{HF}}(\gamma)$. Consequently

$$\inf_{\Phi\ \text{Slater}}\langle\Phi,H_N\Phi\rangle=\inf_{0\le\gamma\le1,\ \operatorname{tr}\gamma=N}\mathcal E^{\mathrm{HF}}(\gamma)\ \ge\ \inf\operatorname{spec}H_N,$$

with $H_N$ acting on $L^2_{\mathrm{as}}((\mathbb R^3\times\{1,\dots,q\})^N)$.

## Context

Graduate/research. Replacing the nonconvex constraint "$\gamma$ is a projection" by the convex constraint $0\le\gamma\le1$ makes compactness and existence arguments for Hartree–Fock tractable. The essential input is that the pair interaction $1/|x-y|$ is pointwise positive. A related structural result is the [no-unfilled-shells theorem](no-unfilled-shells-in-hartree-fock.md) for Hartree–Fock minimizers.

## Depends on

- [Energy of a Slater determinant](hartree-fock-energy-of-a-determinant.md)

## Proof depends on

- [Energy of a Slater determinant](hartree-fock-energy-of-a-determinant.md)

## Expansion

Approximate $\gamma$ by finite-rank operators with the same constraints, so assume $\gamma=\sum_{j=1}^M\lambda_j|f_j\rangle\langle f_j|$ with $0\le\lambda_j\le1$, $\sum_j\lambda_j=N$. If two eigenvalues $\lambda_a,\lambda_b$ lie strictly in $(0,1)$, move along $\gamma_t=\gamma+t(|f_a\rangle\langle f_a|-|f_b\rangle\langle f_b|)$. The function $t\mapsto\mathcal E^{\mathrm{HF}}(\gamma_t)$ is a quadratic polynomial, and a direct computation of the direct-minus-exchange term of $\delta\gamma=|f_a\rangle\langle f_a|-|f_b\rangle\langle f_b|$ shows that its $t^2$ coefficient is

$$-\frac12\iint\frac{|f_a(x)\wedge f_b(y)|^2}{|x-y|}\,dx\,dy\le0,\qquad|f_a(x)\wedge f_b(y)|^2=\sum_{s,s'}|f_a(x,s)f_b(y,s')-f_b(x,s)f_a(y,s')|^2,$$

because $1/|x-y|\ge0$; the range of $t$ keeping $\lambda_a+t,\lambda_b-t\in[0,1]$ is a closed interval. A concave function on an interval attains its minimum at an endpoint, where one of $\lambda_a,\lambda_b$ becomes $0$ or $1$. Repeating finitely many times yields a projection with no larger energy. The Slater determinant of its range has energy equal to $\mathcal E^{\mathrm{HF}}(P)$, which gives the identity of infima, and the inequality with $\inf\operatorname{spec}H_N$ is the variational principle. Missing prerequisites: the extended Hartree–Fock functional on trace-class operators with finite kinetic energy, and finite-rank approximation of admissible density matrices in the kinetic trace norm.

## Sources

- Elliott H. Lieb, *Variational Principle for Many-Fermion Systems*, Physical Review Letters 46 (1981), no. 7, 457–459. <https://doi.org/10.1103/physrevlett.46.457>
- Volker Bach, *Error bound for the Hartree-Fock energy of atoms and molecules*, Communications in Mathematical Physics 147 (1992), no. 3, 527–548, which Solovej cites for a simple proof. <https://doi.org/10.1007/bf02097241>
- Jan Philip Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics 158 (2003), no. 2, 509–576, §3, Theorem 3.10 (Lieb's variational principle, stated for atoms with two spin states, including attainment); numbers from arXiv:math-ph/0012026v3. <https://doi.org/10.4007/annals.2003.158.509>
