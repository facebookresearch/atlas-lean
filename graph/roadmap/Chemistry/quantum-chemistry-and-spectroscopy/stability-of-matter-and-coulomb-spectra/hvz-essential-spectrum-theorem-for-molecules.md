# HVZ essential spectrum theorem for molecular Hamiltonians

The essential spectrum of the clamped-nuclei Hamiltonian of $N$ electrons is the half-line starting at the ground state energy of the same nuclei with $N-1$ electrons: the cheapest way to reach the continuum is to remove one electron to infinity.

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$ with electron kinetic energy $-\frac12\Delta$. Fix $q\ge1$ spin states, $K\ge1$ nuclei with charges $Z_k > 0$ at distinct positions $R_k$, and for $M\ge1$ let

$$H_M=\sum_{i=1}^M\Big(-\tfrac12\Delta_i-\sum_{k=1}^K\frac{Z_k}{|x_i-R_k|}\Big)+\sum_{1\le i < j\le M}\frac1{|x_i-x_j|}+U,\qquad U=\sum_{1\le k < l\le K}\frac{Z_kZ_l}{|R_k-R_l|},$$

self-adjoint on $H^2\cap L^2_{\mathrm{as}}((\mathbb R^3\times\{1,\dots,q\})^M)$. Put $E_M=\inf\operatorname{spec}H_M$ for $M\ge1$ and $E_0=U$.

Theorem. For every $N\ge1$,

$$\sigma_{\mathrm{ess}}(H_N)=[E_{N-1},\infty).$$

Moreover $E_N\le E_{N-1}$. The spectrum of $H_N$ below $E_{N-1}$ consists of isolated eigenvalues of finite multiplicity.

## Context

Graduate. The theorem is due to Hunziker, van Winter and Zhislin. For general $N$-body systems the threshold is the minimum over all nontrivial cluster decompositions of the sum of the cluster ground state energies; for clamped nuclei this minimum is attained by detaching one free electron. The nuclear repulsion $U$ only shifts the spectrum.

## Depends on

- [Clamped-nuclei electronic Hamiltonian](../molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)

## Proof depends on

- [Kato–Rellich essential self-adjointness of molecular Coulomb Hamiltonians](kato-rellich-self-adjointness-of-molecular-hamiltonians.md)

## Expansion

Inclusion $[E_{N-1},\infty)\subset\sigma_{\mathrm{ess}}$: antisymmetrize products of an approximate ground state of $H_{N-1}$ with a plane-wave packet of energy $\lambda\ge0$ escaping to infinity; this gives a Weyl sequence at $E_{N-1}+\lambda$. The same trial states give $E_N\le E_{N-1}$. Reverse inclusion: use a Ruelle–Simon partition of unity $\sum_aJ_a^2=1$ on the configuration space, homogeneous of degree $0$ outside a ball, with $J_0$ compactly supported and each other $J_a$ supported where some electron $a$ is far from all nuclei and other electrons. The IMS localization formula gives $H_N=\sum_aJ_aH_NJ_a-\frac12\sum_a|\nabla J_a|^2$; on the support of $J_a$, $H_N$ equals a decoupled operator, bounded below by $E_{N-1}$, plus terms that are relatively compact or decay. Persson's characterization $\inf\sigma_{\mathrm{ess}}=\lim_{R\to\infty}\inf\{\langle\psi,H\psi\rangle:\psi\in C_c^\infty,\ \|\psi\|=1,\ \psi=0\text{ on }B_R\}$ then gives $\inf\sigma_{\mathrm{ess}}\ge E_{N-1}$. Missing prerequisites: Weyl sequences and the essential spectrum, the IMS localization formula, Ruelle–Simon partitions of unity, and Persson's theorem.

## Sources

- Walter Hunziker, *On the spectra of Schrödinger multiparticle Hamiltonians*, Helvetica Physica Acta 39 (1966), 451–462.
- P. D. Hislop and I. M. Sigal, *Introduction to Spectral Theory*, Applied Mathematical Sciences, Springer, 1996. <https://doi.org/10.1007/978-1-4612-0741-2>
