# Dyson–Lenard and Lieb–Thirring stability of matter theorem

The ground state energy of $N$ electrons and $K$ nuclei with bounded charges is bounded below by a constant times $N+K$, uniformly in the nuclear positions: Coulomb matter made of fermionic electrons is stable of the second kind.

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$, so each electron has kinetic energy operator $-\frac12\Delta$. Fix $q\in\{1,2,3,\dots\}$ electron spin states ($q=2$ for real electrons) and a bound $\bar Z>0$. For $N,K\ge1$, nuclear charges $0 < Z_k\le\bar Z$ and distinct nuclear positions $R=(R_1,\dots,R_K)\in(\mathbb R^3)^K$, let

$$H_N(R)=\sum_{i=1}^N\Big(-\tfrac12\Delta_i-\sum_{k=1}^K\frac{Z_k}{|x_i-R_k|}\Big)+\sum_{1\le i < j\le N}\frac1{|x_i-x_j|}+\sum_{1\le k < l\le K}\frac{Z_kZ_l}{|R_k-R_l|}$$

act on the fermionic space $L^2_{\mathrm{as}}((\mathbb R^3\times\{1,\dots,q\})^N)$ of functions antisymmetric under joint permutations of positions and spin labels, defined as a self-adjoint operator through its quadratic form on $H^1$. Let $E_N(R)=\inf\operatorname{spec}H_N(R)$ (clamped nuclei, nuclear repulsion included).

Theorem. There is a constant $C=C(q,\bar Z) < \infty$ such that

$$E_N(R)\ge -C\,(N+K)$$

for all $N,K\ge1$, all charges $0 < Z_k\le\bar Z$ and all distinct positions $R_1,\dots,R_K$. Since the nuclear kinetic energy is a nonnegative operator, the same lower bound holds for the Hamiltonian with dynamic nuclei of arbitrary masses and arbitrary statistics.

## Context

Graduate/research. Dyson and Lenard gave the first proof, with a very large constant. Lieb and Thirring found a short proof with a physically reasonable constant by combining a kinetic energy inequality for fermions with Teller's no-binding theorem of Thomas–Fermi theory. The Pauli principle for the electrons is essential: with bosonic negative particles and clamped nuclei the ground state energy decreases like $-N^{5/3}$, and when all charges are mobile bosons it decreases like $-N^{7/5}$ (Dyson's theorem).

## Depends on

- [Molecular Coulomb Hamiltonian](../molecular-hamiltonian-and-born-oppenheimer/molecular-coulomb-hamiltonian.md)
- [Clamped-nuclei electronic Hamiltonian](../molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)

## Proof depends on

- [Lieb–Thirring kinetic energy inequality](../../../Analysis/function-spaces/lieb-thirring-kinetic.md)
- [Teller's no-binding theorem in Thomas–Fermi theory](../asymptotic-and-mean-field-electronic-structure/teller-no-binding-theorem-in-thomas-fermi-theory.md)

## Expansion

Lieb–Thirring route. For a normalized fermionic $\Psi$ with density $\rho_\Psi$, the kinetic energy inequality gives $\langle\Psi,\sum_i-\frac12\Delta_i\Psi\rangle\ge K_q\int\rho_\Psi^{5/3}$ with $K_q=c\,q^{-2/3}$ for a universal $c>0$. An electrostatic inequality bounds the full Coulomb energy from below by the Thomas–Fermi Coulomb energy of the classical density $\rho_\Psi$ minus an exchange-type error $C\int\rho_\Psi^{4/3}$ (or a nearest-neighbour bound of Baxter type). This reduces $\langle\Psi,H_N\Psi\rangle$ to a Thomas–Fermi functional with a smaller kinetic constant, and Teller's no-binding theorem bounds its infimum below by the sum of $K$ atomic Thomas–Fermi energies, each of order $-\bar Z^{7/3}$. Finally, absorb the $\int\rho^{4/3}$ error into $\int\rho^{5/3}$ and $\int\rho=N$ using Hölder's inequality. Missing prerequisites: the Thomas–Fermi functional with general kinetic constant and its atomic scaling $E^{\mathrm{TF}}(Z)\propto -Z^{7/3}$; an electrostatic lower bound for point charges (Onsager or Baxter type); and the form realization of $H_N(R)$ on the antisymmetric subspace.

## Sources

- Freeman J. Dyson and A. Lenard, *Stability of Matter. I*, Journal of Mathematical Physics 8 (1967), no. 3, 423–434. <https://doi.org/10.1063/1.1705209>
- Elliott H. Lieb and Walter E. Thirring, *Bound for the Kinetic Energy of Fermions Which Proves the Stability of Matter*, Physical Review Letters 35 (1975), no. 11, 687–689. <https://doi.org/10.1103/physrevlett.35.687>
- Elliott H. Lieb and Robert Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University Press, 2009. <https://doi.org/10.1017/cbo9780511819681>
