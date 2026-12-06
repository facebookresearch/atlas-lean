# Dyson–Lenard and Lieb–Thirring stability of fermionic matter

For $N$ fermions with $q$ spin states and $K$ static nuclei of charges $0 < Z_j \le Z$, the many-body Coulomb ground-state energy obeys $E_0(N,K;R) \ge -C(q, Z)(N + K)$ uniformly in $N, K$ and nuclear coordinates.

Let $N \ge 1$, $K \ge 1$, spin multiplicity $q \ge 1$, and maximum nuclear charge $Z > 0$. Consider the non-relativistic many-body Coulomb Hamiltonian $H_{N,K}(R)$ acting on the antisymmetric fermionic Hilbert space $\mathcal{H}_N^{\mathrm{F}}$ in units $\hbar^2 / (2m) = 1$, $e = 1$, for arbitrary pairwise distinct nuclear positions $R = (R_1, \dots, R_K) \in (\mathbb{R}^3)^K$ and charges $0 < Z_j \le Z$.

**Theorem (Dyson–Lenard, 1967–1968; Lieb–Thirring, 1975).** Fermionic Coulomb matter is stable of the second kind: there exists an explicit constant $C(q, Z) > 0$, depending only on $q$ and $Z$, such that for all $N \ge 1$, $K \ge 1$, and all distinct nuclear configurations $R \in (\mathbb{R}^3)^K$,

$$
E_0(N, K; R) \ge -C(q, Z)\,(N + K).
$$

In the Lieb–Thirring (1975) proof, the kinetic-energy inequality $T_\psi \ge K_3 q^{-2/3} \int \rho_\psi^{5/3}$ reduces the many-body quantum problem to Thomas–Fermi theory, where Teller's no-binding theorem yields an explicit constant scaling as $O(q^{2/3}(1 + Z^{7/3}))$; modern presentations (Lieb–Seiringer, Chapter 7) further sharpen the bound using the Lieb–Oxford indirect-energy inequality (1981) or the Lieb–Yau electrostatic cell inequality (1988). The Pauli exclusion principle is essential: replacing antisymmetry by bosonic symmetry destroys linear stability.

## Depends on

- [Stability of matter of the first and second kind](stability-of-first-and-second-kind.md): definition of stability of the second kind
- [Teller's no-binding theorem for Thomas–Fermi theory](teller-no-binding-theorem.md): Teller's no-binding theorem bounding $\mathcal{E}_\gamma^{\mathrm{TF}}$ below by atomic sums
- [Lieb–Yau electrostatic cell inequality](electrostatic-cell-screening-inequality.md): Lieb–Yau electrostatic cell screening inequality
- [Lieb–Oxford inequality](../../../Chemistry/quantum-chemistry-and-spectroscopy/density-functional-theory/lieb-oxford-inequality.md): Lieb–Oxford lower bound on indirect Coulomb energy
- [Lieb–Thirring kinetic energy inequality](../../../Analysis/function-spaces/lieb-thirring-kinetic.md): Lieb–Thirring kinetic energy inequality $\sum \int |\nabla u_n|^2 \ge K_3 \int \rho^{5/3}$

## Proof depends on

- [Teller's no-binding theorem for Thomas–Fermi theory](teller-no-binding-theorem.md): atomic lower bound on the Thomas–Fermi functional
- [Lieb–Yau electrostatic cell inequality](electrostatic-cell-screening-inequality.md): Voronoi-cell electrostatic screening decomposition
- [Lieb–Oxford inequality](../../../Chemistry/quantum-chemistry-and-spectroscopy/density-functional-theory/lieb-oxford-inequality.md): lower bound on indirect Coulomb energy by $-c_{\mathrm{LO}} \int \rho^{4/3}$
- [Lieb–Thirring kinetic energy inequality](../../../Analysis/function-spaces/lieb-thirring-kinetic.md): density-functional lower bound on fermionic kinetic energy

## Expansion

Expand the Lieb–Thirring proof into: (1) extending the Lieb–Thirring kinetic inequality from Slater determinants to arbitrary $N$-fermion density matrices with $q$ spin states ($T_\psi \ge K_3 q^{-2/3} \int \rho_\psi^{5/3}$); (2) bounding the $L^{4/3}$ Lieb–Oxford exchange error using Hölder's inequality between $L^1$ and $L^{5/3}$ (yielding a linear term $-c N$); (3) applying Teller's no-binding theorem to the remaining Thomas–Fermi functional with reduced kinetic constant $\gamma = K_3 q^{-2/3} - C_{\mathrm{LO}} \varepsilon > 0$.

## Sources

- F. J. Dyson and A. Lenard, "Stability of matter. I", *Journal of Mathematical Physics* 8 (1967), 423–434, [doi:10.1063/1.1705209](https://doi.org/10.1063/1.1705209); "Stability of matter. II", 9 (1968), 698–711, [doi:10.1063/1.1664631](https://doi.org/10.1063/1.1664631).
- E. H. Lieb and W. E. Thirring, "Bound for the kinetic energy of fermions which proves the stability of matter", *Physical Review Letters* 35 (1975), 687–689, [doi:10.1103/PhysRevLett.35.687](https://doi.org/10.1103/PhysRevLett.35.687).
- E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University Press, 2010, Chapter 7, Theorem 7.1, [doi:10.1017/CBO9780511819681](https://doi.org/10.1017/CBO9780511819681).
