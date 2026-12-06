# Dyson's N^(7/5) instability of charged bosonic matter

Without the Pauli exclusion principle, a neutral two-component Coulomb gas of $N$ positively charged and $N$ negatively charged bosons has ground-state energy $E_0^{\mathrm{Bose}}(N) \le -c N^{7/5}$, so its energy per particle is unbounded below.

Consider a neutral system of $N$ mobile bosons of charge $+1$ and mass $m_+$ and $N$ mobile bosons of charge $-1$ and mass $m_-$ in $\mathbb{R}^3$, with Hamiltonian (in units $\hbar = 1$, $e = 1$)

$$
H_N^{\mathrm{Bose}} = -\frac{1}{2m_+} \sum_{i=1}^{N} \Delta_{x_i} - \frac{1}{2m_-} \sum_{j=1}^{N} \Delta_{y_j} + \sum_{i < i'} \frac{1}{|x_i - x_{i'}|} + \sum_{j < j'} \frac{1}{|y_j - y_{j'}|} - \sum_{i, j=1}^{N} \frac{1}{|x_i - y_j|}
$$

acting on the two-species bosonic Hilbert space $L^2_{\mathrm{sym}}(\mathbb{R}^{3N})^{\otimes 2}$. (For $N$ negative bosons and $K = N$ static nuclei of charge $+1$, the instability is even more severe: $E_0 \le -c N^{5/3}$.)

**Theorem (Dyson, 1967; Conlon–Lieb–Yau, 1988).** There exist constants $0 < c_1 \le c_2 < \infty$ depending only on $(m_+, m_-)$ such that for all $N \ge 1$, the bosonic ground-state energy $E_0^{\mathrm{Bose}}(N)$ (infimum of $\langle \psi, H_N^{\mathrm{Bose}} \psi \rangle$ over unit vectors $\psi$) satisfies

$$
-c_2\, N^{7/5} \le E_0^{\mathrm{Bose}}(N) \le -c_1\, N^{7/5}.
$$

In particular $E_0^{\mathrm{Bose}}(N)/N \to -\infty$: the energy per particle diverges like $-N^{2/5}$ as $N \to \infty$, demonstrating that the Pauli exclusion principle is mathematically necessary for the thermodynamic stability of bulk matter.

## Depends on

- [Bose enhancement for symmetrized products](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/identical-particles/bose-enhancement-for-symmetrized-products.md): symmetric bosonic tensor-product space permitting macroscopic ground-state occupancy

## Background

- [Stability of matter of the first and second kind](stability-of-first-and-second-kind.md): the fermionic notion of stability of the second kind that this instability contrasts with

## Expansion

Expand into: (1) Bogoliubov-type paired trial state construction (Dyson 1967) showing $E_0^{\mathrm{Bose}}(N) \le -c_1 N^{7/5}$ for two-component mobile bosons (and the simpler product trial state showing $E_0 \le -c N^{5/3}$ for static nuclei); (2) Conlon–Lieb–Yau lower bound $E_0^{\mathrm{Bose}}(N) \ge -c_2 N^{7/5}$ via the Fefferman–de la Llave Coulomb decomposition and bosonic kinetic localization, which they prove for equal masses ($\hbar^2/2m = 1$ for all particles) and large $N$; the bound for masses $(m_+, m_-)$ follows from monotonicity of the energy in the masses and scaling, and for the finitely many small $N$ by enlarging $c_2$.

## Sources

- F. J. Dyson, "Ground-state energy of a finite system of charged particles", *Journal of Mathematical Physics* 8 (1967), 1538–1545, [doi:10.1063/1.1705389](https://doi.org/10.1063/1.1705389).
- J. G. Conlon, E. H. Lieb, and H.-T. Yau, "The $N^{7/5}$ law for charged bosons", *Communications in Mathematical Physics* 116 (1988), 417–448, Theorem 1.2, [doi:10.1007/BF01229202](https://doi.org/10.1007/BF01229202).
- E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University Press, 2010, Chapter 7, §7.6 (Instability for Bosons), [doi:10.1017/CBO9780511819681](https://doi.org/10.1017/CBO9780511819681).
