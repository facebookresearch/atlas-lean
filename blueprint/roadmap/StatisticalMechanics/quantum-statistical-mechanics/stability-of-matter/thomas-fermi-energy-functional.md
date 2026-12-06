# Thomas–Fermi energy functional

For nonnegative electron densities $\rho \in L^1(\mathbb{R}^3) \cap L^{5/3}(\mathbb{R}^3)$, the Thomas–Fermi functional combines a local $\rho^{5/3}$ kinetic term with exact classical Coulomb attraction, direct repulsion, and nuclear-nuclear repulsion.

Fix $K \ge 1$ static nuclei at pairwise distinct points $R = (R_1, \dots, R_K) \in (\mathbb{R}^3)^K$ with charges $Z_1, \dots, Z_K > 0$, and fix a kinetic constant $\gamma > 0$ (in physical units $\hbar^2 / (2m) = 1$ with $q$ spin states, $\gamma_{\mathrm{TF}} = \frac{3}{5} (6\pi^2 / q)^{2/3}$; in the Lieb–Thirring stability proof, $\gamma$ is taken as the Lieb–Thirring kinetic constant $K_3 / q^{2/3}$).

Define the domain of admissible nonnegative densities

$$
\mathcal{I} = \big\{\rho : \mathbb{R}^3 \to [0, \infty) : \rho \in L^1(\mathbb{R}^3) \cap L^{5/3}(\mathbb{R}^3)\big\}.
$$

For $\rho \in \mathcal{I}$, the direct Coulomb self-energy

$$
D(\rho, \rho) = \frac{1}{2} \iint_{\mathbb{R}^3 \times \mathbb{R}^3} \frac{\rho(x)\rho(y)}{|x - y|}\, dx\, dy
$$

is finite and nonnegative (by the Hardy–Littlewood–Sobolev inequality, since $L^1 \cap L^{5/3} \subset L^{6/5}$), and the nuclear attraction $\int \frac{\rho(x)}{|x - R_j|}\,dx$ is finite. The *Thomas–Fermi energy functional* is

$$
\mathcal{E}_\gamma^{\mathrm{TF}}(\rho; R, Z) = \gamma \int_{\mathbb{R}^3} \rho(x)^{5/3}\, dx - \sum_{j=1}^{K} Z_j \int_{\mathbb{R}^3} \frac{\rho(x)}{|x - R_j|}\, dx + D(\rho, \rho) + \sum_{1 \le j < k \le K} \frac{Z_j Z_k}{|R_j - R_k|}.
$$

Its unconstrained infimum over $\rho \in \mathcal{I}$ is the Thomas–Fermi ground-state energy $E_\gamma^{\mathrm{TF}}(R, Z)$.

## Depends on

- [Many-body non-relativistic Coulomb Hamiltonian](many-body-coulomb-hamiltonian.md): nuclear positions $R_j$, charges $Z_j$, and Coulomb interaction

## Proof depends on

- [Many-body non-relativistic Coulomb Hamiltonian](many-body-coulomb-hamiltonian.md): Coulomb interaction parameters

## Sources

- E. H. Lieb and B. Simon, "The Thomas–Fermi theory of atoms, molecules and solids", *Advances in Mathematics* 23 (1977), 22–116, §II, [doi:10.1016/0001-8708(77)90108-6](https://doi.org/10.1016/0001-8708%2877%2990108-6).
- E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University Press, 2010, Chapter 7, §7.2, [doi:10.1017/CBO9780511819681](https://doi.org/10.1017/CBO9780511819681).
