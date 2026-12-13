# Lieb–Simon asymptotic exactness theorem for Thomas–Fermi theory

As the nuclear charges grow with fixed ratios and the nuclear distances shrink on the Thomas–Fermi scale $Z^{-1/3}$, the quantum ground state energy of atoms and molecules equals the Thomas–Fermi energy up to an error $o(Z^{7/3})$. The Thomas–Fermi energy is $Z^{7/3}$ times a constant, which is negative for atoms and can vanish for molecules at particular separations.

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$ (kinetic energy $-\frac12\Delta$) and $q\ge1$ spin states, with the Thomas–Fermi constant $\gamma_q$ and the Thomas–Fermi functional $\mathcal E^{\mathrm{TF}}$ (nuclear repulsion included) of the linked Thomas–Fermi functional page. For $\lambda > 0$ let, with the relaxed constraint $\int\rho\le\lambda$ in place of that page's $\int\rho=\lambda$, $E^{\mathrm{TF}}(\lambda;Z_k,R_k)=\inf\{\mathcal E^{\mathrm{TF}}(\rho):\rho\ge0,\ \int\rho\le\lambda\}$. Let $E^{\mathrm Q}_N(Z_k,R_k)$ be the infimum of the spectrum of the clamped-nuclei Hamiltonian of $N$ electrons, with nuclear repulsion, on $L^2_{\mathrm{as}}((\mathbb R^3\times\{1,\dots,q\})^N)$. This operator generalizes the linked clamped-nuclei electronic Hamiltonian, stated there for integer charges and two spin states, to real charges $Z_k>0$ and $q$ spin states, with the nuclear repulsion added as that page allows.

Theorem. Fix $K\ge1$, $z_1,\dots,z_K > 0$, distinct $r_1,\dots,r_K\in\mathbb R^3$ and $\lambda > 0$. For $Z > 0$ put $Z_k=z_kZ$ and $R_k=Z^{-1/3}r_k$, and let $N(Z)$ be positive integers with $N(Z)/Z\to\lambda$. Then $E^{\mathrm{TF}}(\lambda Z;z_kZ,Z^{-1/3}r_k)=Z^{7/3}E^{\mathrm{TF}}(\lambda;z_k,r_k)$ and

$$\lim_{Z\to\infty}\frac{E^{\mathrm Q}_{N(Z)}(z_kZ,Z^{-1/3}r_k)}{Z^{7/3}}=E^{\mathrm{TF}}(\lambda;z_k,r_k).$$

For atoms ($K=1$) one has $E^{\mathrm{TF}}(\lambda;z,0) < 0$, so the limit is a nontrivial ratio; for molecules the nuclear repulsion can make $E^{\mathrm{TF}}$ positive at small separations. For a neutral atom ($K=1$, $N=Z$) the theorem reads $E^{\mathrm Q}(Z)=-c_{\mathrm{TF}}Z^{7/3}+o(Z^{7/3})$ with $c_{\mathrm{TF}}=-E^{\mathrm{TF}}(1;1,0)$; for $q=2$, $c_{\mathrm{TF}}\approx0.7687$ hartree.

## Context

Graduate/research. Thomas–Fermi theory is thus exact to leading order for heavy atoms and molecules; the next corrections are the Scott term of order $Z^2$ and the Dirac–Schwinger term of order $Z^{5/3}$. With kinetic energy $-\Delta$ instead of $-\frac12\Delta$, $\gamma_q$ doubles and all energies halve after rescaling lengths by $2$.

## Depends on

- [Clamped-nuclei electronic Hamiltonian](../molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)
- [Thomas–Fermi functional and energy](thomas-fermi-functional-and-energy.md)

## Proof depends on

- [Lieb–Oxford inequality](../density-functional-theory/lieb-oxford-inequality.md)
- [Lieb's variational principle for Hartree–Fock theory](../hartree-fock-theory/lieb-variational-principle-for-hartree-fock.md)

## Expansion

Scaling: $\rho\mapsto Z^2\rho(Z^{1/3}\cdot)$ maps the functional with parameters $(\lambda,z_k,r_k)$ to the one with $(\lambda Z,z_kZ,Z^{-1/3}r_k)$ and multiplies it by $Z^{7/3}$. Upper bound: a quasi-free trial state (a Slater determinant built from coherent states, or a semiclassical projection) with density close to the Thomas–Fermi minimizer has energy $Z^{7/3}E^{\mathrm{TF}}+o(Z^{7/3})$. Lower bound: the Lieb–Oxford inequality bounds the electron repulsion below by $D(\rho_\Psi,\rho_\Psi)-C\int\rho_\Psi^{4/3}$, completing the square with the Thomas–Fermi density $\rho_{\mathrm{TF}}$ leaves the one-body operators $-\frac12\Delta-\phi_{\mathrm{TF}}$ and the constant $-D(\rho_{\mathrm{TF}},\rho_{\mathrm{TF}})+U$. For a positive ion $\phi_{\mathrm{TF}}$ has a Coulomb tail and $\phi_{\mathrm{TF}}^{5/2}$ is not integrable at infinity. So subtract the Thomas–Fermi chemical potential $\mu\ge0$, with $\mu=0$ at neutrality: the sum of the $N$ one-body expectations after completing the square is at least $-\mu N$ plus the sum of the negative eigenvalues of $-\frac12\Delta-(\phi_{\mathrm{TF}}-\mu)_+$. Coherent states (or Dirichlet–Neumann bracketing) show that this sum is $-\frac{2^{3/2}q}{15\pi^2}\int(\phi_{\mathrm{TF}}-\mu)_+^{5/2}\,(1+o(1))$, and together with $-\mu N$, the constant $-D(\rho_{\mathrm{TF}},\rho_{\mathrm{TF}})+U$ and the Lieb–Oxford error $-C\int\rho_\Psi^{4/3}$, which is $o(Z^{7/3})$ for states of energy $O(Z^{7/3})$, it bounds the energy of $N$ electrons below by the Thomas–Fermi energy up to $o(Z^{7/3})$. The constant cannot be left out: for a neutral atom $D(\rho_{\mathrm{TF}},\rho_{\mathrm{TF}})$ is itself of order $Z^{7/3}$. Missing prerequisites: the Thomas–Fermi minimizer, and coherent-state semiclassical bounds for sums of eigenvalues; Lieb's variational principle turns the quasi-free trial density matrix into an admissible upper bound.

## Sources

- Elliott H. Lieb and Barry Simon, *The Thomas-Fermi theory of atoms, molecules and solids*, Advances in Mathematics 23 (1977), no. 1, 22–116. <https://doi.org/10.1016/0001-8708(77)90108-6>
- Elliott H. Lieb, *Thomas-Fermi and related theories of atoms and molecules*, Reviews of Modern Physics 53 (1981), no. 4, 603–641; the abstract states that Thomas–Fermi theory agrees asymptotically with nonrelativistic quantum theory as the nuclear charge tends to infinity. <https://doi.org/10.1103/revmodphys.53.603>
- Jan Philip Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics 158 (2003), no. 2, 509–576, §1, Remark 1.3 and Eq. (9) (the value $0.7687$ of the neutral Thomas–Fermi atomic energy coefficient for $q=2$); numbers from arXiv:math-ph/0012026v3. <https://doi.org/10.4007/annals.2003.158.509>
