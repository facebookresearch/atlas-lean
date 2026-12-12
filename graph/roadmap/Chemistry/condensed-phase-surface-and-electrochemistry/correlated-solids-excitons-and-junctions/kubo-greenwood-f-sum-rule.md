# Kubo–Greenwood Conductivity and Optical f-Sum Rule in Solids

For noninteracting electrons the absorptive conductivity reduces to the Kubo–Greenwood sum over one-electron momentum matrix elements, and for any electron system with Hamiltonian $\sum p^{2}/2m+V$ its integral over positive frequencies equals $\pi ne^{2}/(2m)$, independent of interactions and lattice potential.

Let $N$ electrons of mass $m$ and charge $-e$ occupy a bounded box $\Omega\subset\mathbb R^{3}$ (volume also written $\Omega$), with Dirichlet boundary conditions and Hamiltonian

$$
H=\sum_{i=1}^{N}\frac{|\mathbf p_i|^{2}}{2m}+V(\mathbf x_1,\dots,\mathbf x_N),
$$

where $V$ is real, bounded and symmetric, so that $H$ has discrete spectrum with eigenpairs $(E_a,|a\rangle)$. Let $\rho=\sum_ap_a|a\rangle\langle a|$ be any state commuting with $H$, let $X=\sum_ix_i$ be the total $x$-coordinate, $J_x=-e\,\dot X=-\frac{ie}{\hbar}[H,X]$, $\omega_{ba}=(E_b-E_a)/\hbar$ and $n=N/\Omega$. Define the absorptive conductivity for $\omega>0$ as the measure

$$
\mathrm{Re}\,\sigma_{xx}(\omega)=\frac{\pi}{\hbar\omega\Omega}\sum_{a,b}(p_a-p_b)\,|\langle b|J_x|a\rangle|^{2}\,\delta(\omega-\omega_{ba}).
$$

**Theorem.** (i) (f-sum rule) $\displaystyle\int_{(0,\infty)}\mathrm{Re}\,\sigma_{xx}(\omega)\,d\omega=\frac{\pi ne^{2}}{2m}$, a consequence of the double-commutator identity $[[H,X],X]=-N\hbar^{2}/m$. (ii) (Kubo–Greenwood) If $V=\sum_iv(\mathbf x_i)$ and $\rho$ is the grand-canonical Fermi–Dirac state with one-electron orbital eigenpairs $(E_i,|i\rangle)$ and occupations $f_i$ per spin orbital, then for $\omega>0$

$$
\mathrm{Re}\,\sigma_{xx}(\omega)=\frac{2\pi e^{2}\hbar}{m^{2}\Omega}\sum_{i,j}(f_i-f_j)\,|\langle i|p_x|j\rangle|^{2}\,\frac{\delta(E_j-E_i-\hbar\omega)}{\hbar\omega},
$$

the sum running over orbitals with the factor $2$ from spin, and the f-sum rule holds for its mean particle number.

## Context

The f-sum rule constrains measured optical spectra of solids and molecules, relating total absorption strength to electron density and defining the plasma frequency, while the Kubo–Greenwood formula is the standard route to optical and dc conductivities from electronic-structure calculations.

## Depends on

None.

## Proof depends on

None.

## Expansion

Multiplication by $x_i$ preserves the Dirichlet domain, so on that domain $[H,X]=-\frac{i\hbar}{m}P_x$ with $P_x=\sum_ip_{x,i}$ and $[[H,X],X]=-N\hbar^{2}/m$. Hence $\langle b|J_x|a\rangle=-ie\,\omega_{ba}\langle b|X|a\rangle$ and taking the expectation of the double commutator in each $|a\rangle$ gives $\sum_b(E_b-E_a)|\langle b|X|a\rangle|^{2}=N\hbar^{2}/(2m)$, the Thomas–Reiche–Kuhn rule. Integrating the measure over $\omega>0$ and symmetrizing the pair sum yields $\frac{\pi e^{2}}{\hbar^{2}\Omega}\sum_ap_a\,\frac{N\hbar^{2}}{2m}$, which is (i). For (ii), $J_x$ is a one-body operator, so its matrix elements between Slater determinants reduce to orbital elements $-\frac em\langle i|p_x|j\rangle$, and the grand-canonical average produces the factor $f_i(1-f_j)-f_j(1-f_i)=f_i-f_j$. Prerequisites are domain arguments for the commutators, the derivation of the absorptive Kubo formula from linear response, and second-quantized evaluation of one-body matrix elements in Fermi–Dirac states.

## Sources

- R. Kubo, Statistical-mechanical theory of irreversible processes. I, J. Phys. Soc. Jpn. 12 (1957) 570–586. [doi:10.1143/JPSJ.12.570](https://doi.org/10.1143/JPSJ.12.570)
- D. A. Greenwood, The Boltzmann equation in the theory of electrical conduction in metals, Proc. Phys. Soc. 71 (1958) 585–596. [doi:10.1088/0370-1328/71/4/306](https://doi.org/10.1088/0370-1328/71/4/306)
